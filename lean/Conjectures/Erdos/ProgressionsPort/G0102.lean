import Conjectures.Erdos.ProgressionsPort.G0097
import Conjectures.Erdos.ProgressionsPort.G0098

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.SharedFreeRoundingThreshold
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {κ : Type*} {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem exists_native_full_coefficient_corrections (hs : 1 ≤ s) (hP : 0 ≤ P)
    (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j =
      Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (t : ZMod N × ZMod N × ZMod N) (ht : t ∈ D.quadruples) :
    let I := R.interval ⟨t, D.subset ht⟩
    let V : I.SunflowerWitness P := D.witness t ht
    ∃ E Q : ∀ α : Unit →₀ ℕ,
        (W.rank.filtration.fourHorizontalLayer (Finsupp.weight (fun _ : Unit => 1) α)).baseChange ℝ,
      (∀ α j, |(W.fourRankBasis.baseChange ℝ).repr (E α).val j| ≤
        Real.exp ((P + 3) ^ 2) / monomialScale (fun _ : Unit => (I.length : ℝ)) α) ∧
      (∀ α, (W.fourRankBasis.baseChange ℝ).equivFun (Q α).val ∈
        realDenominatorGrid V.projectedDenominator) ∧
      ∀ (α : Unit →₀ ℕ) (hα : Finsupp.weight (fun _ : Unit => 1) α ≤ s),
        (fun k => coefficients
          (W.orbit (rankQuadrupleParameters t ((![1, 2, 0, 3] : Fin 4 → Fin 4) k))).log α) -
          (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)) (E α).val -
          (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)) (Q α).val ∈
            D.realCoefficientFourSpace ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩ := by
  intro I V
  obtain ⟨E, Q, hE, hQ, hres⟩ := D.exists_bounded_coefficient_corrections hs hP t ht
  refine ⟨E, Q, hE, hQ, ?_⟩
  intro α hα
  let d : Fin (s + 1) := ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩
  let e4 := TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)
  let u := e4 (V.projectedOrbitCoefficient α).val
  let β : Fin 4 → ℝ ⊗[ℚ] W.L := fun k => coefficients
    (W.orbit (rankQuadrupleParameters t ((![1, 2, 0, 3] : Fin 4 → Fin 4) k))).log α
  let e := e4 (E α).val
  let a := e4 (Q α).val
  have hu : u - e - a ∈ D.realCoefficientFourSpace d := by
    have h := (D.mem_real_coefficientFourSpace d (V.projectedOrbitCoefficient α - E α - Q α)).mpr
      (hres α hα)
    simpa only [Submodule.coe_sub, map_sub] using h
  have hk (k : Fin 4) : (u - e - a) k - (β - e - a) k ∈
      (W.rank.filtration.layer d.val 2).baseChange ℝ := by
    have heq : (u - e - a) k - (β - e - a) k = u k - β k := by
      simp only [Pi.sub_apply]
      abel
    rw [heq]
    exact V.projectedOrbitCoefficient_native_log_mod_kernel hs c τ hG α k
  exact (D.realCoefficientFourSpace_congr_mod_kernel d _ _ hk).mp hu

theorem native_full_scaled_correction (hs : 1 ≤ s) (hp : 0 ≤ p) (hP : 0 ≤ P)
    (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j =
      Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (l : ℕ) (hdenom : ∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator = l)
    (α : Unit →₀ ℕ) (hα : Finsupp.weight (fun _ : Unit => 1) α ≤ s)
    (t : ZMod N × ZMod N × ZMod N) (ht : t ∈ D.quadruples) :
    ∃ E Q : ℝ ⊗[ℚ] (Fin 4 → W.L),
      ‖(W.fourRankBasis.baseChange ℝ).equivFun E‖ ≤
        Real.exp ((P + 3) ^ 2 + (s : ℝ) * p) / monomialScale (fun _ : Unit => (N : ℝ)) α ∧
      (W.fourRankBasis.baseChange ℝ).equivFun Q ∈ realDenominatorGrid l ∧
      (fun k => coefficients
        (W.orbit (rankQuadrupleParameters t ((![1, 2, 0, 3] : Fin 4 → Fin 4) k))).log α) -
        (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)) E -
        (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)) Q ∈
          D.realCoefficientFourSpace ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩ := by
  obtain ⟨E, Q, hE, hQ, hres⟩ := D.exists_native_full_coefficient_corrections hs hP c τ hG t ht
  let I := R.interval ⟨t, D.subset ht⟩
  have hlength : (0 : ℝ) < I.length := by exact_mod_cast I.length_pos
  have hnorm : ‖(W.fourRankBasis.baseChange ℝ).equivFun (E α).val‖ ≤
      Real.exp ((P + 3) ^ 2) / monomialScale (fun _ : Unit => (I.length : ℝ)) α := by
    apply (pi_norm_le_iff_of_nonneg (div_nonneg (Real.exp_pos _).le
      (monomialScale_pos _ (fun _ => hlength) α).le)).mpr
    exact fun j => hE α j
  refine ⟨(E α).val, (Q α).val, ?_, ?_, hres α hα⟩
  · have h := I.norm_bound_on_modulus hp α hα (Real.exp_pos _).le
      ((W.fourRankBasis.baseChange ℝ).equivFun (E α).val) hnorm
    simpa only [Real.exp_add] using h
  · simpa only [hdenom t ht] using hQ α

theorem exists_uniform_native_full_scaled_corrections (hs : 1 ≤ s) (hp : 0 ≤ p) (hP : 0 ≤ P)
    (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j =
      Submodule.span ℚ (c '' {i | j ≤ τ i})) :
    let B := (P + 2) ^ 3 + 2 * P
    ∃ (C : R.CommonData B) (l : ℕ), C.quadruples ⊆ D.quadruples ∧ C.spaces = D.spaces ∧
      0 < l ∧ (l : ℝ) ≤ Real.exp ((P + 2) ^ 3 + P) ∧
      ∀ (α : Unit →₀ ℕ) (hα : Finsupp.weight (fun _ : Unit => 1) α ≤ s)
        (t : ZMod N × ZMod N × ZMod N), t ∈ C.quadruples →
        ∃ E Q : ℝ ⊗[ℚ] (Fin 4 → W.L),
          ‖(W.fourRankBasis.baseChange ℝ).equivFun E‖ ≤
            Real.exp ((B + 3) ^ 2 + (s : ℝ) * p) / monomialScale (fun _ : Unit => (N : ℝ)) α ∧
          (W.fourRankBasis.baseChange ℝ).equivFun Q ∈ realDenominatorGrid l ∧
          (fun k => coefficients
            (W.orbit (rankQuadrupleParameters t ((![1, 2, 0, 3] : Fin 4 → Fin 4) k))).log α) -
            (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)) E -
            (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)) Q ∈
              C.realCoefficientFourSpace ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩ := by
  intro B
  obtain ⟨C, l, hCD, hspaces, hl, hbound, hdenom⟩ := D.exists_common_projected_denominator hP
  refine ⟨C, l, hCD, hspaces, hl, hbound, ?_⟩
  intro α hα t ht
  exact C.native_full_scaled_correction hs hp (by positivity)
    c τ hG l hdenom α hα t ht

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

noncomputable def sharedLogCoefficientTuple
    {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s N : ℕ}
    (F : NilpotentLieFiltration L s)
    (ξ : F.realification.PolynomialOrbit (fun _ : Unit => 1))
    (v : ZMod N → F.realification.PolynomialOrbit (fun _ : Unit => 1))
    (α : Unit →₀ ℕ) (t : ZMod N × ZMod N × ZMod N) : Fin 4 → ℝ ⊗[ℚ] L :=
  fun k => coefficients ξ.log α + coefficients
    (v (rankQuadrupleParameters t ((![1, 2, 0, 3] : Fin 4 → Fin 4) k))).log α

theorem sharedLogCoefficientTuple_mem_common
    {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s N : ℕ}
    (F : NilpotentLieFiltration L s) (C D : Submodule ℚ L) (hDC : D ≤ C)
    (ξ : F.realification.PolynomialOrbit (fun _ : Unit => 1))
    (v : ZMod N → F.realification.PolynomialOrbit (fun _ : Unit => 1))
    (α : Unit →₀ ℕ) (t : ZMod N × ZMod N × ZMod N)
    (hξ : coefficients ξ.log α ∈ C.baseChange ℝ)
    (hv : ∀ h, coefficients (v h).log α ∈ D.baseChange ℝ) :
    sharedLogCoefficientTuple F ξ v α t ∈ fourCommonModulo (C.baseChange ℝ) (D.baseChange ℝ) := by
  apply (mem_fourCommonModulo _ _ _).mpr
  constructor
  · intro k
    exact (C.baseChange ℝ).add_mem hξ (Submodule.baseChange_mono ℝ hDC (hv _))
  · intro k
    change (coefficients ξ.log α + coefficients (v _).log α) -
      (coefficients ξ.log α + coefficients (v _).log α) ∈ D.baseChange ℝ
    rw [add_sub_add_left_eq_sub]
    exact (D.baseChange ℝ).sub_mem (hv _) (hv _)

namespace NativeRankRelation.CommonData

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {κ : Type*} {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem native_shared_scaled_correction (hs : 1 ≤ s) (hp : 0 ≤ p) (hP : 0 ≤ P)
    (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j =
      Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (ξ : W.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (v : ZMod N → W.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (horbit : ∀ h, W.orbit h = ξ * v h)
    (l : ℕ) (hdenom : ∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator = l)
    (α : Unit →₀ ℕ) (hα : Finsupp.weight (fun _ : Unit => 1) α ≤ s)
    (t : ZMod N × ZMod N × ZMod N) (ht : t ∈ D.quadruples) :
    ∃ E Q : ℝ ⊗[ℚ] (Fin 4 → W.L),
      ‖(W.fourRankBasis.baseChange ℝ).equivFun E‖ ≤
        Real.exp ((P + 3) ^ 2 + (s : ℝ) * p) / monomialScale (fun _ : Unit => (N : ℝ)) α ∧
      (W.fourRankBasis.baseChange ℝ).equivFun Q ∈ realDenominatorGrid l ∧
      sharedLogCoefficientTuple W.model.filtration ξ v α t -
        (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)) E -
        (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)) Q ∈
          D.realCoefficientFourSpace ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩ := by
  obtain ⟨E, Q, hE, hQ, hres⟩ := D.native_full_scaled_correction hs hp hP c τ hG
    l hdenom α hα t ht
  refine ⟨E, Q, hE, hQ, ?_⟩
  apply (D.realCoefficientFourSpace_congr_mod_kernel _ _ _ ?_).mp hres
  intro k
  let a := rankQuadrupleParameters t ((![1, 2, 0, 3] : Fin 4 → Fin 4) k)
  let e := (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)) E k
  let z := (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)) Q k
  change (coefficients (W.orbit a).log α - e - z) -
    (coefficients ξ.log α + coefficients (v a).log α - e - z) ∈ _
  rw [horbit a]
  have heq : (coefficients (ξ * v a).log α - e - z) -
      (coefficients ξ.log α + coefficients (v a).log α - e - z) =
      coefficients (ξ * v a).log α - (coefficients ξ.log α + coefficients (v a).log α) := by abel
  rw [heq]
  exact W.rank.orbit_log_mul_mod_rank_two hs c τ hG (fun _ : Unit => 1) α ξ (v a)

end NativeRankRelation.CommonData
end Erdos3

end

section

namespace Erdos3

open VectorPolynomial
open scoped TensorProduct

theorem sharedLogCoefficientTuple_annihilator_decomposition
    {L J : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype J] {s N : ℕ}
    (F : NilpotentLieFiltration L s) (C D : Submodule ℚ L) (hDC : D ≤ C)
    (ℓ : (Fin 4 → L) →ₗ[ℚ] (J → ℚ))
    (hℓ : fourBalancedDependent D ≤ LinearMap.ker ℓ)
    (ξ : F.realification.PolynomialOrbit (fun _ : Unit => 1))
    (v : ZMod N → F.realification.PolynomialOrbit (fun _ : Unit => 1))
    (α : Unit →₀ ℕ) (t : ZMod N × ZMod N × ZMod N)
    (hξ : coefficients ξ.log α ∈ C.baseChange ℝ)
    (hv : ∀ h, coefficients (v h).log α ∈ D.baseChange ℝ) :
    let φ := ℓ.comp (LinearMap.single ℚ (fun _ : Fin 4 => L) 0)
    let a := fun h => realifyCoordinateMap φ (coefficients (v h).log α)
    realFourCoordinateMap ℓ (sharedLogCoefficientTuple F ξ v α t) =
      realifyCoordinateMap (ℓ.comp (fourDiagonalMap (R := ℚ))) (coefficients ξ.log α) +
        (a (rankQuadrupleParameters t 1) + a (rankQuadrupleParameters t 2) -
          a (rankQuadrupleParameters t 0) - a (rankQuadrupleParameters t 3)) := by
  intro φ a
  have h := realFourCoordinateMap_shared_decomposition C D hDC ℓ hℓ
    (coefficients ξ.log α) hξ
    (fun k => coefficients (v (rankQuadrupleParameters t ((![1, 2, 0, 3] : Fin 4 → Fin 4) k))).log α)
    (fun k => hv _)
  change realFourCoordinateMap ℓ (sharedLogCoefficientTuple F ξ v α t) =
    realifyCoordinateMap (ℓ.comp (fourDiagonalMap (R := ℚ))) (coefficients ξ.log α) +
      realifyCoordinateMap φ
        (coefficients (v (rankQuadrupleParameters t 1)).log α +
          coefficients (v (rankQuadrupleParameters t 2)).log α -
          coefficients (v (rankQuadrupleParameters t 0)).log α -
          coefficients (v (rankQuadrupleParameters t 3)).log α) at h
  simpa only [map_add, map_sub] using h

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem exists_uniform_shared_refinement
    (hs : 2 ≤ s) (hp : 0 ≤ p) (hP : 0 ≤ P) (hbP : b ≤ P) (hpP : p ≤ P)
    (U V : Fin s → Submodule ℚ W.L) (hVU : ∀ d, V d ≤ U d)
    (u : ∀ d, Basis (Fin (finrank ℚ (U d))) ℚ (U d))
    (v : ∀ d, Basis (Fin (finrank ℚ (V d))) ℚ (V d))
    (hu : ∀ d a i, rationalLogHeight (W.model.basis.repr (u d a : W.L) i) ≤ P)
    (hv : ∀ d a i, rationalLogHeight (W.model.basis.repr (v d a : W.L) i) ≤ P)
    (ξ : W.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (g : ZMod N → W.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (horbit : ∀ h, W.orbit h = ξ * g h)
    (hξ : ∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈ (U d).baseChange ℝ)
    (hg : ∀ h (d : Fin s), coefficients (g h).log (Finsupp.single () (d.val + 1)) ∈
      (V d).baseChange ℝ)
    (hN : Real.exp (separationBudget (8 * sharedRefinementInputBudget s P + 1)) ≤ (N : ℝ)) :
    let B := (P + 2) ^ 3 + 2 * P
    let z := 8 * sharedRefinementInputBudget s P + 1
    ∃ D₁ : R.CommonData B, D₁.quadruples ⊆ D.quadruples ∧ D₁.spaces = D.spaces ∧
      ∀ d : Fin s, ∃ m : ℕ, 0 < m ∧
        (m : ℝ) ≤ Real.exp (z + ((z + 2) ^ 3 + (z + 2) ^ 36)) ∧
        ∀ t ∈ D₁.quadruples, ∃ E Q : ℝ ⊗[ℚ] (Fin 4 → W.L),
          ‖(W.fourRankBasis.baseChange ℝ).equivFun E‖ ≤
            (Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z)) /
              monomialScale (fun _ : Unit => (N : ℝ)) (Finsupp.single () (d.val + 1)) ∧
          (W.fourRankBasis.baseChange ℝ).equivFun Q ∈ realDenominatorGrid m ∧
          (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)).symm
              (sharedLogCoefficientTuple W.model.filtration ξ g (Finsupp.single () (d.val + 1)) t) -
            E - Q ∈ (fourRefinedRelation (U d) (V d)
              (D.coefficientFourSpace ⟨d.val + 1, by omega⟩)).baseChange ℝ := by
  intro B z
  classical
  let A := sharedRefinementInputBudget s P
  obtain ⟨hB, hPB, hA, hPA, hHA, hEA, hLA⟩ := sharedRefinementInputBudget_bounds s hP
  have hAz : A ≤ z := by dsimp only [z, A]; linarith
  have hdim : (Fintype.card (Fin W.dim) : ℝ) ≤ A := by
    simpa only [Fintype.card_fin] using W.complexity.1.1.trans (hbP.trans hPA)
  let : FiniteDimensional ℚ W.L := W.model.basis.finiteDimensional_of_finite
  obtain ⟨c, τ, _, _, hF⟩ := W.rank.filtration.associatedDegree.exists_sorted_adapted_basis
  obtain ⟨D₁, l, hsub, hspaces, hl, hlbound, hdenom⟩ := D.exists_common_projected_denominator hP
  refine ⟨D₁, hsub, hspaces, ?_⟩
  intro d
  let δ : Fin (s + 1) := ⟨d.val + 1, by omega⟩
  let α : Unit →₀ ℕ := Finsupp.single () (d.val + 1)
  have hα : Finsupp.weight (fun _ : Unit => 1) α = δ.val := by
    simp only [α, δ, Finsupp.weight_single, smul_eq_mul, mul_one]
  have hαs : Finsupp.weight (fun _ : Unit => 1) α ≤ s := by rw [hα]; exact Nat.le_of_lt_succ δ.isLt
  have hα0 : α ≠ 0 := by simp [α]
  obtain ⟨k, hk⟩ := D₁.exists_coefficientFour_basis hs hB (hbP.trans hPB) δ
  have hlA : (l : ℝ) ≤ Real.exp A := hlbound.trans (Real.exp_le_exp.mpr hLA)
  obtain ⟨m, hm, hmp, _, hsolve⟩ := exists_fourRefinedRelation_correction W.model.basis
    (U d) (V d) (hVU d) (D₁.coefficientFourSpace δ) (u d) (v d) k hA hdim
    (fun a i => (hu d a i).trans hPA) (fun a i => (hv d a i).trans hPA)
    (fun a i => (hk a i).trans hHA) l hl hlA (fun _ : Unit => (N : ℝ)) (fun _ => hN)
  refine ⟨m, hm, hmp, ?_⟩
  intro t ht
  obtain ⟨E₀, Q₀, hE₀, hQ₀, hres⟩ := D₁.native_shared_scaled_correction (by omega) hp hB
    c τ hF ξ g horbit l hdenom α hαs t ht
  have hδ : (⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hαs⟩ : Fin (s + 1)) = δ :=
    Fin.ext hα
  rw [hδ] at hres
  let e4 := TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)
  let β := sharedLogCoefficientTuple W.model.filtration ξ g α t
  let x := e4.symm β
  have hxK : x - E₀ - Q₀ ∈ (D₁.coefficientFourSpace δ).baseChange ℝ := by
    change β - e4 E₀ - e4 Q₀ ∈ ((D₁.coefficientFourSpace δ).baseChange ℝ).map e4.toLinearMap at hres
    have h := (Submodule.mem_map_equiv _).mp hres
    change e4.symm (β - e4 E₀ - e4 Q₀) ∈ _ at h
    rw [map_sub, map_sub, e4.symm_apply_apply, e4.symm_apply_apply] at h
    exact h
  have hxS : x ∈ (fourCommonModulo (U d) (V d)).baseChange ℝ := by
    have h := sharedLogCoefficientTuple_mem_common W.model.filtration (U d) (V d) (hVU d)
      ξ g α t (hξ d) (fun h => hg h d)
    rw [← realification_fourCommonModulo] at h
    exact (Submodule.mem_map_equiv _).mp h
  have herror : (B + 3) ^ 2 + (s : ℝ) * p ≤ z := by
    have hmul := mul_le_mul_of_nonneg_left hpP (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
    exact (add_le_add_right hmul _).trans (hEA.trans hAz)
  have hEbound : ‖(W.fourRankBasis.baseChange ℝ).equivFun E₀‖ ≤
      Real.exp z / monomialScale (fun _ : Unit => (N : ℝ)) α := by
    apply hE₀.trans
    apply div_le_div_of_nonneg_right (Real.exp_le_exp.mpr herror)
    exact (monomialScale_pos _ (fun _ => by exact_mod_cast NeZero.pos N) α).le
  obtain ⟨E, Q, hE, hQ, hmem⟩ := hsolve α hα0 x E₀ Q₀ hxK hxS hEbound hQ₀
  have hK : D₁.coefficientFourSpace δ = D.coefficientFourSpace δ := by
    rw [D₁.coefficientFourSpace_eq_sup, D.coefficientFourSpace_eq_sup, hspaces]
  rw [hK] at hmem
  exact ⟨E, Q, hE, hQ, hmem⟩

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure r) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

include F

theorem exists_correlation_refined_basis (hs : 2 ≤ s) (hP' : 0 ≤ P') (hQP' : Q ≤ P')
    (d : Fin s) :
    ∃ a : Basis (Fin (finrank ℚ (fourRefinedRelation (D.coefficientFreeSpan d)
        (D.dependentFreeSpan d) (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)))) ℚ
        (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
          (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)),
      ∀ j i, rationalLogHeight ((Pi.basis (fun _ : Fin 4 => E.basis)).repr
        (a j : Fin 4 → D.CoefficientFreeLieAlgebra) i) ≤
          fourRefinementBasisBudget (Q + coefficientFourHeightBudget P') := by
  obtain ⟨c, hc⟩ := D.exists_coefficientFreeSpan_basis E.basis F (by omega) d
  obtain ⟨b, hb⟩ := D.exists_dependentFreeSpan_basis E.basis F (by omega) d
  obtain ⟨k, hk⟩ := D'.exists_coefficientFour_basis hs hP' hQP' ⟨d.val + 1, by omega⟩
  have hQ : 0 ≤ Q := (Nat.cast_nonneg _).trans hT.1.1
  have hB := coefficientFourHeightBudget_nonneg hP'
  have hQA : Q ≤ Q + coefficientFourHeightBudget P' := le_add_of_nonneg_right hB
  have hBA : coefficientFourHeightBudget P' ≤ Q + coefficientFourHeightBudget P' :=
    le_add_of_nonneg_left hQ
  apply exists_fourRefinedRelation_basis_logHeight E.basis _ _
    (D.dependentFreeSpan_le_coefficientFreeSpan d) _ c b k (add_nonneg hQ hB)
    (by simpa only [Fintype.card_fin] using hT.1.1.trans hQA)
    (fun a i => (hc a i).trans hQA) (fun a i => (hb a i).trans hQA)
  exact fun a i => (hk a i).trans hBA

theorem exists_correlation_refined_annihilator (hs : 2 ≤ s) (hP' : 0 ≤ P') (hQP' : Q ≤ P')
    (d : Fin s) :
    ∃ m : ℕ, m ≤ 4 * finrank ℚ D.CoefficientFreeLieAlgebra ∧
      ∃ ℓ : (Fin 4 → D.CoefficientFreeLieAlgebra) →ₗ[ℚ] (Fin m → ℚ),
        Function.Surjective ℓ ∧ LinearMap.ker ℓ =
          fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
            (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩) ∧
        (∀ k i j, rationalLogHeight (ℓ (LinearMap.single ℚ
          (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra) k (E.basis i)) j) ≤
            fourRefinementAnnihilatorBudget (Q + coefficientFourHeightBudget P')) ∧
        (∀ x ∈ D.dependentFreeSpan d, ℓ (fourDiagonalMap (R := ℚ) x) = 0) ∧
        (∀ z ∈ fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
          (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩),
          ℓ (fourDiagonalMap (R := ℚ) (z 0)) +
            ℓ (LinearMap.single ℚ (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra) 0
              (z 0 + z 1 - z 2 - z 3)) = 0) ∧
        fourPetalSpace (D.dependentFreeSpan d)
          (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
            (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)) =
          D.dependentFreeSpan d ⊓ LinearMap.ker
            (ℓ.comp (LinearMap.single ℚ (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra) 0)) := by
  obtain ⟨c, hc⟩ := D.exists_coefficientFreeSpan_basis E.basis F (by omega) d
  obtain ⟨b, hb⟩ := D.exists_dependentFreeSpan_basis E.basis F (by omega) d
  obtain ⟨k, hk⟩ := D'.exists_coefficientFour_basis hs hP' hQP' ⟨d.val + 1, by omega⟩
  have hQ : 0 ≤ Q := (Nat.cast_nonneg _).trans hT.1.1
  have hB := coefficientFourHeightBudget_nonneg hP'
  have hQA : Q ≤ Q + coefficientFourHeightBudget P' := le_add_of_nonneg_right hB
  have hBA : coefficientFourHeightBudget P' ≤ Q + coefficientFourHeightBudget P' :=
    le_add_of_nonneg_left hQ
  simpa only [Fintype.card_fin] using
    exists_fourRefinedRelation_annihilator E.basis _ _
      (D.dependentFreeSpan_le_coefficientFreeSpan d) _ c b k (add_nonneg hQ hB)
      (by simpa only [Fintype.card_fin] using hT.1.1.trans hQA)
      (fun a i => (hc a i).trans hQA) (fun a i => (hb a i).trans hQA)
      (fun a i => (hk a i).trans hBA)

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure r) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

include F

theorem exists_controlled_shared_free_refinement
    (hs : 2 ≤ s) (hp' : 0 ≤ p') (hP' : 0 ≤ P') (hQP' : Q ≤ P') (hpp' : p' ≤ P')
    (ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (v : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hsplit : ∀ h, g h = ξ * v h)
    (hξ : ∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
      (D.commonFreeSpan d).baseChange ℝ)
    (hv : ∀ h (d : Fin s), coefficients (v h).log (Finsupp.single () (d.val + 1)) ∈
      (D.dependentFreeSpan d).baseChange ℝ)
    (hN : Real.exp (separationBudget (8 * sharedRefinementInputBudget s P' + 1)) ≤ (N : ℝ)) :
    let B := (P' + 2) ^ 3 + 2 * P'
    let z := 8 * sharedRefinementInputBudget s P' + 1
    ∃ D₁ : R'.CommonData B, D₁.quadruples ⊆ D'.quadruples ∧ D₁.spaces = D'.spaces ∧
      ∀ d : Fin s, ∃ m : ℕ, 0 < m ∧
        (m : ℝ) ≤ Real.exp (z + ((z + 2) ^ 3 + (z + 2) ^ 36)) ∧
        ∀ t ∈ D₁.quadruples, ∃ A S : ℝ ⊗[ℚ] (Fin 4 → D.CoefficientFreeLieAlgebra),
          ‖((Pi.basis (fun _ : Fin 4 => E.basis)).baseChange ℝ).equivFun A‖ ≤
            (Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z)) /
              monomialScale (fun _ : Unit => (N : ℝ)) (Finsupp.single () (d.val + 1)) ∧
          ((Pi.basis (fun _ : Fin 4 => E.basis)).baseChange ℝ).equivFun S ∈ realDenominatorGrid m ∧
          (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra)).symm
              (sharedLogCoefficientTuple E.filtration ξ v (Finsupp.single () (d.val + 1)) t) - A - S ∈
            (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
              (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).baseChange ℝ := by
  have hC := fun d : Fin s => D.exists_coefficientFreeSpan_basis E.basis F (by omega) d
  have hD := fun d : Fin s => D.exists_dependentFreeSpan_basis E.basis F (by omega) d
  choose c hc using hC
  choose a ha using hD
  exact D'.exists_uniform_shared_refinement hs hp' hP' hQP' hpp'
    D.coefficientFreeSpan D.dependentFreeSpan D.dependentFreeSpan_le_coefficientFreeSpan c a
    (fun d j i => (hc d j i).trans hQP') (fun d j i => (ha d j i).trans hQP') ξ v hsplit
    (fun d => Submodule.baseChange_mono ℝ (D.commonFreeSpan_le_coefficientFreeSpan d) (hξ d)) hv hN

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure r) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

include F

theorem exists_real_correlation_refined_equations
    (hs : 2 ≤ s) (hP' : 0 ≤ P') (hQP' : Q ≤ P') (d : Fin s) :
    ∃ m : ℕ, m ≤ 4 * finrank ℚ D.CoefficientFreeLieAlgebra ∧
      ∃ ℓ : (Fin 4 → D.CoefficientFreeLieAlgebra) →ₗ[ℚ] (Fin m → ℚ),
        Function.Surjective ℓ ∧ LinearMap.ker ℓ =
          fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
            (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩) ∧
        (∀ k i j, rationalLogHeight (ℓ (LinearMap.single ℚ
          (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra) k (E.basis i)) j) ≤
            fourRefinementAnnihilatorBudget (Q + coefficientFourHeightBudget P')) ∧
        (∀ v : Fin 4 → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra,
          v ∈ fourRefinedRelation ((D.coefficientFreeSpan d).baseChange ℝ)
            ((D.dependentFreeSpan d).baseChange ℝ)
            (D'.realCoefficientFourSpace ⟨d.val + 1, by omega⟩) ↔
          ∀ j, realifyFunctional ((LinearMap.proj j).comp ℓ)
            ((TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra)).symm v) = 0) ∧
        (∀ v : ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra,
          v ∈ fourPetalSpace ((D.dependentFreeSpan d).baseChange ℝ)
            (fourRefinedRelation ((D.coefficientFreeSpan d).baseChange ℝ)
              ((D.dependentFreeSpan d).baseChange ℝ)
              (D'.realCoefficientFourSpace ⟨d.val + 1, by omega⟩)) ↔
          v ∈ (D.dependentFreeSpan d).baseChange ℝ ∧ ∀ j, realifyFunctional
            (((LinearMap.proj j).comp ℓ).comp
              (LinearMap.single ℚ (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra) 0)) v = 0) := by
  obtain ⟨m, hm, ℓ, hsurj, hker, hheight, _, _, _⟩ :=
    D.exists_correlation_refined_annihilator E T hbQ hT F V g hg D' hs hP' hQP' d
  have hspace := realification_fourRefinedRelation (D.coefficientFreeSpan d)
    (D.dependentFreeSpan d) (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)
  change _ = fourRefinedRelation ((D.coefficientFreeSpan d).baseChange ℝ)
    ((D.dependentFreeSpan d).baseChange ℝ)
    (D'.realCoefficientFourSpace ⟨d.val + 1, by omega⟩) at hspace
  refine ⟨m, hm, ℓ, hsurj, hker, hheight, ?_, ?_⟩
  · intro v
    rw [← hspace]
    exact mem_real_four_annihilator_iff _ ℓ hker v
  · intro v
    have hpetal := realification_fourPetalSpace (D.dependentFreeSpan d)
      (fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
        (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩))
    rw [hspace] at hpetal
    rw [← hpetal]
    exact mem_real_petal_annihilator_iff _ _ ℓ hker v

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

noncomputable def sharedFreeEquationInputBudget (s : ℕ) (q p : ℝ) : ℝ :=
  let z := 8 * sharedRefinementInputBudget s p + 1
  4 * p + (fourRefinementAnnihilatorBudget (q + coefficientFourHeightBudget p) + 1) +
    (z + ((z + 2) ^ 3 + (z + 2) ^ 36))

theorem sharedFreeEquationInputBudget_bounds (s : ℕ) {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) :
    let z := 8 * sharedRefinementInputBudget s p + 1
    let a := fourRefinementAnnihilatorBudget (q + coefficientFourHeightBudget p)
    let A := sharedFreeEquationInputBudget s q p
    0 ≤ A ∧ 4 * p ≤ A ∧ a + 1 ≤ A ∧ z + ((z + 2) ^ 3 + (z + 2) ^ 36) ≤ A := by
  intro z a A
  have hi := (sharedRefinementInputBudget_bounds s hp).2.2.1
  have hz : 0 ≤ z := by dsimp only [z]; linarith
  have ha : 0 ≤ a :=
    fourRefinementAnnihilatorBudget_nonneg (add_nonneg hq (coefficientFourHeightBudget_nonneg hp))
  have hZ : 0 ≤ z + ((z + 2) ^ 3 + (z + 2) ^ 36) := by positivity
  have hA : A = 4 * p + (a + 1) + (z + ((z + 2) ^ 3 + (z + 2) ^ 36)) := rfl
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

namespace NativeRankRelation.CommonData

open Module VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure r) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

include F

theorem exists_controlled_shared_free_equations
    (hs : 2 ≤ s) (hp' : 0 ≤ p') (hP' : 0 ≤ P') (hQP' : Q ≤ P') (hpp' : p' ≤ P')
    (ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (v : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hsplit : ∀ h, g h = ξ * v h)
    (hξ : ∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
      (D.commonFreeSpan d).baseChange ℝ)
    (hv : ∀ h (d : Fin s), coefficients (v h).log (Finsupp.single () (d.val + 1)) ∈
      (D.dependentFreeSpan d).baseChange ℝ)
    (hN : Real.exp (separationBudget (8 * sharedRefinementInputBudget s P' + 1)) ≤ (N : ℝ)) :
    let B := (P' + 2) ^ 3 + 2 * P'
    let z := 8 * sharedRefinementInputBudget s P' + 1
    let A := sharedFreeEquationInputBudget s Q P'
    ∃ D₁ : R'.CommonData B, D₁.quadruples ⊆ D'.quadruples ∧ D₁.spaces = D'.spaces ∧
      ∀ d : Fin s, ∃ n : ℕ, n ≤ 4 * finrank ℚ D.CoefficientFreeLieAlgebra ∧
        ∃ ℓ : (Fin 4 → D.CoefficientFreeLieAlgebra) →ₗ[ℚ] (Fin n → ℚ),
          Function.Surjective ℓ ∧ LinearMap.ker ℓ =
            fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
              (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩) ∧
          (∀ k i j, rationalLogHeight (ℓ (LinearMap.single ℚ
            (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra) k (E.basis i)) j) ≤
              fourRefinementAnnihilatorBudget (Q + coefficientFourHeightBudget P')) ∧
          ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((A + 2) ^ 4) ∧
            let α := Finsupp.single () (d.val + 1)
            let φ := ℓ.comp (LinearMap.single ℚ (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra) 0)
            let a := fun h => realifyCoordinateMap φ (coefficients (v h).log α)
            let c := realifyCoordinateMap (ℓ.comp (fourDiagonalMap (R := ℚ))) (coefficients ξ.log α)
            ∀ t ∈ D₁.quadruples, ∃ q ∈ realDenominatorGrid m,
              ‖c + (a (rankQuadrupleParameters t 1) + a (rankQuadrupleParameters t 2) -
                a (rankQuadrupleParameters t 0) - a (rankQuadrupleParameters t 3)) - q‖ ≤
                Real.exp ((A + 2) ^ 3) *
                  ((Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z)) /
                    monomialScale (fun _ : Unit => (N : ℝ)) α) := by
  intro B z A
  classical
  have hQ : 0 ≤ Q := (Nat.cast_nonneg _).trans hT.1.1
  obtain ⟨hA, hdimA, hheightA, hdenomA⟩ := sharedFreeEquationInputBudget_bounds s hQ hP'
  obtain ⟨D₁, hsub, hspaces, hcorr⟩ :=
    D.exists_controlled_shared_free_refinement E T hbQ hT F V g hg D'
      hs hp' hP' hQP' hpp' ξ v hsplit hξ hv hN
  refine ⟨D₁, hsub, hspaces, ?_⟩
  intro d
  obtain ⟨n, hn, ℓ, hsurj, hker, hheight, _, _, _⟩ :=
    D.exists_correlation_refined_annihilator E T hbQ hT F V g hg D' hs hP' hQP' d
  obtain ⟨l, hl, hlp, hcorr⟩ := hcorr d
  let e4 := Pi.basis (fun _ : Fin 4 => E.basis)
  let H := ⌈Real.exp (fourRefinementAnnihilatorBudget (Q + coefficientFourHeightBudget P'))⌉₊
  have hheightH : ∀ j i, RationalHeightLE (ℓ (e4 i) j) H := by
    intro j i
    apply rationalHeightLE_ceil_exp
    have he : e4 i = LinearMap.single ℚ
        (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra) i.1 (E.basis i.2) := by
      simp only [e4, Pi.basis_apply, LinearMap.single_apply]
    rw [he]
    exact hheight i.1 i.2 j
  have hdim : (4 : ℝ) * finrank ℚ D.CoefficientFreeLieAlgebra ≤ 4 * P' :=
    mul_le_mul_of_nonneg_left (hT.1.1.trans hQP') (by norm_num)
  have hI : (Fintype.card (Σ _ : Fin 4, Fin (finrank ℚ D.CoefficientFreeLieAlgebra)) : ℝ) ≤ A := by
    simpa only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] using hdim.trans hdimA
  have hJ : (Fintype.card (Fin n) : ℝ) ≤ A := by
    have hn' := (Nat.cast_le (α := ℝ)).mpr hn
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hn'
    simpa only [Fintype.card_fin] using hn'.trans (hdim.trans hdimA)
  have hH : (H : ℝ) ≤ Real.exp A :=
    (ceil_exp_le_exp_add_one (fourRefinementAnnihilatorBudget_nonneg
      (add_nonneg hQ (coefficientFourHeightBudget_nonneg hP')))).trans
        (Real.exp_le_exp.mpr hheightA)
  have hlA : (l : ℝ) ≤ Real.exp A := hlp.trans (Real.exp_le_exp.mpr hdenomA)
  obtain ⟨m, hm, hmA, _, hsolve⟩ :=
    exists_real_annihilator_correction e4 ℓ hheightH hA hI hJ hH hl hlA
  refine ⟨n, hn, ℓ, hsurj, hker, hheight, m, hm, hmA, ?_⟩
  intro α φ a c t ht
  obtain ⟨E₀, Q₀, hE₀, hQ₀, hmem⟩ := hcorr t ht
  rw [← hker] at hmem
  obtain ⟨q, hq, hbound⟩ := hsolve _ E₀ Q₀ _ hmem hE₀ hQ₀
  refine ⟨q, hq, ?_⟩
  have hbalanced : fourBalancedDependent (D.dependentFreeSpan d) ≤ LinearMap.ker ℓ := by
    rw [hker]
    exact fourBalancedDependent_le_refined _ _ _
  have hdecomp := sharedLogCoefficientTuple_annihilator_decomposition E.filtration
    (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
    (D.dependentFreeSpan_le_coefficientFreeSpan d) ℓ hbalanced ξ v α t
    (Submodule.baseChange_mono ℝ (D.commonFreeSpan_le_coefficientFreeSpan d) (hξ d))
    (fun h => hv h d)
  change realFourCoordinateMap ℓ (sharedLogCoefficientTuple E.filtration ξ v α t) =
    c + (a (rankQuadrupleParameters t 1) + a (rankQuadrupleParameters t 2) -
      a (rankQuadrupleParameters t 0) - a (rankQuadrupleParameters t 3)) at hdecomp
  change ‖realFourCoordinateMap ℓ (sharedLogCoefficientTuple E.filtration ξ v α t) - q‖ ≤ _ at hbound
  rw [hdecomp] at hbound
  exact hbound

end NativeRankRelation.CommonData
end Erdos3

end

section

namespace Erdos3

theorem sharedFree_rounding_small {A z : ℝ} (hA : 0 ≤ A) (hz : 0 ≤ z)
    (hbudget : z + ((z + 2) ^ 3 + (z + 2) ^ 36) ≤ A)
    (N l d : ℕ) [NeZero N] (hd : 1 ≤ d)
    (hl : (l : ℝ) ≤ Real.exp ((A + 2) ^ 4))
    (hN : Real.exp ((A + 2) ^ 5) ≤ (N : ℝ)) :
    2 * (l : ℝ) * (Real.exp ((A + 2) ^ 3) *
      ((Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z)) / (N : ℝ) ^ d)) ≤ 1 := by
  have hzA : z ≤ A := by
    have h3 : 0 ≤ (z + 2) ^ 3 := by positivity
    have h36 : 0 ≤ (z + 2) ^ 36 := by positivity
    linarith
  have h18 : (z + 2) ^ 18 ≤ (z + 2) ^ 36 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have hwA : (z + 2) ^ 3 + (z + 2) ^ 18 + z ≤ A := by linarith
  have hsum : Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z) ≤
      2 * Real.exp A := by
    linarith [Real.exp_le_exp.mpr hzA, Real.exp_le_exp.mpr hwA]
  have hpoly : (A + 2) ^ 4 + (A + 2) ^ 3 + A + 4 ≤ (A + 2) ^ 5 := by
    have hh : 0 ≤ A ^ 5 + 9 * A ^ 4 + 31 * A ^ 3 + 50 * A ^ 2 + 35 * A + 4 := by positivity
    nlinarith
  have hnum : 2 * (l : ℝ) * (Real.exp ((A + 2) ^ 3) *
      (Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z))) ≤
        Real.exp ((A + 2) ^ 5) := by
    calc
      _ ≤ 2 * Real.exp ((A + 2) ^ 4) * (Real.exp ((A + 2) ^ 3) * (2 * Real.exp A)) := by
        gcongr
      _ = 4 * Real.exp ((A + 2) ^ 4 + (A + 2) ^ 3 + A) := by
        simp only [Real.exp_add]
        ring
      _ ≤ Real.exp 4 * Real.exp ((A + 2) ^ 4 + (A + 2) ^ 3 + A) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (4 : ℝ)]
      _ = Real.exp ((A + 2) ^ 4 + (A + 2) ^ 3 + A + 4) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr hpoly
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hpower : (N : ℝ) ≤ (N : ℝ) ^ d := by
    simpa only [pow_one] using pow_le_pow_right₀ hN1 hd
  have hdenpos : (0 : ℝ) < (N : ℝ) ^ d := by positivity
  have hquot := (div_le_one hdenpos).mpr (hnum.trans (hN.trans hpower))
  simpa only [mul_div_assoc] using hquot

noncomputable def sharedFreeRecoveryThreshold (s : ℕ) (q p : ℝ) : ℝ :=
  max (separationBudget (8 * sharedRefinementInputBudget s p + 1))
    ((sharedFreeEquationInputBudget s q p + 2) ^ 5)

theorem sharedFreeRecoveryThreshold_spec (s : ℕ) {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    (N : ℕ) [NeZero N] (hN : Real.exp (sharedFreeRecoveryThreshold s q p) ≤ (N : ℝ)) :
    let z := 8 * sharedRefinementInputBudget s p + 1
    let A := sharedFreeEquationInputBudget s q p
    Real.exp (separationBudget z) ≤ (N : ℝ) ∧
      ∀ (l d : ℕ), 1 ≤ d → (l : ℝ) ≤ Real.exp ((A + 2) ^ 4) →
        2 * (l : ℝ) * (Real.exp ((A + 2) ^ 3) *
          ((Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z)) / (N : ℝ) ^ d)) ≤ 1 := by
  intro z A
  constructor
  · exact (Real.exp_le_exp.mpr (le_max_left _ _)).trans hN
  · intro l d hd hl
    have hb := sharedFreeEquationInputBudget_bounds s hq hp
    have hz : 0 ≤ z := by
      have h := (sharedRefinementInputBudget_bounds s hp).2.2.1
      dsimp only [z]
      linarith
    exact sharedFree_rounding_small hb.1 hz hb.2.2.2 N l d hd hl
      ((Real.exp_le_exp.mpr (le_max_right _ _)).trans hN)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SharedFreeRecoveryBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_sharedFreeRecoveryThreshold_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ q p : ℝ, 0 ≤ q → q ≤ p → 0 ≤ p →
      sharedFreeRecoveryThreshold s q p ≤ (p + C) ^ C := by
  let R (X : Polynomial ℕ) := ((X + 1 + (X + 3) ^ 7 + 2) ^ 9 + X + 4) ^ 4
  let H (X : Polynomial ℕ) := X + R X + 2
  let G (X : Polynomial ℕ) := X + X * ((X + 2) ^ 7 + X)
  let V (X : Polynomial ℕ) := G (X + (X + (X + 3) ^ 7 + 2) ^ 4 + 1)
  let F (X : Polynomial ℕ) := (4 * X + (X + V (4 * X)) + 3) ^ 7
  let B : Polynomial ℕ := (Polynomial.X + 2) ^ 3 + 2 * Polynomial.X
  let I : Polynomial ℕ := Polynomial.X + H B +
    ((B + 3) ^ 2 + Polynomial.C s * Polynomial.X) + ((Polynomial.X + 2) ^ 3 + Polynomial.X)
  let Z : Polynomial ℕ := 8 * I + 1
  let A : Polynomial ℕ := 4 * Polynomial.X + (F (Polynomial.X + H Polynomial.X) + 1) +
    (Z + ((Z + 2) ^ 3 + (Z + 2) ^ 36))
  let T : Polynomial ℕ := (Z + 2) ^ 48 + (Z + 2) ^ 24 + Z + 1 + (A + 2) ^ 5
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget T
  refine ⟨C, hC, ?_⟩
  intro q p hq hqp hp
  have hH : 0 ≤ coefficientFourHeightBudget p := coefficientFourHeightBudget_nonneg hp
  have hF : fourRefinementAnnihilatorBudget (q + coefficientFourHeightBudget p) ≤
      fourRefinementAnnihilatorBudget (p + coefficientFourHeightBudget p) := by
    unfold fourRefinementAnnihilatorBudget fourRefinementBasisBudget preimageBasisBudget
      sparseGeneratorBudget
    gcongr
  have hA : sharedFreeEquationInputBudget s q p ≤ sharedFreeEquationInputBudget s p p := by
    unfold sharedFreeEquationInputBudget
    linarith
  have hA0 := (sharedFreeEquationInputBudget_bounds s hq hp).1
  have hAp0 := (sharedFreeEquationInputBudget_bounds s hp hp).1
  have hz : 0 ≤ 8 * sharedRefinementInputBudget s p + 1 := by
    have h := (sharedRefinementInputBudget_bounds s hp).2.2.1
    linarith
  have hsep := separationBudget_nonneg hz
  have hupper : sharedFreeRecoveryThreshold s q p ≤
      separationBudget (8 * sharedRefinementInputBudget s p + 1) +
        (sharedFreeEquationInputBudget s p p + 2) ^ 5 := by
    unfold sharedFreeRecoveryThreshold
    apply max_le
    · exact le_add_of_nonneg_right (by positivity)
    · apply le_trans (pow_le_pow_left₀ (by positivity) (by linarith :
        sharedFreeEquationInputBudget s q p + 2 ≤ sharedFreeEquationInputBudget s p p + 2) 5)
      exact le_add_of_nonneg_left hsep
  apply hupper.trans
  simpa [T, A, Z, I, B, F, V, G, H, R, sharedFreeEquationInputBudget,
    sharedRefinementInputBudget, coefficientFourHeightBudget, refiltrationCoordinateBudget,
    fourRefinementAnnihilatorBudget, fourRefinementBasisBudget, preimageBasisBudget,
    sparseGeneratorBudget, separationBudget, Polynomial.eval₂_pow] using hbound p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PhaseBandCoordinateLifts
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem torusPhaseLinear_realLattice_integral {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s d t : ℕ} (D : RationalFilteredNilmanifold L s d)
    (φ : L →ₗ⁅ℚ⁆ RationalTorus.Algebra t)
    (hphase : ∀ z : D.filtration.Group, z ∈ D.lattice → IntegralVector (φ z.coord))
    (γ : D.RealGroup) (hγ : γ ∈ D.realLattice) :
    ∃ a : Fin t → ℤ, torusPhaseLinear φ γ.coord = fun i => (a i : ℝ) := by
  obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hγ
  obtain ⟨a, ha⟩ := hphase z hz
  refine ⟨a, funext fun i => ?_⟩
  change torusPhaseLinear φ ((1 : ℝ) ⊗ₜ[ℚ] z.coord) i = (a i : ℝ)
  rw [torusPhaseLinear_tmul, _root_.one_mul, ha i, Rat.cast_intCast]

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1) (t m : ℕ)
  (D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) d)

theorem realMarkedParameterElement_scaled_integer_mem
    (hdir : ∀ a : Fin t → ℤ,
      (⟨(m : ℚ) • markedQuotientDirection F v w marked t (fun i => (a i : ℚ))⟩ :
        D.filtration.Group) ∈ D.lattice) (a : Fin t → ℤ) :
    (realMarkedParameterElement F v w marked hw hv t ((m : ℝ) • (fun i => (a i : ℝ))) :
      D.RealGroup) ∈ D.realLattice := by
  have h := markedDirection_mem_realLattice_of_smul F v w marked t D (m : ℚ)
    (fun i => (a i : ℚ)) (hdir a)
  have heq : realMarkedParameterElement F v w marked hw hv t ((m : ℝ) • (fun i => (a i : ℝ))) =
      (⟨realMarkedDirection F v w marked t ((m : ℚ) • (fun i => (a i : ℚ)))⟩ : D.RealGroup) := by
    apply NilpotentLieBCHGroup.ext
    change realMarkedParameterDirection F v w marked t _ = _
    rw [← realMarkedParameterDirection_rat]
    congr 1
  exact heq ▸ h

theorem marked_phase_correction_coordinate_norm_le {p R : ℝ}
    (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (ht : (t : ℝ) ≤ p)
    (hmp : (m : ℝ) ≤ Real.exp p)
    (hdir : ∀ i j, rationalLogHeight
      (D.basis.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) ≤ p)
    (hphase : ∀ i j, rationalLogHeight (normalizedMarkedPhase F v w marked t m (D.basis j) i) ≤ p)
    (hR : 1 ≤ R) (g z γ : D.RealGroup) (hg : g = z * γ)
    (hgphase : ‖torusPhaseLinear (normalizedMarkedPhase F v w marked t m) g.coord‖ ≤ 1 / 4)
    (hz : ‖(D.basis.baseChange ℝ).equivFun z.coord‖ ≤ R) :
    ‖(D.basis.baseChange ℝ).equivFun (realMarkedParameterDirection F v w marked t
      ((m : ℝ) • torusPhaseLinear (normalizedMarkedPhase F v w marked t m) γ.coord))‖ ≤
        2 * Real.exp (5 * p) * R := by
  let φ := normalizedMarkedPhase F v w marked t m
  have hsum : torusPhaseLinear φ g.coord = torusPhaseLinear φ z.coord + torusPhaseLinear φ γ.coord := by
    rw [hg, torusPhaseLinear_mul D]
  have hγ : torusPhaseLinear φ γ.coord = torusPhaseLinear φ g.coord - torusPhaseLinear φ z.coord := by
    rw [hsum, add_sub_cancel_left]
  have hzphase : ‖torusPhaseLinear φ z.coord‖ ≤ Real.exp (2 * p) * R :=
    (normalizedMarkedPhase_coordinate_norm_le F v w marked t m D.basis hd hphase z.coord).trans
      (mul_le_mul_of_nonneg_left hz (Real.exp_nonneg _))
  have hγnorm : ‖torusPhaseLinear φ γ.coord‖ ≤ 1 / 4 + Real.exp (2 * p) * R := by
    rw [hγ]
    exact (norm_sub_le _ _).trans (add_le_add hgphase hzphase)
  have hlarge : 1 ≤ Real.exp (2 * p) * R :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hR
  have hγnorm' : ‖torusPhaseLinear φ γ.coord‖ ≤ 2 * Real.exp (2 * p) * R := by
    nlinarith
  have h := realMarkedParameterDirection_coordinate_norm_le F v w marked t D.basis ht hdir
    ((m : ℝ) • torusPhaseLinear φ γ.coord)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m)] at h
  apply h.trans
  calc
    Real.exp (2 * p) * ((m : ℝ) * ‖torusPhaseLinear φ γ.coord‖) ≤
        Real.exp (2 * p) * (Real.exp p * (2 * Real.exp (2 * p) * R)) := by gcongr
    _ = 2 * Real.exp (5 * p) * R := by
      rw [show 5 * p = 2 * p + p + 2 * p by ring, Real.exp_add, Real.exp_add]
      ring

theorem exists_marked_phase_band_representatives (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {r d t m : ℕ}
      (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
      (_hw : ∀ i, 0 < w i) (_hv : ∀ i, v i ∈ F.layer (w i) 1)
      [TopologicalSpace (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)]
      (D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) d) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → (t : ℝ) ≤ p → 0 < m → (m : ℝ) ≤ Real.exp p →
      (∀ i j, rationalLogHeight
        (D.basis.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) ≤ p) →
      (∀ i j, rationalLogHeight (normalizedMarkedPhase F v w marked t m (D.basis j) i) ≤ p) →
      (∀ z : D.filtration.Group, z ∈ D.lattice →
        IntegralVector (normalizedMarkedPhase F v w marked t m z.coord)) →
      (∀ a : Fin t → ℤ,
        (⟨(m : ℚ) • markedQuotientDirection F v w marked t (fun i => (a i : ℚ))⟩ :
          D.filtration.Group) ∈ D.lattice) →
      ∀ g : D.RealGroup,
        (∀ i, |torusPhaseLinear (normalizedMarkedPhase F v w marked t m) g.coord i| ≤ 1 / 4) →
        ∃ z : D.RealGroup,
          (QuotientGroup.mk z : D.Space) = QuotientGroup.mk g ∧
          torusPhaseLinear (normalizedMarkedPhase F v w marked t m) z.coord =
            torusPhaseLinear (normalizedMarkedPhase F v w marked t m) g.coord ∧
          ‖(D.basis.baseChange ℝ).equivFun z.coord‖ ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨A, hA, hrep⟩ := exists_realification_representatives_exp_bound (s + 1)
  obtain ⟨B, hB, hprod⟩ := exists_bch_group_product_exp_bound (s + 1) (A + 2)
  refine ⟨(A + 10) + B + 2, by omega, ?_⟩
  intro I L _ _ r d t m F v w marked hw hv _ _ _ D p hp hD ht hm hmp hdir hphase hint hlat g hg
  let φ := normalizedMarkedPhase F v w marked t m
  let H := ⌈Real.exp p⌉₊
  have hc (i j k) : RationalHeightLE (lieStructureConstants D.basis i j k) H :=
    rationalHeightLE_ceil_exp (hD.2.2.1 i j k)
  obtain ⟨z, hz, γ, hγ, heq⟩ := hrep D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice
    D.grid H (p + 1) D.grid_pos D.inner_grid hc (by linarith)
    (by simpa only [Fintype.card_fin] using hD.1.trans (show p ≤ p + 1 by linarith))
    (ceil_exp_le_exp_add_one hp) (hD.2.1.trans (Real.exp_le_exp.mpr (by linarith))) g
  let R := Real.exp (((p + 1) + A) ^ A)
  have hR : 1 ≤ R := Real.one_le_exp (by positivity)
  have hznorm : ‖(D.basis.baseChange ℝ).equivFun z.coord‖ ≤ R :=
    (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr (fun i => by
      simpa only [Real.norm_eq_abs, Basis.equivFun_apply] using hz i)
  obtain ⟨a, ha⟩ := torusPhaseLinear_realLattice_integral D φ hint γ hγ
  let δ : D.RealGroup := realMarkedParameterElement F v w marked hw hv t ((m : ℝ) • (fun i => (a i : ℝ)))
  have hδ : δ ∈ D.realLattice := realMarkedParameterElement_scaled_integer_mem F v w marked hw hv t m D hlat a
  have hδphase : torusPhaseLinear φ δ.coord = torusPhaseLinear φ γ.coord := by
    change torusPhaseLinear φ (realMarkedParameterDirection F v w marked t _) = _
    rw [normalizedMarkedPhase_real_scaled_parameter F v w marked t m hm, ha]
  have hδnorm : ‖(D.basis.baseChange ℝ).equivFun δ.coord‖ ≤ 2 * Real.exp (5 * p) * R := by
    change ‖(D.basis.baseChange ℝ).equivFun (realMarkedParameterDirection F v w marked t _)‖ ≤ _
    rw [← ha]
    exact marked_phase_correction_coordinate_norm_le F v w marked t m D hp hD.1 ht hmp hdir hphase
      hR g z γ heq ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun i => by
        simpa only [Real.norm_eq_abs] using hg i)) hznorm
  let q := p + (A + 10 : ℕ)
  have hpq : p + 1 ≤ q := by dsimp [q]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) A]
  have hq : 0 ≤ q := by positivity
  have hinput : 2 * Real.exp (5 * p) * R ≤ Real.exp ((q + 2) ^ (A + 2)) := by
    have hQ : 6 ≤ q + 2 := by dsimp [q]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) A]
    have hpQ : p ≤ q + 2 := by linarith
    have hQpow : q + 2 ≤ (q + 2) ^ A := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ q + 2) (by omega : 1 ≤ A)
    have hRpow : ((p + 1) + A) ^ A ≤ (q + 2) ^ A :=
      pow_le_pow_left₀ (by positivity) (by dsimp [q]; push_cast; linarith) A
    have hexp : 1 + 5 * p + ((p + 1) + A) ^ A ≤ (q + 2) ^ (A + 2) := by
      calc
        _ ≤ 7 * (q + 2) ^ A := by nlinarith
        _ ≤ (q + 2) ^ A * (q + 2) ^ 2 :=
          by nlinarith [pow_nonneg (by linarith : 0 ≤ q + 2) A, sq_nonneg (q + 2 - 3)]
        _ = _ := (pow_add _ _ _).symm
    calc
      _ ≤ Real.exp 1 * Real.exp (5 * p) * Real.exp (((p + 1) + A) ^ A) := by
        gcongr
        linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp (1 + 5 * p + ((p + 1) + A) ^ A) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr hexp
  have hRinput : R ≤ Real.exp ((q + 2) ^ (A + 2)) := by
    apply le_trans ?_ hinput
    have he : 1 ≤ Real.exp (5 * p) := Real.one_le_exp (by positivity)
    nlinarith [Real.exp_nonneg (5 * p)]
  refine ⟨z * δ, ?_, ?_, ?_⟩
  · rw [heq]
    exact (QuotientGroup.mk_mul_of_mem z hδ).trans
      (QuotientGroup.mk_mul_of_mem z (show γ ∈ D.realLattice from hγ)).symm
  · rw [heq, torusPhaseLinear_mul D, torusPhaseLinear_mul D, hδphase]
  · have hbound := hprod (D.basis.baseChange ℝ) (lieStructureConstants D.basis) H q
      D.filtration.realification.lowerCentralSeries_eq_bot [z, δ]
      (fun i j k => (realLieBasis_structure D.basis i j k).symm) hq
      (by simpa only [Fintype.card_fin] using hD.1.trans (by linarith : p ≤ q))
      (by simpa using (show 2 ≤ s + 1 by omega))
      ((ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr hpq)) hc
      (by
        intro x hx i
        have hxnorm : ‖(D.basis.baseChange ℝ).equivFun x.coord‖ ≤ Real.exp ((q + 2) ^ (A + 2)) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hznorm.trans hRinput
          · exact hδnorm.trans hinput
        calc
          _ ≤ ‖(D.basis.baseChange ℝ).equivFun x.coord‖ := by
            simpa only [Real.norm_eq_abs, Basis.equivFun_apply] using
              norm_le_pi_norm ((D.basis.baseChange ℝ).equivFun x.coord) i
          _ ≤ _ := hxnorm)
    have hfinal := Real.exp_le_exp.mpr (shifted_center_power_bound (A + 10) B hp)
    apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr
    intro i
    simpa only [List.prod_cons, List.prod_nil, mul_one, Real.norm_eq_abs, Basis.equivFun_apply] using
      (hbound i).trans hfinal

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d t : ℕ}
  (D : RationalFilteredNilmanifold L s d) (φ : L →ₗ⁅ℚ⁆ RationalTorus.Algebra t)
  (hphase : ∀ z : D.filtration.Group, z ∈ D.lattice → IntegralVector (φ z.coord))

include hphase in
theorem torusPhaseLinear_eq_of_close (g h : D.RealGroup)
    (heq : (QuotientGroup.mk g : D.Space) = QuotientGroup.mk h)
    (hclose : dist (torusPhaseLinear φ g.coord) (torusPhaseLinear φ h.coord) < 1) :
    torusPhaseLinear φ g.coord = torusPhaseLinear φ h.coord := by
  obtain ⟨a, ha⟩ := torusPhaseLinear_realLattice_integral D φ hphase (g⁻¹ * h) (QuotientGroup.eq.mp heq)
  rw [torusPhaseLinear_mul, torusPhaseLinear_inv] at ha
  funext i
  have hai : -torusPhaseLinear φ g.coord i + torusPhaseLinear φ h.coord i = (a i : ℝ) := congrFun ha i
  have hi : |(a i : ℝ)| < 1 := by
    rw [← hai, neg_add_eq_sub, abs_sub_comm]
    exact (dist_le_pi_dist (torusPhaseLinear φ g.coord) (torusPhaseLinear φ h.coord) i).trans_lt hclose
  have hzero : a i = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hi)
  rw [hzero, Int.cast_zero] at hai
  linarith

include hphase in
theorem torusPhaseLinear_eq_in_band_of_near (g h z : D.RealGroup)
    (hg : ‖torusPhaseLinear φ g.coord‖ ≤ 1 / 4)
    (hh : ‖torusPhaseLinear φ h.coord‖ ≤ 1 / 4)
    (hz : (QuotientGroup.mk z : D.Space) = QuotientGroup.mk h)
    (hnear : dist (torusPhaseLinear φ z.coord) (torusPhaseLinear φ g.coord) < 1 / 4) :
    torusPhaseLinear φ z.coord = torusPhaseLinear φ h.coord := by
  apply torusPhaseLinear_eq_of_close D φ hphase z h hz
  have hgh : dist (torusPhaseLinear φ g.coord) (torusPhaseLinear φ h.coord) ≤ 1 / 2 := by
    have h := dist_le_norm_add_norm (torusPhaseLinear φ g.coord) (torusPhaseLinear φ h.coord)
    linarith
  have h := dist_triangle (torusPhaseLinear φ z.coord) (torusPhaseLinear φ g.coord) (torusPhaseLinear φ h.coord)
  linarith

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem torusPhaseLinear_group_lipschitz (H : ℕ)
    (hH : ∀ i j, RationalHeightLE (φ (D.basis j) i) H) :
    letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
    LipschitzWith (coordinateLipschitzBound t d H) (fun g : D.RealGroup => torusPhaseLinear φ g.coord) := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := rightMetricSpace (hnil := (RationalTorus.nilmanifold t).filtration.realification.lowerCentralSeries_eq_bot)
    ((RationalTorus.basis t).baseChange ℝ)
  have hf := lipschitz_realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := (RationalTorus.nilmanifold t).filtration.lowerCentralSeries_eq_bot)
    D.basis (RationalTorus.basis t) φ H (fun i j => by
      change RationalHeightLE (φ (D.basis j) i) H
      exact hH i j)
  have hc := (RationalTorus.nilmanifold t).filtration.realification.stepOne_coordinates_lipschitz
    ((RationalTorus.basis t).baseChange ℝ)
  have h := hc.comp hf
  change LipschitzWith (1 * coordinateLipschitzBound (Fintype.card (Fin t)) (Fintype.card (Fin d)) H)
    (fun g : D.RealGroup => torusPhaseLinear φ g.coord) at h
  simpa only [one_mul, Fintype.card_fin] using h

theorem torusPhaseLinear_group_lipschitz_exp {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (ht : (t : ℝ) ≤ p)
    (hcoords : ∀ i j, rationalLogHeight (φ (D.basis j) i) ≤ p) :
    letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
    LipschitzWith ⟨Real.exp ((p + 3) ^ 2), Real.exp_nonneg _⟩
      (fun g : D.RealGroup => torusPhaseLinear φ g.coord) := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  apply (torusPhaseLinear_group_lipschitz D φ ⌈Real.exp p⌉₊
    (fun i j => rationalHeightLE_ceil_exp (hcoords i j))).weaken
  have h := coordinateLipschitzBound_le_exp t d ⌈Real.exp p⌉₊
    (show 0 ≤ p + 1 by linarith) (ht.trans (by linarith : p ≤ p + 1))
    (hd.trans (by linarith : p ≤ p + 1)) (ceil_exp_le_exp_add_one hp)
  change (coordinateLipschitzBound t d ⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp ((p + 3) ^ 2)
  simpa only [show p + 1 + 2 = p + 3 by ring] using h

include hphase in
theorem exists_nearby_phase_band_lift {K : ℝ≥0}
    (hK : letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
      LipschitzWith K (fun g : D.RealGroup => torusPhaseLinear φ g.coord))
    (g h : D.RealGroup)
    (hg : ‖torusPhaseLinear φ g.coord‖ ≤ 1 / 4)
    (hh : ‖torusPhaseLinear φ h.coord‖ ≤ 1 / 4) :
    letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
    letI := D.metricSpace
    let ρ := dist (QuotientGroup.mk g : D.Space) (QuotientGroup.mk h)
    0 < ρ → (K : ℝ) * (2 * ρ) < 1 / 4 →
      ∃ z : D.RealGroup, (QuotientGroup.mk z : D.Space) = QuotientGroup.mk h ∧
        torusPhaseLinear φ z.coord = torusPhaseLinear φ h.coord ∧ dist z g < 2 * ρ := by
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (D.basis.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul
    (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := D.metricSpace
  dsimp only
  intro hρ hnear
  let ρ := dist (QuotientGroup.mk g : D.Space) (QuotientGroup.mk h)
  obtain ⟨z, hzg, hz⟩ := rightCosetMetricSpace_exists_lift D.realLattice D.realLattice_closed_discrete.1
    g (2 * ρ) (QuotientGroup.mk h) (by
      change dist (QuotientGroup.mk h : D.Space) (QuotientGroup.mk g) < 2 * ρ
      rw [dist_comm]
      change ρ < 2 * ρ
      linarith)
  refine ⟨z, hz, ?_, hzg⟩
  apply torusPhaseLinear_eq_in_band_of_near D φ hphase g h z hg hh hz
  exact ((hK.dist_le_mul z g).trans (mul_le_mul_of_nonneg_left hzg.le K.coe_nonneg)).trans_lt hnear

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

noncomputable def phaseBandCoordinateConstant (s d H : ℕ) (R : ℝ≥0) : ℝ≥0 :=
  bchLogMetricConstant s d H R * bchLogMetricConstant s d H 1

noncomputable def phaseBandQuotientConstant (s d H : ℕ) (R K L : ℝ≥0) : ℝ≥0 :=
  2 * phaseBandCoordinateConstant s d H R * L +
    16 * (K + bchLogMetricConstant s d H 1 + phaseBandCoordinateConstant s d H R + 1)

theorem phase_band_quotient_dist_le {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t H : ℕ} (D : RationalFilteredNilmanifold L s d)
    (φ : L →ₗ⁅ℚ⁆ RationalTorus.Algebra t)
    (hphase : ∀ z : D.filtration.Group, z ∈ D.lattice → IntegralVector (φ z.coord))
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H)
    (R K A : ℝ≥0) (hR : 1 ≤ R)
    (hK : letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
      LipschitzWith K (fun g : D.RealGroup => torusPhaseLinear φ g.coord))
    (hrep : ∀ g : D.RealGroup, ‖torusPhaseLinear φ g.coord‖ ≤ 1 / 4 →
      ∃ x : D.RealGroup, (QuotientGroup.mk x : D.Space) = QuotientGroup.mk g ∧
        torusPhaseLinear φ x.coord = torusPhaseLinear φ g.coord ∧
        ‖(D.basis.baseChange ℝ).equivFun x.coord‖ ≤ R)
    (u : D.RealGroup → ℂ) (hu : ∀ g, ‖u g‖ ≤ 1)
    (hsame : ∀ g h : D.RealGroup, ‖torusPhaseLinear φ g.coord‖ ≤ 1 / 4 →
      ‖torusPhaseLinear φ h.coord‖ ≤ 1 / 4 →
      (QuotientGroup.mk g : D.Space) = QuotientGroup.mk h → u g = u h)
    (hbox : ∀ g h : D.RealGroup, ‖(D.basis.baseChange ℝ).equivFun g.coord‖ ≤ (R : ℝ) + 1 →
      ‖(D.basis.baseChange ℝ).equivFun h.coord‖ ≤ (R : ℝ) + 1 →
      dist (u g) (u h) ≤ A *
        dist ((D.basis.baseChange ℝ).equivFun g.coord) ((D.basis.baseChange ℝ).equivFun h.coord))
    (g h : D.RealGroup) (hg : ‖torusPhaseLinear φ g.coord‖ ≤ 1 / 4)
    (hh : ‖torusPhaseLinear φ h.coord‖ ≤ 1 / 4) :
    letI := D.metricSpace
    dist (u g) (u h) ≤ phaseBandQuotientConstant s d H R K A *
      dist (QuotientGroup.mk g : D.Space) (QuotientGroup.mk h) := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := D.metricSpace
  let C := bchLogMetricConstant s d H 1
  let B := phaseBandCoordinateConstant s d H R
  let S : ℝ := (K : ℝ) + C + B + 1
  let ρ := dist (QuotientGroup.mk g : D.Space) (QuotientGroup.mk h)
  change dist (u g) (u h) ≤ (2 * (B : ℝ) * A + 16 * S) * ρ
  by_cases heq : (QuotientGroup.mk g : D.Space) = QuotientGroup.mk h
  · have huu := hsame g h hg hh heq
    have hρ : ρ = 0 := by simp only [ρ, heq, dist_self]
    simp only [huu, hρ, dist_self, mul_zero, le_refl]
  have hρ : 0 < ρ := dist_pos.mpr heq
  have hS : 0 ≤ S := by dsimp [S]; positivity
  by_cases hnear : S * ρ < 1 / 8
  · have hsmall (T : ℝ≥0) (hT : (T : ℝ) ≤ S) : (T : ℝ) * (2 * ρ) < 1 / 4 := by
      have ht := mul_le_mul_of_nonneg_right hT hρ.le
      nlinarith
    have hKS : (K : ℝ) ≤ S := by dsimp [S]; linarith [C.coe_nonneg, B.coe_nonneg]
    have hCS : (C : ℝ) ≤ S := by dsimp [S]; linarith [K.coe_nonneg, B.coe_nonneg]
    have hBS : (B : ℝ) ≤ S := by dsimp [S]; linarith [K.coe_nonneg, C.coe_nonneg]
    obtain ⟨x, hxq, hxp, hx⟩ := hrep g hg
    have hxphase : ‖torusPhaseLinear φ x.coord‖ ≤ 1 / 4 := by rw [hxp]; exact hg
    have hρx : dist (QuotientGroup.mk x : D.Space) (QuotientGroup.mk h) = ρ := by rw [hxq]
    obtain ⟨y, hyq, hyp, hyx⟩ := exists_nearby_phase_band_lift D φ hphase hK x h hxphase hh
      (by rw [hρx]; exact hρ) (by rw [hρx]; exact hsmall K hKS)
    rw [hρx] at hyx
    have hyphase : ‖torusPhaseLinear φ y.coord‖ ≤ 1 / 4 := by rw [hyp]; exact hh
    have hdxy : dist x y < 2 * ρ := by simpa only [dist_comm] using hyx
    have hCnear : (C : ℝ) * dist x y < 1 := by
      have ht := (mul_le_mul_of_nonneg_left hdxy.le C.coe_nonneg).trans_lt (hsmall C hCS)
      linarith
    have hcoords := dist_coordinates_le_of_near_box (D.basis.baseChange ℝ) (lieStructureConstants D.basis)
      (fun i j k => (realLieBasis_structure D.basis i j k).symm) hc R hR x y
      (fun i => by
        calc
          _ ≤ ‖(D.basis.baseChange ℝ).equivFun x.coord‖ := by
            simpa only [Real.norm_eq_abs, Basis.equivFun_apply] using
              norm_le_pi_norm ((D.basis.baseChange ℝ).equivFun x.coord) i
          _ ≤ R := hx)
      (by simpa only [Fintype.card_fin] using hCnear)
    have hraw : bchBoxCoordinateBound s d H R * (C : ℝ) ≤ B := by
      change bchBoxCoordinateBound s d H R * (C : ℝ) ≤
        (bchBoxCoordinateBound s d H R + 1) * (C : ℝ)
      nlinarith [C.coe_nonneg]
    have hxy : dist ((D.basis.baseChange ℝ).equivFun x.coord)
        ((D.basis.baseChange ℝ).equivFun y.coord) ≤ (B : ℝ) * dist x y := by
      apply (show _ ≤ bchBoxCoordinateBound s d H R * (C : ℝ) * dist x y by
        simpa only [Fintype.card_fin, basisHomeomorph_apply] using hcoords).trans
      exact mul_le_mul_of_nonneg_right hraw dist_nonneg
    have hxy' : dist ((D.basis.baseChange ℝ).equivFun x.coord)
        ((D.basis.baseChange ℝ).equivFun y.coord) ≤ (B : ℝ) * (2 * ρ) :=
      hxy.trans (mul_le_mul_of_nonneg_left hdxy.le B.coe_nonneg)
    have hybox : ‖(D.basis.baseChange ℝ).equivFun y.coord‖ ≤ (R : ℝ) + 1 := by
      have ht := norm_sub_norm_le ((D.basis.baseChange ℝ).equivFun y.coord)
        ((D.basis.baseChange ℝ).equivFun x.coord)
      rw [← dist_eq_norm, dist_comm] at ht
      have hclose := hxy'.trans_lt (hsmall B hBS)
      linarith
    have hux := hsame x g hxphase hg hxq
    have huy := hsame y h hyphase hh hyq
    calc
      dist (u g) (u h) = dist (u x) (u y) := by rw [hux, huy]
      _ ≤ A * dist ((D.basis.baseChange ℝ).equivFun x.coord)
          ((D.basis.baseChange ℝ).equivFun y.coord) := hbox x y (by linarith) hybox
      _ ≤ A * ((B : ℝ) * (2 * ρ)) := mul_le_mul_of_nonneg_left hxy' A.coe_nonneg
      _ ≤ (2 * (B : ℝ) * A + 16 * S) * ρ := by nlinarith [mul_nonneg hS hρ.le]
  · have hdist := (dist_le_norm_add_norm (u g) (u h)).trans (add_le_add (hu g) (hu h))
    have hf : 1 / 8 ≤ S * ρ := le_of_not_gt hnear
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) A.coe_nonneg) hρ.le]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SharedFreeAffineBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open CyclicCrootSisask

noncomputable def affineRecoveryLogLoss (P : ℝ) (n : ℕ) : ℝ :=
  quarticBogolyubovProgressionConstant * (roundedModelLogBudget P n + 1) ^ 8 +
    (P + 13 * n) + 16 * ((n : ℝ) + 3)

theorem exp_neg_affineRecoveryLogLoss_card_le (P : ℝ) (n a b : ℕ)
    (h : Real.exp (-(quarticBogolyubovProgressionConstant *
        (roundedModelLogBudget P n + 1) ^ 8)) *
      ((2 ^ 4 : ℝ)⁻¹ * (Real.exp (P + 13 * n))⁻¹ * a) ≤
        16 ^ (n + 2) * (b : ℝ)) :
    Real.exp (-affineRecoveryLogLoss P n) * a ≤ (b : ℝ) := by
  let C := quarticBogolyubovProgressionConstant * (roundedModelLogBudget P n + 1) ^ 8
  let E := P + 13 * n
  let L := 16 * ((n : ℝ) + 3)
  have hmain : Real.exp (-(C + E)) * a ≤ (16 : ℝ) ^ (n + 3) * b := by
    calc
      _ = 16 * (Real.exp (-C) * ((2 ^ 4 : ℝ)⁻¹ * (Real.exp E)⁻¹ * a)) := by
        simp only [neg_add, Real.exp_add, Real.exp_neg]
        norm_num
        ring
      _ ≤ 16 * (16 ^ (n + 2) * (b : ℝ)) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by rw [show n + 3 = n + 2 + 1 by omega, pow_succ]; ring
  have h16 : (16 : ℝ) ^ (n + 3) ≤ Real.exp L := by
    calc
      _ ≤ (Real.exp 16) ^ (n + 3) :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (16 : ℝ)]) _
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [L]
        push_cast
        ring
  calc
    _ = Real.exp (-L) * (Real.exp (-(C + E)) * a) := by
      change Real.exp (-(C + E + L)) * a = _
      rw [show -(C + E + L) = -L + -(C + E) by ring, Real.exp_add, mul_assoc]
    _ ≤ Real.exp (-L) * ((16 : ℝ) ^ (n + 3) * b) :=
      mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
    _ ≤ Real.exp (-L) * (Real.exp L * b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h16 (Nat.cast_nonneg _))
        (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end Erdos3

end

section

namespace Erdos3

open CyclicCrootSisask

noncomputable def properAffineRankBound (P : ℝ) (n : ℕ) : ℝ :=
  2 + quarticBogolyubovConstant * (roundedModelLogBudget P n + 1) ^ 4

noncomputable def properAffineVolumeLog (P : ℝ) (n : ℕ) : ℝ :=
  2 + 16 * (44 + 6 * max P 0 + 94 * n)

noncomputable def properAffineScaleLog (P : ℝ) (n : ℕ) : ℝ :=
  2 * properAffineRankBound P n + properAffineVolumeLog P n + affineRecoveryLogLoss P n + 2

noncomputable def properAffineRecoveryLogLoss (P : ℝ) (n : ℕ) : ℝ :=
  affineRecoveryLogLoss P n + (4 + properAffineScaleLog P n) * properAffineRankBound P n

theorem affineBoxScale_le_exp {r V A B : ℕ} {R D S : ℝ}
    (hB : 0 < B) (hR : 0 ≤ R) (hD : 0 ≤ D) (hS : 0 ≤ S)
    (hr : (r : ℝ) ≤ R) (hV : (V : ℝ) ≤ Real.exp D * A)
    (hdense : Real.exp (-S) * A ≤ (B : ℝ)) :
    ((2 ^ r * V / B + 1 : ℕ) : ℝ) ≤ Real.exp (2 * R + D + S + 2) := by
  have hquot : ((2 ^ r * V / B + 1 : ℕ) : ℝ) * B ≤ (2 : ℝ) ^ r * V + B := by
    have h : (2 ^ r * V / B + 1) * B ≤ 2 ^ r * V + B := by
      calc
        _ = (2 ^ r * V / B) * B + B := by ring
        _ ≤ _ := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    exact_mod_cast h
  have htwo : (2 : ℝ) ^ r ≤ Real.exp (2 * R) := by
    calc
      _ ≤ (Real.exp 2) ^ r := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) _
      _ = Real.exp (2 * (r : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hr])
  have hA : (A : ℝ) ≤ Real.exp S * B := by
    calc
      _ = Real.exp S * (Real.exp (-S) * A) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hdense (Real.exp_pos _).le
  have hprod : (2 : ℝ) ^ r * V ≤ Real.exp (2 * R + D + S) * B := by
    calc
      _ ≤ Real.exp (2 * R) * (Real.exp D * A) := by gcongr
      _ ≤ Real.exp (2 * R) * (Real.exp D * (Real.exp S * B)) := by gcongr
      _ = _ := by simp only [Real.exp_add]; ring
  have hplus : Real.exp (2 * R + D + S) + 1 ≤ Real.exp (2 * R + D + S + 2) := by
    have hone : 1 ≤ Real.exp (2 * R + D + S) := Real.one_le_exp_iff.mpr (by linarith)
    calc
      _ ≤ 2 * Real.exp (2 * R + D + S) := by linarith only [hone]
      _ ≤ Real.exp 2 * Real.exp (2 * R + D + S) := by
        gcongr
        linarith [Real.add_one_le_exp (2 : ℝ)]
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply (mul_le_mul_iff_left₀ (by exact_mod_cast hB : (0 : ℝ) < B)).mp
  calc
    _ ≤ (2 : ℝ) ^ r * V + B := hquot
    _ ≤ Real.exp (2 * R + D + S) * B + B := add_le_add hprod (le_refl (B : ℝ))
    _ = (Real.exp (2 * R + D + S) + 1) * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hplus (Nat.cast_nonneg _)

theorem affineBoxCellCount_le_exp {r k : ℕ} {R T : ℝ}
    (hT : 0 ≤ T) (hr : (r : ℝ) ≤ R) (hk : (k : ℝ) ≤ Real.exp T) :
    ((4 * k) ^ r : ℕ) ≤ Real.exp ((4 + T) * R) := by
  have hbase : (4 : ℝ) * k ≤ Real.exp (4 + T) := by
    calc
      _ ≤ Real.exp 4 * Real.exp T := by
        gcongr
        linarith [Real.add_one_le_exp (4 : ℝ)]
      _ = _ := (Real.exp_add _ _).symm
  calc
    (((4 * k) ^ r : ℕ) : ℝ) = ((4 : ℝ) * k) ^ r := by push_cast; rfl
    _ ≤ (Real.exp (4 + T)) ^ r := pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp ((4 + T) * (r : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr (by linarith))

theorem properAffineVolume_bound (P : ℝ) (n : ℕ) :
    2 * ((2 ^ 14 : ℝ) * (Real.exp (P + 13 * n)) ^ 6 * 16 ^ (n + 1)) ^ 16 ≤
      Real.exp (properAffineVolumeLog P n) := by
  calc
    _ ≤ Real.exp 2 * (Real.exp (44 + 6 * max P 0 + 94 * n)) ^ 16 := by
      gcongr
      · linarith [Real.add_one_le_exp (2 : ℝ)]
      · exact roundedModelScale_le_exp P n
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1

theorem properAffineSelection_bounds {P : ℝ} (hP : 0 ≤ P) (n r V A B C : ℕ)
    (hB : 0 < B) (hr : (r : ℝ) ≤ properAffineRankBound P n)
    (hV : (V : ℝ) ≤
      2 * ((2 ^ 14 : ℝ) * (Real.exp (P + 13 * n)) ^ 6 * 16 ^ (n + 1)) ^ 16 * A)
    (hdense : Real.exp (-affineRecoveryLogLoss P n) * A ≤ (B : ℝ))
    (hcell : B ≤ (4 * (2 ^ r * V / B + 1)) ^ r * C) :
    ((2 ^ r * V / B + 1 : ℕ) : ℝ) ≤ Real.exp (properAffineScaleLog P n) ∧
      Real.exp (-properAffineRecoveryLogLoss P n) * A ≤ (C : ℝ) := by
  have hR : 0 ≤ properAffineRankBound P n := by
    have hc := quarticBogolyubovConstant_pos.le
    unfold properAffineRankBound
    positivity
  have hD : 0 ≤ properAffineVolumeLog P n := by unfold properAffineVolumeLog; positivity
  have hS : 0 ≤ affineRecoveryLogLoss P n := by
    have hc := quarticBogolyubovProgressionConstant_pos.le
    unfold affineRecoveryLogLoss
    positivity
  have hT : 0 ≤ properAffineScaleLog P n := by unfold properAffineScaleLog; positivity
  have hV' : (V : ℝ) ≤ Real.exp (properAffineVolumeLog P n) * A :=
    hV.trans (mul_le_mul_of_nonneg_right (properAffineVolume_bound P n) (Nat.cast_nonneg _))
  have hk := affineBoxScale_le_exp hB hR hD hS hr hV' hdense
  have hcount := affineBoxCellCount_le_exp hT hr hk
  refine ⟨hk, ?_⟩
  have hcellR : (B : ℝ) ≤ ((4 * (2 ^ r * V / B + 1)) ^ r : ℕ) * (C : ℝ) := by
    exact_mod_cast hcell
  have hBC : (B : ℝ) ≤ Real.exp ((4 + properAffineScaleLog P n) * properAffineRankBound P n) * C :=
    hcellR.trans (mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg _))
  let T := (4 + properAffineScaleLog P n) * properAffineRankBound P n
  calc
    _ = Real.exp (-T) * (Real.exp (-affineRecoveryLogLoss P n) * A) := by
      unfold properAffineRecoveryLogLoss
      rw [← mul_assoc, ← Real.exp_add]
      congr 1
      congr 1
      dsimp [T]
      ring
    _ ≤ Real.exp (-T) * (Real.exp T * C) :=
      mul_le_mul_of_nonneg_left (hdense.trans hBC) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end Erdos3

end

section

namespace Erdos3

open CyclicCrootSisask

theorem exists_quadratic_affine_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let P := 1024 * (p + 1)
      P + properAffineRecoveryLogLoss P 1 ≤ (p + C) ^ C ∧
        properAffineRankBound P 1 ≤ (p + C) ^ C ∧ P ≤ (p + C) ^ C := by
  let c := ⌈max quarticBogolyubovProgressionConstant quarticBogolyubovConstant⌉₊
  have hc₀ : quarticBogolyubovProgressionConstant ≤ (c : ℝ) :=
    (le_max_left _ _).trans (Nat.le_ceil _)
  have hc₁ : quarticBogolyubovConstant ≤ (c : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  let PB : Polynomial ℕ := 1024 * (Polynomial.X + 1)
  let PZ : Polynomial ℕ := 736 + 96 * PB + 1504
  let PR : Polynomial ℕ := 2 + Polynomial.C c * (PZ + 1) ^ 4
  let PA : Polynomial ℕ := Polynomial.C c * (PZ + 1) ^ 8 + (PB + 13) + 64
  let PV : Polynomial ℕ := 2 + 16 * (44 + 6 * PB + 94)
  let PT : Polynomial ℕ := 2 * PR + PV + PA + 2
  let PL : Polynomial ℕ := PA + (4 + PT) * PR
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (PB + PL + PR)
  refine ⟨C, hC, ?_⟩
  intro p hp B
  let Z := 736 + 96 * B + 1504
  let R := 2 + (c : ℝ) * (Z + 1) ^ 4
  let A := (c : ℝ) * (Z + 1) ^ 8 + (B + 13) + 64
  let V := 2 + 16 * (44 + 6 * B + 94)
  let T := 2 * R + V + A + 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hz : roundedModelLogBudget B 1 = Z := by
    simp [roundedModelLogBudget, max_eq_left hB, Z]
  have hrank : properAffineRankBound B 1 ≤ R := by
    unfold properAffineRankBound
    rw [hz]
    dsimp [R]
    gcongr
  have hloss : affineRecoveryLogLoss B 1 ≤ A := by
    unfold affineRecoveryLogLoss
    rw [hz]
    dsimp [A]
    norm_num
    gcongr
  have hvolume : properAffineVolumeLog B 1 = V := by
    simp [properAffineVolumeLog, max_eq_left hB, V]
  have hscale : properAffineScaleLog B 1 ≤ T := by
    unfold properAffineScaleLog
    rw [hvolume]
    dsimp [T]
    linarith
  have hrank0 : 0 ≤ properAffineRankBound B 1 := by
    have hc := quarticBogolyubovConstant_pos.le
    unfold properAffineRankBound
    positivity
  have hproper : properAffineRecoveryLogLoss B 1 ≤ A + (4 + T) * R := by
    unfold properAffineRecoveryLogLoss
    exact add_le_add hloss (mul_le_mul (by linarith) hrank hrank0 (by linarith))
  have htotal : B + (A + (4 + T) * R) + R ≤ (p + C) ^ C := by
    simpa [PB, PL, PR, PA, PZ, PV, PT, B, Z, R, A, V, T, Polynomial.eval₂_pow]
      using hbound p hp
  have hproper0 : 0 ≤ A + (4 + T) * R := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

end Erdos3

end

section

namespace Erdos3

open CyclicCrootSisask

theorem exists_sharedFreeProperAffineSelection_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∀ n : ℕ, (n : ℝ) ≤ 4 * (s : ℝ) * p →
      properAffineRecoveryLogLoss ((p + 2) ^ 3 + 2 * p) n ≤ (p + C) ^ C ∧
      properAffineScaleLog ((p + 2) ^ 3 + 2 * p) n ≤ (p + C) ^ C ∧
      properAffineRankBound ((p + 2) ^ 3 + 2 * p) n ≤ (p + C) ^ C := by
  let c := ⌈max quarticBogolyubovProgressionConstant quarticBogolyubovConstant⌉₊
  have hc₀ : quarticBogolyubovProgressionConstant ≤ (c : ℝ) :=
    (le_max_left _ _).trans (Nat.le_ceil _)
  have hc₁ : quarticBogolyubovConstant ≤ (c : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  let PB : Polynomial ℕ := (Polynomial.X + 2) ^ 3 + 2 * Polynomial.X
  let PD : Polynomial ℕ := 4 * Polynomial.C s * Polynomial.X
  let PZ : Polynomial ℕ := 736 + 96 * PB + 1504 * PD
  let PR : Polynomial ℕ := 2 + Polynomial.C c * (PZ + 1) ^ 4
  let PA : Polynomial ℕ := Polynomial.C c * (PZ + 1) ^ 8 + (PB + 13 * PD) + 16 * (PD + 3)
  let PV : Polynomial ℕ := 2 + 16 * (44 + 6 * PB + 94 * PD)
  let PT : Polynomial ℕ := 2 * PR + PV + PA + 2
  let PL : Polynomial ℕ := PA + (4 + PT) * PR
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (PL + PT + PR)
  refine ⟨C, hC, ?_⟩
  intro p hp n hn
  let B := (p + 2) ^ 3 + 2 * p
  let D := 4 * (s : ℝ) * p
  let Z := 736 + 96 * B + 1504 * D
  let R := 2 + (c : ℝ) * (Z + 1) ^ 4
  let A := (c : ℝ) * (Z + 1) ^ 8 + (B + 13 * D) + 16 * (D + 3)
  let V := 2 + 16 * (44 + 6 * B + 94 * D)
  let T := 2 * R + V + A + 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hz : roundedModelLogBudget B n ≤ Z := by
    unfold roundedModelLogBudget
    rw [max_eq_left hB]
    dsimp [Z]
    gcongr
  have hz0 : 0 ≤ roundedModelLogBudget B n + 1 := by
    linarith [roundedModelLogBudget_nonneg B n]
  have hrank : properAffineRankBound B n ≤ R := by
    unfold properAffineRankBound
    dsimp [R]
    gcongr
  have hloss : affineRecoveryLogLoss B n ≤ A := by
    unfold affineRecoveryLogLoss
    dsimp [A]
    gcongr
  have hvolume : properAffineVolumeLog B n ≤ V := by
    unfold properAffineVolumeLog
    rw [max_eq_left hB]
    dsimp [V]
    gcongr
  have hscale : properAffineScaleLog B n ≤ T := by
    unfold properAffineScaleLog
    dsimp [T]
    linarith only [hrank, hloss, hvolume]
  have hrank0 : 0 ≤ properAffineRankBound B n := by
    have hc := quarticBogolyubovConstant_pos.le
    unfold properAffineRankBound
    positivity
  have hloss0 : 0 ≤ affineRecoveryLogLoss B n := by
    have hc := quarticBogolyubovProgressionConstant_pos.le
    unfold affineRecoveryLogLoss
    positivity
  have hscale0 : 0 ≤ properAffineScaleLog B n := by
    unfold properAffineScaleLog properAffineVolumeLog
    positivity
  have hproper : properAffineRecoveryLogLoss B n ≤ A + (4 + T) * R := by
    unfold properAffineRecoveryLogLoss
    exact add_le_add hloss (mul_le_mul (by linarith only [hscale]) hrank hrank0
      (by linarith only [hT]))
  have heval : (PL + PT + PR).eval₂ (Nat.castRingHom ℝ) p = A + (4 + T) * R + T + R := by
    simp [PL, PT, PV, PA, PR, PZ, PD, PB, B, D, Z, R, A, V, T, Polynomial.eval₂_pow]
  have htotal := hbound p hp
  rw [heval] at htotal
  have hproper0 : 0 ≤ A + (4 + T) * R := by positivity
  exact ⟨hproper.trans (by linarith only [htotal, hT, hR]),
    hscale.trans (by linarith only [htotal, hproper0, hR]),
    hrank.trans (by linarith only [htotal, hproper0, hT])⟩

end Erdos3

end

section

namespace Erdos3

open CyclicCrootSisask

theorem exists_sharedFreeAffineSelection_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∀ n : ℕ, (n : ℝ) ≤ 4 * (s : ℝ) * p →
      affineRecoveryLogLoss ((p + 2) ^ 3 + 2 * p) n ≤ (p + C) ^ C ∧
      2 + quarticBogolyubovConstant *
        (roundedModelLogBudget ((p + 2) ^ 3 + 2 * p) n + 1) ^ 4 ≤ (p + C) ^ C := by
  let C₀ := ⌈max quarticBogolyubovProgressionConstant quarticBogolyubovConstant⌉₊
  have hC₀ : quarticBogolyubovProgressionConstant ≤ (C₀ : ℝ) :=
    (le_max_left _ _).trans (Nat.le_ceil _)
  have hC₁ : quarticBogolyubovConstant ≤ (C₀ : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  let PB : Polynomial ℕ := (Polynomial.X + 2) ^ 3 + 2 * Polynomial.X
  let PD : Polynomial ℕ := 4 * Polynomial.C s * Polynomial.X
  let PZ : Polynomial ℕ := 736 + 96 * PB + 1504 * PD
  let T : Polynomial ℕ := Polynomial.C C₀ * (PZ + 1) ^ 8 +
    (PB + 13 * PD) + 16 * (PD + 3) + (2 + Polynomial.C C₀ * (PZ + 1) ^ 4)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget T
  refine ⟨C, hC, ?_⟩
  intro p hp n hn
  let B := (p + 2) ^ 3 + 2 * p
  let D := 4 * (s : ℝ) * p
  let U := 736 + 96 * B + 1504 * D
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hz : roundedModelLogBudget B n ≤ U := by
    unfold roundedModelLogBudget
    rw [max_eq_left hB]
    dsimp [U]
    gcongr
  have hz0 : 0 ≤ roundedModelLogBudget B n + 1 := by
    linarith [roundedModelLogBudget_nonneg B n]
  have hcost : affineRecoveryLogLoss B n ≤
      (C₀ : ℝ) * (U + 1) ^ 8 + (B + 13 * D) + 16 * (D + 3) := by
    unfold affineRecoveryLogLoss
    gcongr
  have hrank : 2 + quarticBogolyubovConstant * (roundedModelLogBudget B n + 1) ^ 4 ≤
      2 + (C₀ : ℝ) * (U + 1) ^ 4 := by gcongr
  have heval : T.eval₂ (Nat.castRingHom ℝ) p =
      (C₀ : ℝ) * (U + 1) ^ 8 + (B + 13 * D) + 16 * (D + 3) +
        (2 + (C₀ : ℝ) * (U + 1) ^ 4) := by
    simp [T, PZ, PD, PB, B, D, U, Polynomial.eval₂_pow]
  have htotal := hbound p hp
  rw [heval] at htotal
  have hcost0 : 0 ≤ (C₀ : ℝ) * (U + 1) ^ 8 + (B + 13 * D) + 16 * (D + 3) := by
    positivity
  have hrank0 : 0 ≤ 2 + (C₀ : ℝ) * (U + 1) ^ 4 := by positivity
  constructor <;> linarith

theorem exists_sharedFreeAffineUniform_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ q p : ℝ, 0 ≤ q → q ≤ p → 0 ≤ p →
      ∀ n : ℕ, (n : ℝ) ≤ 4 * (s : ℝ) * p →
        sharedFreeRecoveryThreshold s q p ≤ (p + C) ^ C ∧
        affineRecoveryLogLoss ((p + 2) ^ 3 + 2 * p) n ≤ (p + C) ^ C ∧
        2 + quarticBogolyubovConstant *
          (roundedModelLogBudget ((p + 2) ^ 3 + 2 * p) n + 1) ^ 4 ≤ (p + C) ^ C := by
  obtain ⟨C₁, hC₁, hthreshold⟩ := exists_sharedFreeRecoveryThreshold_bound s
  obtain ⟨C₂, hC₂, hselection⟩ := exists_sharedFreeAffineSelection_bound s
  let C := C₁ + C₂
  have hC : 2 ≤ C := by dsimp [C]; omega
  refine ⟨C, hC, ?_⟩
  intro q p hq hqp hp n hn
  have hshift (c : ℕ) (hc : c ≤ C) : (p + c) ^ c ≤ (p + C) ^ C := by
    have hcR : (c : ℝ) ≤ C := by exact_mod_cast hc
    have hCR : (2 : ℝ) ≤ C := by exact_mod_cast hC
    exact (pow_le_pow_left₀ (by positivity) (by linarith : p + c ≤ p + C) c).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ p + C) hc)
  have h₁ := hshift C₁ (by dsimp [C]; omega)
  have h₂ := hshift C₂ (by dsimp [C]; omega)
  have hs := hselection p hp n hn
  exact ⟨(hthreshold q p hq hqp hp).trans h₁, hs.1.trans h₂, hs.2.trans h₂⟩

noncomputable def sharedFreeAffineConstant (s : ℕ) : ℕ :=
  (exists_sharedFreeAffineUniform_bound s).choose +
    (exists_sharedFreeProperAffineSelection_bound s).choose

theorem sharedFreeAffineConstant_two_le (s : ℕ) : 2 ≤ sharedFreeAffineConstant s := by
  have h := (exists_sharedFreeAffineUniform_bound s).choose_spec.1
  unfold sharedFreeAffineConstant
  omega

theorem sharedFreeAffineConstant_shift_bound (s : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (c : ℕ) (hc : c ≤ sharedFreeAffineConstant s) :
    (p + c) ^ c ≤ (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s := by
  have hcR : (c : ℝ) ≤ sharedFreeAffineConstant s := by exact_mod_cast hc
  have hCR : (2 : ℝ) ≤ sharedFreeAffineConstant s := by
    exact_mod_cast sharedFreeAffineConstant_two_le s
  exact (pow_le_pow_left₀ (by positivity)
    (by linarith : p + c ≤ p + sharedFreeAffineConstant s) c).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ p + sharedFreeAffineConstant s) hc)

theorem sharedFreeAffineConstant_spec (s : ℕ) :
    2 ≤ sharedFreeAffineConstant s ∧
      ∀ q p : ℝ, 0 ≤ q → q ≤ p → 0 ≤ p →
        ∀ n : ℕ, (n : ℝ) ≤ 4 * (s : ℝ) * p →
          sharedFreeRecoveryThreshold s q p ≤ (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s ∧
          affineRecoveryLogLoss ((p + 2) ^ 3 + 2 * p) n ≤
            (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s ∧
          2 + quarticBogolyubovConstant *
            (roundedModelLogBudget ((p + 2) ^ 3 + 2 * p) n + 1) ^ 4 ≤
              (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s := by
  refine ⟨sharedFreeAffineConstant_two_le s, ?_⟩
  intro q p hq hqp hp n hn
  have h := (exists_sharedFreeAffineUniform_bound s).choose_spec.2 q p hq hqp hp n hn
  have hb := sharedFreeAffineConstant_shift_bound s hp
    (exists_sharedFreeAffineUniform_bound s).choose (by unfold sharedFreeAffineConstant; omega)
  exact ⟨h.1.trans hb, h.2.1.trans hb, h.2.2.trans hb⟩

theorem sharedFreeAffineConstant_proper_spec (s : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (n : ℕ) (hn : (n : ℝ) ≤ 4 * (s : ℝ) * p) :
    properAffineRecoveryLogLoss ((p + 2) ^ 3 + 2 * p) n ≤
      (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s ∧
    properAffineScaleLog ((p + 2) ^ 3 + 2 * p) n ≤
      (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s ∧
    properAffineRankBound ((p + 2) ^ 3 + 2 * p) n ≤
      (p + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s := by
  have h := (exists_sharedFreeProperAffineSelection_bound s).choose_spec.2 p hp n hn
  have hb := sharedFreeAffineConstant_shift_bound s hp
    (exists_sharedFreeProperAffineSelection_bound s).choose (by unfold sharedFreeAffineConstant; omega)
  exact ⟨h.1.trans hb, h.2.1.trans hb, h.2.2.trans hb⟩

theorem sharedFreeRecoveryThreshold_coefficient_bounds (s : ℕ) {q p : ℝ}
    (hq : 0 ≤ q) (hp : 0 ≤ p) :
    let A := sharedFreeEquationInputBudget s q p
    let z := 8 * sharedRefinementInputBudget s p + 1
    (A + 2) ^ 4 ≤ sharedFreeRecoveryThreshold s q p ∧
      2 * (Real.exp ((A + 2) ^ 3) *
        (Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z))) ≤
          Real.exp (sharedFreeRecoveryThreshold s q p) := by
  intro A z
  have hb := sharedFreeEquationInputBudget_bounds s hq hp
  have hA : 0 ≤ A := hb.1
  have hz : 0 ≤ z := by
    have hi := (sharedRefinementInputBudget_bounds s hp).2.2.1
    dsimp [z]
    linarith
  have hbudget : z + ((z + 2) ^ 3 + (z + 2) ^ 36) ≤ A := hb.2.2.2
  have hT : (A + 2) ^ 5 ≤ sharedFreeRecoveryThreshold s q p := le_max_right _ _
  refine ⟨(pow_le_pow_right₀ (by linarith : 1 ≤ A + 2) (by decide : 4 ≤ 5)).trans hT, ?_⟩
  have hzA : z ≤ A := by
    have h3 : 0 ≤ (z + 2) ^ 3 := by positivity
    have h36 : 0 ≤ (z + 2) ^ 36 := by positivity
    linarith
  have h18 : (z + 2) ^ 18 ≤ (z + 2) ^ 36 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have hwA : (z + 2) ^ 3 + (z + 2) ^ 18 + z ≤ A := by linarith
  have hsum : Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z) ≤
      2 * Real.exp A := by
    linarith [Real.exp_le_exp.mpr hzA, Real.exp_le_exp.mpr hwA]
  have hpoly : (A + 2) ^ 3 + A + 4 ≤ (A + 2) ^ 5 := by
    have hh : 0 ≤ A ^ 5 + 10 * A ^ 4 + 39 * A ^ 3 + 74 * A ^ 2 + 67 * A + 20 := by
      positivity
    nlinarith
  calc
    _ ≤ 2 * (Real.exp ((A + 2) ^ 3) * (2 * Real.exp A)) := by gcongr
    _ = 4 * Real.exp ((A + 2) ^ 3 + A) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp 4 * Real.exp ((A + 2) ^ 3 + A) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (4 : ℝ)]
    _ = Real.exp ((A + 2) ^ 3 + A + 4) := by rw [← Real.exp_add, add_comm (4 : ℝ)]
    _ ≤ Real.exp ((A + 2) ^ 5) := Real.exp_le_exp.mpr hpoly
    _ ≤ _ := Real.exp_le_exp.mpr hT

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonInducedCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

noncomputable def inducedMarkedLipschitzBound (s d u e : ℕ) (p : ℝ) (R : ℝ≥0) : ℝ≥0 :=
  2 * phaseBandQuotientConstant (s + 1) d ⌈Real.exp p⌉₊ R
    ⟨Real.exp ((p + 3) ^ 2), Real.exp_nonneg _⟩
    (markedLocalBoxConstant s d ⌈Real.exp p⌉₊ u e ⌈Real.exp p⌉₊ p (R + 1)
      ⟨Real.exp p, Real.exp_nonneg _⟩)

theorem exists_induced_marked_observable_explicit (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {r d t m e u : ℕ}
      (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
      (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1) (hm : 0 < m)
      [TopologicalSpace (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)]
      [T2Space (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)]
      (D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) d)
      (J : LieIdeal ℚ L) (hJ : markedLieSpan v w marked 0 2 0 ≤ J.toSubmodule)
      [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ J))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ J))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ J))] [T2Space (ℝ ⊗[ℚ] (L ⧸ J))]
      (E : RationalFilteredNilmanifold (L ⧸ J) u e)
      (hmap : ∀ z : D.RealGroup, z ∈ D.realLattice →
        (⟨(markedBaseEvaluation F v w marked t J hJ 0).baseChange ℝ z.coord⟩ : E.RealGroup) ∈ E.realLattice)
      {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (t : ℝ) ≤ p → (m : ℝ) ≤ Real.exp p →
      (∀ i j, rationalLogHeight
        (D.basis.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) ≤ p) →
      (∀ i j, rationalLogHeight (normalizedMarkedPhase F v w marked t m (D.basis j) i) ≤ p) →
      (∀ i j, rationalLogHeight (E.basis.repr
        (markedBaseEvaluation F v w marked t J hJ 0 (D.basis j)) i) ≤ p) →
      (∀ z : D.filtration.Group, z ∈ D.lattice →
        IntegralVector (normalizedMarkedPhase F v w marked t m z.coord)) →
      (∀ a : Fin t → ℤ,
        (⟨(m : ℚ) • markedQuotientDirection F v w marked t (fun i => (a i : ℚ))⟩ :
          D.filtration.Group) ∈ D.lattice) →
      ∀ V : E.Space → ℂ, (∀ x, ‖V x‖ ≤ 1) →
      (letI := E.metricSpace; LipschitzWith ⟨Real.exp p, Real.exp_nonneg _⟩ V) →
      letI := D.metricSpace
      ∃ G : D.Space → ℂ,
        LipschitzWith (inducedMarkedLipschitzBound s d u e p
          ⟨Real.exp ((p + C) ^ C), Real.exp_nonneg _⟩) G ∧
        (∀ g : D.RealGroup,
          (∀ i, |torusPhaseLinear (normalizedMarkedPhase F v w marked t m) g.coord i| ≤ 1 / 4) →
          G (QuotientGroup.mk g) = markedLocalCoefficientValue F v w marked hw hv t m hm D J hJ E hmap V g) ∧
        ∀ x, ‖G x‖ ≤ 2 := by
  obtain ⟨C, hC, hrepresentatives⟩ := exists_marked_phase_band_representatives s hs
  refine ⟨C, hC, ?_⟩
  intro I L _ _ r d t m e u F v w marked hw hv hm _ _ _ _ D J hJ _ _ _ _ E hmap p hp hD hE ht hmp hdir hphase heval hint hlat V hnorm hV
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := D.metricSpace
  let φ := normalizedMarkedPhase F v w marked t m
  let R : ℝ≥0 := ⟨Real.exp ((p + C) ^ C), Real.exp_nonneg _⟩
  let K : ℝ≥0 := ⟨Real.exp ((p + 3) ^ 2), Real.exp_nonneg _⟩
  let H := ⌈Real.exp p⌉₊
  let A := markedLocalBoxConstant s d H u e H p (R + 1) ⟨Real.exp p, Real.exp_nonneg _⟩
  let f := markedLocalCoefficientValue F v w marked hw hv t m hm D J hJ E hmap V
  have hR : 1 ≤ R := Real.one_le_exp (by positivity)
  have norm_iff (z : Fin t → ℝ) : ‖z‖ ≤ 1 / 4 ↔ ∀ i, |z i| ≤ 1 / 4 := by
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) (x := z))
  have hc (i j k) : RationalHeightLE (lieStructureConstants D.basis i j k) H :=
    rationalHeightLE_ceil_exp (hD.2.2.1 i j k)
  have hct (i j k) : RationalHeightLE (lieStructureConstants E.basis i j k) H :=
    rationalHeightLE_ceil_exp (hE.2.2.1 i j k)
  have hrep (g : D.RealGroup) (hg : ‖torusPhaseLinear φ g.coord‖ ≤ 1 / 4) :
      ∃ x : D.RealGroup, (QuotientGroup.mk x : D.Space) = QuotientGroup.mk g ∧
        torusPhaseLinear φ x.coord = torusPhaseLinear φ g.coord ∧
        ‖(D.basis.baseChange ℝ).equivFun x.coord‖ ≤ R :=
    hrepresentatives F v w marked hw hv D hp hD ht hm hmp hdir hphase hint hlat g ((norm_iff _).mp hg)
  have hdist (g h : D.RealGroup) (hg : ‖torusPhaseLinear φ g.coord‖ ≤ 1 / 4)
      (hh : ‖torusPhaseLinear φ h.coord‖ ≤ 1 / 4) :
      dist (f g) (f h) ≤ phaseBandQuotientConstant (s + 1) d H R K A *
        dist (QuotientGroup.mk g : D.Space) (QuotientGroup.mk h) := by
    apply phase_band_quotient_dist_le D φ hint hc R K A hR
      (torusPhaseLinear_group_lipschitz_exp D φ hp hD.1 ht hphase) hrep f
      (fun x => markedLocalCoefficientValue_norm_le F v w marked hw hv t m hm D J hJ E hmap V hnorm x)
      (fun x y hx hy hxy => markedLocalCoefficientValue_eq_on_small_cosets
        F v w marked hw hv t m hm D J hJ E hmap hint V x y ((norm_iff _).mp hx) ((norm_iff _).mp hy) hxy)
      (fun x y hx hy => ?_) g h hg hh
    exact markedLocalCoefficientValue_coordinate_dist_le F v w marked hw hv t m hm D J hJ E hmap
      hp hD.1 ht hmp hdir hphase heval hc hct (R + 1) ⟨Real.exp p, Real.exp_nonneg _⟩
      (le_add_of_nonneg_left (by positivity)) V hV x y hx hy
  let X := {g : D.RealGroup // ‖torusPhaseLinear φ g.coord‖ ≤ 1 / 4}
  obtain ⟨G, hG, hGeq, hGnorm⟩ := exists_complex_extension_along_map
    (fun x : X => (QuotientGroup.mk x.val : D.Space)) (fun x : X => f x.val)
    (phaseBandQuotientConstant (s + 1) d H R K A) 1
    (fun x y => hdist x.val y.val x.property y.property)
    (fun x => markedLocalCoefficientValue_norm_le F v w marked hw hv t m hm D J hJ E hmap V hnorm x.val)
  refine ⟨G, hG, ?_, ?_⟩
  · intro g hg
    exact hGeq ⟨g, (norm_iff _).mpr hg⟩
  · intro x
    simpa only [NNReal.coe_one, mul_one] using hGnorm x

theorem induced_marked_observable_scaled_parameter
    {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d e u t m : ℕ}
    (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1) (hm : 0 < m)
    (D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) d)
    (J : LieIdeal ℚ L) (hJ : markedLieSpan v w marked 0 2 0 ≤ J.toSubmodule)
    (E : RationalFilteredNilmanifold (L ⧸ J) u e)
    (hmap : ∀ z : D.RealGroup, z ∈ D.realLattice →
      (⟨(markedBaseEvaluation F v w marked t J hJ 0).baseChange ℝ z.coord⟩ : E.RealGroup) ∈ E.realLattice)
    (V : E.Space → ℂ) (G : D.Space → ℂ)
    (hG : ∀ g : D.RealGroup,
      (∀ i, |torusPhaseLinear (normalizedMarkedPhase F v w marked t m) g.coord i| ≤ 1 / 4) →
      G (QuotientGroup.mk g) = markedLocalCoefficientValue F v w marked hw hv t m hm D J hJ E hmap V g)
    (a : Fin t → ℝ) (ha : ∀ i, |a i| ≤ 1 / 4) (g : D.RealGroup)
    (hg : torusPhaseLinear (normalizedMarkedPhase F v w marked t m) g.coord = 0) :
    G (QuotientGroup.mk (realMarkedParameterElement F v w marked hw hv t ((m : ℝ) • a) * g)) =
      V (QuotientGroup.mk (⟨(markedBaseEvaluation F v w marked t J hJ 0).baseChange ℝ g.coord⟩ : E.RealGroup)) := by
  rw [hG]
  · exact markedLocalCoefficientValue_scaled_parameter F v w marked hw hv t m hm D J hJ E hmap V a g hg
  · intro i
    rw [torusPhaseLinear_mul D, hg, add_zero]
    change |torusPhaseLinear (normalizedMarkedPhase F v w marked t m)
      (realMarkedParameterDirection F v w marked t ((m : ℝ) • a)) i| ≤ 1 / 4
    rw [normalizedMarkedPhase_real_scaled_parameter F v w marked t m hm]
    exact ha i

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem localPhaseMarkedOrbit_induced_value
    {s r N d e k : ℕ} [NeZero N] {b p q P : ℝ}
    {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
    {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
    (t : ℕ) (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
    (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
    (u c : Fin t → ℝ) (h₀ : ZMod N) (m : ℕ) (hm : 0 < m) (hs : 1 ≤ s)
    (E : RationalFilteredNilmanifold
      (MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t) (s + 1) d)
    (Q : RationalFilteredNilmanifold D.DependentQuotient k e)
    (hmap : ∀ z : E.RealGroup, z ∈ E.realLattice →
      (⟨(D.markedDependentEvaluation t 0).baseChange ℝ z.coord⟩ : Q.RealGroup) ∈ Q.realLattice)
    (hdir : ∀ a : Fin t → ℤ,
      (⟨(m : ℚ) • markedQuotientDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t (fun i => (a i : ℚ))⟩ :
          E.filtration.Group) ∈ E.lattice)
    (V : Q.Space → ℂ) (G : E.Space → ℂ)
    (hG : ∀ z : E.RealGroup,
      (∀ i, |torusPhaseLinear (normalizedMarkedPhase D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t m) z.coord i| ≤ 1 / 4) →
      G (QuotientGroup.mk z) = markedLocalCoefficientValue D.coefficientFreeFiltration
        D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
        D.coefficientFreeGenerator_mem_layer t m hm E (D.dependentWordIdeal 0 2 0) le_rfl Q hmap V z)
    (h : ZMod N) (hsmall : ∀ i, |affineCyclicTorusLocalLift u c h₀ h i| ≤ 1 / 4) (n : ℤ) :
    G (QuotientGroup.mk ((D.markedQuotientMultidegree t).realification.polynomialOrbitEval
      (correlationInput (h.val : ℤ) n) (D.localPhaseMarkedOrbit t x y u c h₀ m))) =
      V (QuotientGroup.mk (⟨D.dependentQuotientMap.toLinearMap.baseChange ℝ
        (∑ j : Fin s, (n : ℚ) ^ (j.val + 1) •
          ((x j).val + ∑ i, affineCyclicTorusLocalLift u c h₀ h i • (y j i).val))⟩ : Q.RealGroup)) := by
  let φ := normalizedMarkedPhase D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent t m
  let g : E.RealGroup := (D.markedQuotientMultidegree t).realification.polynomialOrbitEval
    (correlationInput (h.val : ℤ) n) (D.localPhaseMarkedOrbit t x y u c h₀ m)
  let γ : E.RealGroup := D.scaledLocalAffineCorrectingElement t u c h₀ m h
  let ε : E.RealGroup := D.localPhaseMarkedSmallElement t u c h₀ m h
  let z : E.RealGroup :=
    ⟨(lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t)).toLinearMap.baseChange ℝ
        (D.localPhaseMarkedLift t x y u c h₀ m h n)⟩
  have hγ : γ ∈ E.realLattice := D.scaledLocalAffineCorrectingElement_mem_realLattice
    t u c h₀ m E hdir h
  have hcoset : (QuotientGroup.mk g : E.Space) = QuotientGroup.mk (ε * z) := by
    calc
      _ = QuotientGroup.mk (g * γ⁻¹) :=
        (quotient_mk_mul_mem E.realLattice g ⟨γ⁻¹, E.realLattice.inv_mem hγ⟩).symm
      _ = _ := congrArg QuotientGroup.mk (D.localPhaseMarkedOrbit_lift_factorization t x y u c h₀ m hs h n)
  have hz : torusPhaseLinear φ z.coord = 0 := normalizedMarkedPhase_real_pure
    D.coefficientFreeFiltration D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent
    t m z.coord (D.localPhaseMarkedLift_pure t x y u c h₀ m h n)
  have hε : ε = realMarkedParameterElement D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos D.coefficientFreeGenerator_mem_layer t
        ((m : ℝ) • (fun i => -affineCyclicTorusLocalLift u c h₀ h i)) := by
    change realMarkedParameterElement D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos D.coefficientFreeGenerator_mem_layer t _ = _
    apply congrArg (realMarkedParameterElement D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos D.coefficientFreeGenerator_mem_layer t)
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_neg, neg_mul]
  change G (QuotientGroup.mk g) = _
  rw [hcoset, hε]
  apply (induced_marked_observable_scaled_parameter D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer hm E (D.dependentWordIdeal 0 2 0) le_rfl Q hmap V G hG
    (fun i => -affineCyclicTorusLocalLift u c h₀ h i)
    (fun i => by simpa only [abs_neg] using hsmall i) z hz).trans
  exact congrArg (fun a => V (QuotientGroup.mk (⟨a⟩ : Q.RealGroup)))
    (D.localPhaseMarkedLift_base_projection t x y u c h₀ m hm h n)

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module NilpotentLieBCHGroup VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N d e k l : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (t : ℕ) (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
  (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
  (u c : Fin t → ℝ) (h₀ : ZMod N) (m : ℕ) (hm : 0 < m) (hs : 1 ≤ s)
  (M : RationalFilteredNilmanifold
    (MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t) (s + 1) d)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s l)
  (Q : RationalFilteredNilmanifold D.DependentQuotient k e)
  (hφ : E.lattice ≤ Q.lattice.comap (mapOfSteps
    (hL := E.filtration.lowerCentralSeries_eq_bot) (hM := Q.filtration.lowerCentralSeries_eq_bot) D.dependentQuotientMap))
  (hmap : ∀ z : M.RealGroup, z ∈ M.realLattice →
    (⟨(D.markedDependentEvaluation t 0).baseChange ℝ z.coord⟩ : Q.RealGroup) ∈ Q.realLattice)
  (hdir : ∀ a : Fin t → ℤ,
    (⟨(m : ℚ) • markedQuotientDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t (fun i => (a i : ℚ))⟩ :
        M.filtration.Group) ∈ M.lattice)

include hs hdir

theorem induced_local_value_eq_nativeSpaceMap (V : Q.Space → ℂ) (G : M.Space → ℂ)
    (hG : ∀ z : M.RealGroup,
      (∀ i, |torusPhaseLinear (normalizedMarkedPhase D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t m) z.coord i| ≤ 1 / 4) →
      G (QuotientGroup.mk z) = markedLocalCoefficientValue D.coefficientFreeFiltration
        D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
        D.coefficientFreeGenerator_mem_layer t m hm M (D.dependentWordIdeal 0 2 0) le_rfl Q hmap V z)
    (a : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (h : ZMod N) (hsmall : ∀ i, |affineCyclicTorusLocalLift u c h₀ h i| ≤ 1 / 4)
    (ha : a.log = positiveUnivariate (fun j => (x j).val +
      ∑ i, affineCyclicTorusLocalLift u c h₀ h i • (y j i).val)) (n : ℤ) :
    G (QuotientGroup.mk ((D.markedQuotientMultidegree t).realification.polynomialOrbitEval
      (correlationInput (h.val : ℤ) n) (D.localPhaseMarkedOrbit t x y u c h₀ m))) =
      V (E.nativeSpaceMap Q D.dependentQuotientMap hφ (QuotientGroup.mk
        (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => n) a))) := by
  apply (D.localPhaseMarkedOrbit_induced_value t x y u c h₀ m hm hs M Q hmap hdir V G hG h hsmall n).trans
  have hcoord : (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => n) a).coord =
      ∑ j : Fin s, (n : ℚ) ^ (j.val + 1) •
        ((x j).val + ∑ i, affineCyclicTorusLocalLift u c h₀ h i • (y j i).val) := by
    rw [E.filtration.realification.polynomialOrbitEval_coord, ha]
    simp only [positiveUnivariate, map_sum, eval_monomial, Finsupp.prod_single_index, pow_zero]
  rw [nativeSpaceMap_mk]
  apply congrArg (fun z : Q.RealGroup => V (QuotientGroup.mk z))
  apply NilpotentLieBCHGroup.ext
  change _ = D.dependentQuotientMap.toLinearMap.baseChange ℝ _
  rw [hcoord]

variable [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [TopologicalSpace (ℝ ⊗[ℚ] D.DependentQuotient)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.DependentQuotient)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.DependentQuotient)]
  [T2Space (ℝ ⊗[ℚ] D.DependentQuotient)]

theorem exists_local_induced_comparison_correlation {A I J : Type*} [Fintype I] [Fintype J]
    {degree : ℕ} {z q₁ q₂ qV : ℝ} {S : Subgroup E.RealGroup} {T : Subgroup Q.RealGroup}
    (V : E.UnitVerticalObservable S I qV) (U : Q.UnitVerticalObservable T J qV)
    (G : J → M.Space → ℂ)
    (hG : ∀ j (z : M.RealGroup),
      (∀ i, |torusPhaseLinear (normalizedMarkedPhase D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t m) z.coord i| ≤ 1 / 4) →
      G j (QuotientGroup.mk z) = markedLocalCoefficientValue D.coefficientFreeFiltration
        D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
        D.coefficientFreeGenerator_mem_layer t m hm M (D.dependentWordIdeal 0 2 0) le_rfl Q hmap (U.observable j) z)
    (a v : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (h : ZMod N) (hsmall : ∀ i, |affineCyclicTorusLocalLift u c h₀ h i| ≤ 1 / 4)
    (ha : a.log = positiveUnivariate (fun j => (x j).val +
      ∑ i, affineCyclicTorusLocalLift u c h₀ h i • (y j i).val))
    (f : A → ZMod N → ℂ) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hI : (Fintype.card I : ℝ) ≤ Real.exp q₁) (hJ : (Fintype.card J : ℝ) ≤ Real.exp q₂)
    (B : NativeVectorCorrelation degree N z (fun ai : A × I => fun n =>
      f ai.1 n * star (V.observable ai.2 (QuotientGroup.mk
        (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => (n.val : ℤ)) v))))) :
    Nonempty (NativeVectorCorrelation degree N (z + q₁ + q₂)
      (fun ij : A × ((I × I) × (I × J)) => fun n =>
        f ij.1 n * star (G ij.2.2.2 (QuotientGroup.mk
          ((D.markedQuotientMultidegree t).realification.polynomialOrbitEval
            (correlationInput (h.val : ℤ) (n.val : ℤ)) (D.localPhaseMarkedOrbit t x y u c h₀ m)))) *
        star (V.observable ij.2.1.1 (QuotientGroup.mk
            (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => (n.val : ℤ)) v)) *
          star (V.observable ij.2.1.2 (QuotientGroup.mk
            (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => (n.val : ℤ)) a)))) *
        star (mapDifferenceObservable V U D.dependentQuotientMap hφ ij.2.2 (QuotientGroup.mk
          (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => (n.val : ℤ)) a))))) := by
  have hvalue (j : J) (n : ZMod N) := D.induced_local_value_eq_nativeSpaceMap
    t x y u c h₀ m hm hs M E Q hφ hmap hdir (U.observable j) (G j) (hG j) a h hsmall ha (n.val : ℤ)
  have htwo := exists_native_two_unit_comparison f
    (fun i n => V.observable i (QuotientGroup.mk
      (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => (n.val : ℤ)) v)))
    (fun i n => V.observable i (QuotientGroup.mk
      (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => (n.val : ℤ)) a)))
    (fun j n => U.observable j (E.nativeSpaceMap Q D.dependentQuotientMap hφ (QuotientGroup.mk
      (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => (n.val : ℤ)) a))))
    (fun n => V.unit _) (fun n => U.unit _) hq₁ hq₂ hI hJ B
  simpa only [hvalue, mapDifferenceObservable] using htwo

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativeProperAffineRecovery
noncomputable section
namespace OAI

section

namespace Erdos3.FreimanModel

def residueBlock {q : ℕ} [NeZero q] (x : ZMod q) : Fin 16 := by
  refine ⟨x.val / (q / 16 + 1), ?_⟩
  apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
  exact x.val_lt.trans (Nat.lt_mul_div_succ q (by decide))

def residueLift {q : ℕ} (x : ZMod q) : ℤ := x.val

theorem residueBlock_bounds {q : ℕ} [NeZero q] {x : ZMod q} {c : Fin 16}
    (hc : residueBlock x = c) :
    c.val * (q / 16 + 1) ≤ x.val ∧
      x.val ≤ c.val * (q / 16 + 1) + q / 16 := by
  have hdiv : x.val / (q / 16 + 1) = c.val := congrArg Fin.val hc
  have hmod := Nat.mod_lt x.val (Nat.succ_pos (q / 16))
  have hrem : x.val % (q / 16 + 1) ≤ q / 16 := Nat.le_of_lt_succ hmod
  have hid := Nat.mod_add_div x.val (q / 16 + 1)
  rw [hdiv, Nat.mul_comm (q / 16 + 1)] at hid
  omega

theorem residueLift_sum_cast {q : ℕ} [NeZero q] (T : Multiset (ZMod q)) :
    (((T.map residueLift).sum : ℤ) : ZMod q) = T.sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | @cons x T ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Int.cast_add, ih]
      simp [residueLift]

theorem residueLift_sum_bounds {q : ℕ} [NeZero q] {c : Fin 16}
    (T : Multiset (ZMod q)) (hT : T.card = 8)
    (hc : ∀ x ∈ T, residueBlock x = c) :
    (8 : ℤ) * (c.val * (q / 16 + 1) : ℕ) ≤ (T.map residueLift).sum ∧
      (T.map residueLift).sum ≤
        (8 : ℤ) * ((c.val * (q / 16 + 1) : ℕ) + (q / 16 : ℕ)) := by
  have hlo := Multiset.card_nsmul_le_sum
    (s := T.map residueLift) (a := ((c.val * (q / 16 + 1) : ℕ) : ℤ)) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      change ((c.val * (q / 16 + 1) : ℕ) : ℤ) ≤ (x.val : ℤ)
      exact_mod_cast (residueBlock_bounds (hc x hx)).1)
  have hhi := Multiset.sum_le_card_nsmul
    (s := T.map residueLift) (n := (((c.val * (q / 16 + 1) : ℕ) + (q / 16 : ℕ)) : ℤ)) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      change (x.val : ℤ) ≤ (((c.val * (q / 16 + 1) : ℕ) + (q / 16 : ℕ)) : ℤ)
      exact_mod_cast (residueBlock_bounds (hc x hx)).2)
  simpa only [Multiset.card_map, hT, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
    using And.intro hlo hhi

theorem residueLift_sum_sub_abs_lt {q : ℕ} [NeZero q] {c : Fin 16}
    (T U : Multiset (ZMod q)) (hT : T.card = 8) (hU : U.card = 8)
    (hcT : ∀ x ∈ T, residueBlock x = c) (hcU : ∀ x ∈ U, residueBlock x = c) :
    |(T.map residueLift).sum - (U.map residueLift).sum| < (q : ℤ) := by
  obtain ⟨hTlo, hThi⟩ := residueLift_sum_bounds T hT hcT
  obtain ⟨hUlo, hUhi⟩ := residueLift_sum_bounds U hU hcU
  have hdiv : (16 : ℤ) * (q / 16 : ℕ) ≤ q := by
    exact_mod_cast Nat.mul_div_le q 16
  have hq : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  rw [abs_lt]
  constructor <;> omega

theorem residueLift_sum_eq_iff {q : ℕ} [NeZero q] {c : Fin 16}
    (T U : Multiset (ZMod q)) (hT : T.card = 8) (hU : U.card = 8)
    (hcT : ∀ x ∈ T, residueBlock x = c) (hcU : ∀ x ∈ U, residueBlock x = c) :
    (T.map residueLift).sum = (U.map residueLift).sum ↔ T.sum = U.sum := by
  constructor
  · intro h
    simpa only [residueLift_sum_cast] using congrArg (fun z : ℤ => (z : ZMod q)) h
  · intro h
    have hsmall := abs_lt.mp (residueLift_sum_sub_abs_lt T U hT hU hcT hcU)
    have hdiv : (q : ℤ) ∣ (T.map residueLift).sum - (U.map residueLift).sum := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
      rw [Int.cast_sub, residueLift_sum_cast, residueLift_sum_cast, h, sub_self]
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
    simpa only [Int.natAbs_natCast] using
      int_natAbs_lt_of_neg_lt_and_lt hsmall.1 hsmall.2

end Erdos3.FreimanModel

end

section

namespace Erdos3.FreimanModel

variable {I : Type*} (q : I → ℕ) [∀ i, NeZero (q i)]

def cyclicProductLift (x : ∀ i, ZMod (q i)) : I → ℤ := fun i => residueLift (x i)

def cyclicProductBlock (x : ∀ i, ZMod (q i)) : I → Fin 16 := fun i => residueBlock (x i)

theorem cyclicProductLift_injective : Function.Injective (cyclicProductLift q) := by
  intro x y h
  funext i
  have hi := congrArg (fun z : ℤ => (z : ZMod (q i))) (congrFun h i)
  simpa [cyclicProductLift, residueLift] using hi

omit [∀ i, NeZero (q i)] in
theorem cyclicProductLift_sum_apply (T : Multiset (∀ i, ZMod (q i))) (i : I) :
    ((T.map (cyclicProductLift q)).sum) i = (T.map fun x => residueLift (x i)).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | @cons x T ih => simp [ih, cyclicProductLift]

omit [∀ i, NeZero (q i)] in
theorem cyclicProduct_sum_apply (T : Multiset (∀ i, ZMod (q i))) (i : I) :
    T.sum i = (T.map fun x => x i).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | @cons x T ih => simp [ih]

theorem cyclicProductLift_sum_eq_iff {c : I → Fin 16}
    (T U : Multiset (∀ i, ZMod (q i))) (hT : T.card = 8) (hU : U.card = 8)
    (hcT : ∀ x ∈ T, cyclicProductBlock q x = c)
    (hcU : ∀ x ∈ U, cyclicProductBlock q x = c) :
    (T.map (cyclicProductLift q)).sum = (U.map (cyclicProductLift q)).sum ↔ T.sum = U.sum := by
  have hi (i : I) :
      ((T.map (cyclicProductLift q)).sum) i = ((U.map (cyclicProductLift q)).sum) i ↔
        T.sum i = U.sum i := by
    rw [cyclicProductLift_sum_apply, cyclicProductLift_sum_apply,
      cyclicProduct_sum_apply, cyclicProduct_sum_apply]
    have ht : ∀ x ∈ T.map (fun x => x i), residueBlock x = c i := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      exact congrFun (hcT y hy) i
    have hu : ∀ x ∈ U.map (fun x => x i), residueBlock x = c i := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      exact congrFun (hcU y hy) i
    simpa only [Multiset.map_map, Function.comp_def] using
      residueLift_sum_eq_iff (T.map fun x => x i) (U.map fun x => x i)
        (by simpa only [Multiset.card_map] using hT)
        (by simpa only [Multiset.card_map] using hU) ht hu
  constructor
  · intro h
    funext i
    exact (hi i).mp (congrFun h i)
  · intro h
    funext i
    exact (hi i).mpr (congrFun h i)

theorem isAddFreimanIso_cyclicProductLift [Fintype I]
    (A : Finset (∀ i, ZMod (q i))) {c : I → Fin 16}
    (hc : ∀ x ∈ A, cyclicProductBlock q x = c) :
    IsAddFreimanIso 8 (A : Set _) (A.image (cyclicProductLift q) : Set (I → ℤ))
      (cyclicProductLift q) := by
  refine ⟨⟨?_, (cyclicProductLift_injective q).injOn, ?_⟩, ?_⟩
  · intro x hx
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  · intro x hx
    exact Finset.mem_image.mp hx
  · intro T U hTA hUA hT hU
    exact cyclicProductLift_sum_eq_iff q T U hT hU
      (fun x hx => hc x (hTA hx)) (fun x hx => hc x (hUA hx))

theorem exists_large_cyclicProduct_integer_lift [Fintype I]
    (A : Finset (∀ i, ZMod (q i))) (hA : A.Nonempty) :
    ∃ J : Finset (∀ i, ZMod (q i)), J.Nonempty ∧ J ⊆ A ∧
      A.card ≤ 16 ^ Fintype.card I * J.card ∧
      IsAddFreimanIso 8 (J : Set _) (J.image (cyclicProductLift q) : Set (I → ℤ))
        (cyclicProductLift q) := by
  classical
  obtain ⟨c, hJ, hsize⟩ := exists_nonempty_large_fiber A hA (cyclicProductBlock q)
  let J := A.filter fun x => cyclicProductBlock q x = c
  refine ⟨J, hJ, Finset.filter_subset _ _, ?_, ?_⟩
  · simpa only [Fintype.card_fun, Fintype.card_fin] using hsize
  · apply isAddFreimanIso_cyclicProductLift q J
    intro x hx
    exact (Finset.mem_filter.mp hx).2

end Erdos3.FreimanModel

end

section

namespace Erdos3.FreimanModel

open scoped Pointwise

theorem exists_dense_cyclic_model_of_integer_vectors {I : Type*} [Fintype I]
    (A : Finset (I → ℤ)) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hsmall : ((A - A).card : ℝ) ≤ K * A.card) (s : ℕ) (hs : 0 < s) :
    ∃ (N : ℕ) (J : Finset (I → ℤ)) (B : Finset (ZMod N)) (f : (I → ℤ) → ZMod N),
      0 < N ∧ J.Nonempty ∧ J ⊆ A ∧ A.card ≤ (2 * s) * J.card ∧
      B.Nonempty ∧ B = J.image f ∧ B.card = J.card ∧
      IsAddFreimanIso s (J : Set _) (B : Set _) f ∧
      (N : ℝ) ≤ 2 * K ^ (2 * s) * A.card ∧
      (4 * (s : ℝ) * K ^ (2 * s))⁻¹ ≤ (B.card : ℝ) / N := by
  classical
  obtain ⟨e, he⟩ := exists_integer_freiman_embedding A s
  let X := A.image e
  have hX : X.Nonempty := hA.image e
  have hXcard : X.card = A.card := Finset.card_image_of_injOn he.bijOn.injOn
  have hXsmall : ((X - X).card : ℝ) ≤ K * X.card := by
    have hdiff : X - X = (A - A).image e := by
      ext z
      simp only [X, Finset.mem_sub, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, e.map_sub x y⟩
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, (e.map_sub x y).symm⟩
    rw [hdiff, hXcard]
    exact (show (((A - A).image e).card : ℝ) ≤ (A - A).card by
      exact_mod_cast Finset.card_image_le).trans hsmall
  obtain ⟨N, X', B, g, hN, hX'ne, hX'sub, hsize, hBne, hB, hBcard,
      hg, hNsize, hdensity⟩ := exists_dense_cyclic_model X hX hK hXsmall s hs
  let J := A.filter fun x => e x ∈ X'
  have hJA : J ⊆ A := Finset.filter_subset _ _
  have hJimage : J.image e = X' := by
    ext z
    constructor
    · rintro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hx).2
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hX'sub hz)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hz⟩, rfl⟩
  have heJ : IsAddFreimanIso s (J : Set _) (X' : Set ℤ) e := by
    apply he.subset hJA
    refine ⟨?_, he.bijOn.injOn.mono hJA, ?_⟩
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro z hz
      rw [← hJimage] at hz
      exact Finset.mem_image.mp hz
  have hJcard : X'.card = J.card := by
    rw [← hJimage]
    exact Finset.card_image_of_injOn heJ.bijOn.injOn
  have hJne : J.Nonempty := by
    apply Finset.card_pos.mp
    rw [← hJcard]
    exact hX'ne.card_pos
  have hJsize : A.card ≤ (2 * s) * J.card := by
    simpa only [hXcard, hJcard] using hsize
  have hBimage : B = J.image (g ∘ e) := by
    rw [hB, ← hJimage, Finset.image_image]
  have hNsize' : (N : ℝ) ≤ 2 * K ^ (2 * s) * A.card := by
    simpa only [hXcard] using hNsize
  exact ⟨N, J, B, g ∘ e, hN, hJne, hJA, hJsize, hBne, hBimage,
    hBcard.trans hJcard, hg.comp heJ, hNsize', hdensity⟩

end Erdos3.FreimanModel

end

section

namespace Erdos3.FreimanModel

open scoped Pointwise

theorem exists_dense_cyclicProduct_integer_model {I : Type*} [Fintype I]
    (q : I → ℕ) [∀ i, NeZero (q i)] (A : Finset (∀ i, ZMod (q i)))
    (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hsmall : ((A - A).card : ℝ) ≤ K * A.card) :
    ∃ (N : ℕ) (J : Finset (∀ i, ZMod (q i))) (B : Finset (ZMod N))
      (g : (I → ℤ) → ZMod N),
      0 < N ∧ J.Nonempty ∧ J ⊆ A ∧
      A.card ≤ 16 ^ (Fintype.card I + 1) * J.card ∧
      B.Nonempty ∧ B = (J.image (cyclicProductLift q)).image g ∧ B.card = J.card ∧
      IsAddFreimanIso 8 (J : Set _) (J.image (cyclicProductLift q) : Set (I → ℤ))
        (cyclicProductLift q) ∧
      IsAddFreimanIso 8 (J.image (cyclicProductLift q) : Set (I → ℤ)) (B : Set _) g ∧
      (N : ℝ) ≤ 2 * (K * 16 ^ Fintype.card I) ^ 16 * A.card ∧
      (32 * (K * 16 ^ Fintype.card I) ^ 16)⁻¹ ≤ (B.card : ℝ) / N := by
  classical
  obtain ⟨A₀, hA₀, hA₀A, hlarge, he⟩ := exists_large_cyclicProduct_integer_lift q A hA
  let e := cyclicProductLift q
  let X := A₀.image e
  let R : ℝ := K * 16 ^ Fintype.card I
  have hR : 0 < R := mul_pos hK (by positivity)
  have hX : X.Nonempty := hA₀.image e
  have hXcard : X.card = A₀.card := Finset.card_image_of_injOn he.bijOn.injOn
  have hdiff : (X - X).card = (A₀ - A₀).card :=
    card_difference_image_of_freiman A₀ e (he.mono (hmn := by decide))
  have hsub : A₀ - A₀ ⊆ A - A := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
    exact Finset.mem_sub.mpr ⟨a, hA₀A ha, b, hA₀A hb, rfl⟩
  have hlargeR : (A.card : ℝ) ≤ 16 ^ Fintype.card I * A₀.card := by
    exact_mod_cast hlarge
  have hXsmall : ((X - X).card : ℝ) ≤ R * X.card := by
    rw [hdiff, hXcard]
    calc
      ((A₀ - A₀).card : ℝ) ≤ (A - A).card := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ K * A.card := hsmall
      _ ≤ K * (16 ^ Fintype.card I * A₀.card) := mul_le_mul_of_nonneg_left hlargeR hK.le
      _ = R * A₀.card := by simp only [R, mul_assoc]
  obtain ⟨N, X', B, g, hN, hX', hX'X, hsize, hB, hBimage, hBcard, hg, hNsize, hdensity⟩ :=
    exists_dense_cyclic_model_of_integer_vectors X hX hR hXsmall 8 (by decide)
  let J := A₀.filter fun x => e x ∈ X'
  have hJA₀ : J ⊆ A₀ := Finset.filter_subset _ _
  have hJimage : J.image e = X' := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hx).2
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hX'X hz)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hz⟩, rfl⟩
  have heJ : IsAddFreimanIso 8 (J : Set _) (X' : Set (I → ℤ)) e := by
    apply he.subset hJA₀
    refine ⟨?_, he.bijOn.injOn.mono hJA₀, ?_⟩
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro z hz
      rw [← hJimage] at hz
      exact Finset.mem_image.mp hz
  have hJcard : X'.card = J.card := by
    rw [← hJimage]
    exact Finset.card_image_of_injOn heJ.bijOn.injOn
  have hJ : J.Nonempty := by
    apply Finset.card_pos.mp
    rw [← hJcard]
    exact hX'.card_pos
  have hsize₀ : A₀.card ≤ 16 * J.card := by
    simpa only [hXcard, hJcard, Nat.reduceMul] using hsize
  have hsize' : A.card ≤ 16 ^ (Fintype.card I + 1) * J.card := by
    calc
      A.card ≤ 16 ^ Fintype.card I * A₀.card := hlarge
      _ ≤ 16 ^ Fintype.card I * (16 * J.card) := Nat.mul_le_mul_left _ hsize₀
      _ = _ := by rw [pow_succ, mul_assoc]
  have hBimage' : B = (J.image e).image g := by
    rw [hJimage]
    exact hBimage
  have hNsize' : (N : ℝ) ≤ 2 * R ^ 16 * A.card := by
    have hcard : (X.card : ℝ) ≤ A.card := by rw [hXcard]; exact_mod_cast Finset.card_le_card hA₀A
    have hn : (N : ℝ) ≤ 2 * R ^ 16 * X.card := by
      simpa only [Nat.reduceMul] using hNsize
    exact hn.trans
      (mul_le_mul_of_nonneg_left hcard (by positivity))
  refine ⟨N, J, B, g, hN, hJ, hJA₀.trans hA₀A, hsize', hB, hBimage',
    hBcard.trans hJcard, ?_, ?_, hNsize', ?_⟩
  · change IsAddFreimanIso 8 (J : Set _) (J.image e : Set (I → ℤ)) e
    rw [hJimage]
    exact heJ
  · change IsAddFreimanIso 8 (J.image e : Set (I → ℤ)) (B : Set _) g
    rw [hJimage]
    exact hg
  · norm_num only [Nat.reduceMul, Nat.cast_ofNat, mul_one] at hdensity
    simpa only [R, show (4 : ℝ) * 8 = 32 by norm_num] using hdensity

end Erdos3.FreimanModel

end

section

namespace Erdos3.FreimanModel

open scoped Pointwise

variable {I : Type*}

def variableIntegerGraphLift (N : ℕ) (M : I → ℕ)
    (x : ZMod N × (∀ i, ZMod (M i))) : Option I → ℤ :=
  cyclicProductLift (variableRoundedGraphModuli N M)
    (variableRoundedGraphCoordinateEquiv N M x)

def variableIntegerGraphReduction (N : ℕ) (M : I → ℕ) :
    (Option I → ℤ) →+ (ZMod N × (∀ i, ZMod (M i))) where
  toFun z := ((z none : ZMod N), fun i => (z (some i) : ZMod (M i)))
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] theorem variableIntegerGraphReduction_lift (N : ℕ) (M : I → ℕ)
    [NeZero N] [∀ i, NeZero (M i)] (x : ZMod N × (∀ i, ZMod (M i))) :
    variableIntegerGraphReduction N M (variableIntegerGraphLift N M x) = x := by
  apply Prod.ext
  · change (((x.1.val : ℤ) : ZMod N)) = x.1
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  · funext i
    change ((((x.2 i).val : ℤ) : ZMod (M i))) = x.2 i
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

@[simp] theorem variableIntegerGraphLift_none (N : ℕ) (M : I → ℕ)
    (x : ZMod N × (∀ i, ZMod (M i))) :
    variableIntegerGraphLift N M x none = (x.1.val : ℤ) := rfl

@[simp] theorem variableIntegerGraphLift_some (N : ℕ) (M : I → ℕ)
    (x : ZMod N × (∀ i, ZMod (M i))) (i : I) :
    variableIntegerGraphLift N M x (some i) = ((x.2 i).val : ℤ) := rfl

theorem variableIntegerGraphLift_injective (N : ℕ) (M : I → ℕ)
    [NeZero N] [∀ i, NeZero (M i)] : Function.Injective (variableIntegerGraphLift N M) := by
  intro x y h
  have heq := congrArg (variableIntegerGraphReduction N M) h
  simpa only [variableIntegerGraphReduction_lift] using heq

theorem exists_variableIntegerGraph_cyclic_model [Fintype I]
    (N : ℕ) (M : I → ℕ) [NeZero N] [∀ i, NeZero (M i)]
    (A : Finset (ZMod N × (∀ i, ZMod (M i)))) (hA : A.Nonempty)
    {K : ℝ} (hK : 0 < K) (hsmall : ((A - A).card : ℝ) ≤ K * A.card) :
    ∃ (Q : ℕ) (S : Finset (Option I → ℤ)) (B : Finset (ZMod Q))
      (g : (Option I → ℤ) → ZMod Q),
      0 < Q ∧ S.Nonempty ∧ S ⊆ A.image (variableIntegerGraphLift N M) ∧
      A.card ≤ 16 ^ (Fintype.card I + 2) * S.card ∧
      B.Nonempty ∧ B = S.image g ∧ B.card = S.card ∧
      IsAddFreimanIso 8 (S : Set _) (B : Set _) g ∧
      (Q : ℝ) ≤ 2 * (K * 16 ^ (Fintype.card I + 1)) ^ 16 * A.card ∧
      (32 * (K * 16 ^ (Fintype.card I + 1)) ^ 16)⁻¹ ≤ (B.card : ℝ) / Q := by
  classical
  let q : Option I → ℕ := variableRoundedGraphModuli N M
  let _ : ∀ i, NeZero (q i) := variableRoundedGraphModuli_neZero N M
  let e := variableRoundedGraphCoordinateEquiv (I := I) N M
  let X := A.image e
  have he : IsAddFreimanIso 8 (A : Set _) (X : Set _) e :=
    isAddFreimanIso_of_injOn_iterated_sums e.toAddMonoidHom A 8
      e.injective.injOn e.injective.injOn
  have hX : X.Nonempty := hA.image e
  have hXcard : X.card = A.card := Finset.card_image_of_injOn e.injective.injOn
  have hXsmall : ((X - X).card : ℝ) ≤ K * X.card := by
    rw [card_difference_image_of_freiman A e (he.mono (hmn := by decide)), hXcard]
    exact hsmall
  obtain ⟨Q, J, B, g, hQ, hJ, hJX, hsize, hB, hBimage, hBcard, hlift, hg,
      hQsize, hdensity⟩ := exists_dense_cyclicProduct_integer_model q X hX hK hXsmall
  let S := J.image (cyclicProductLift q)
  have hScard : S.card = J.card := Finset.card_image_of_injOn hlift.bijOn.injOn
  have hSA : S ⊆ A.image (variableIntegerGraphLift N M) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hJX hx)
    exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  refine ⟨Q, S, B, g, hQ, hJ.image _, hSA, ?_, hB, hBimage,
    hBcard.trans hScard.symm, hg, ?_, ?_⟩
  · simpa only [hXcard, hScard, Fintype.card_option, Nat.add_assoc] using hsize
  · simpa only [hXcard, Fintype.card_option] using hQsize
  · simpa only [Fintype.card_option] using hdensity

end Erdos3.FreimanModel

end

section

namespace Erdos3.FreimanModel

open scoped Pointwise BigOperators
open CyclicCrootSisask

theorem exists_bounded_affine_box_of_cyclic_model {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Q : ℕ} [NeZero Q] (A : Finset G) (hA : A.Nonempty) (B : Finset (ZMod Q))
    (hB : B.Nonempty) (f : G → ZMod Q) (hf : IsAddFreimanIso 8 (A : Set _) (B : Set _) f)
    {p : ℝ} (hp : 0 ≤ p) (hdensity : Real.exp (-p) * Q ≤ (B.card : ℝ)) :
    ∃ F ⊆ A, F.Nonempty ∧
      Real.exp (-(quarticBogolyubovProgressionConstant * (p + 1) ^ 8)) * A.card ≤ (F.card : ℝ) ∧
      ∃ (r : ℕ) (R : Fin r → ℕ) (Φ : (Fin r → ℤ) →+ G) (base : G),
        (r : ℝ) ≤ 2 + quarticBogolyubovConstant * (p + 1) ^ 4 ∧
        (∏ i, (2 * R i + 1)) ≤ Q ∧
        Set.InjOn Φ {x | ∀ i, |x i| ≤ (R i : ℤ)} ∧
        ∀ a ∈ F, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ a = base + Φ x := by
  classical
  obtain ⟨T, hrank, hT, hTsub, hTsize⟩ := exists_quartic_bogolyubov_progression B hp hdensity
  obtain ⟨L, hmap, hinj, hzero, hadd⟩ := exists_fourfold_lift_of_eight_iso A B hB f hf
  have hpair (x y z t : T.Param) (h : T.eval x + T.eval y = T.eval z + T.eval t) :
      L (T.eval x) + L (T.eval y) = L (T.eval z) + L (T.eval t) :=
    (hadd _ (hTsub (T.eval_mem_carrier x)) _ (hTsub (T.eval_mem_carrier y))
      _ (hTsub (T.eval_mem_carrier z)) _ (hTsub (T.eval_mem_carrier t))).mpr h
  let Φ := T.freimanHom L
  let S := T.coefficientBox.image Φ
  have hS : S ⊆ 2 • A - 2 • A := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, rfl⟩ := T.mem_coefficientBox.mp hx
    change T.freimanHom L (T.coeff y) ∈ _
    rw [T.freimanHom_coeff L hzero hpair]
    exact hmap (hTsub (T.eval_mem_carrier y))
  have hScard : S.card = T.carrier.card := by
    change (T.coefficientBox.image (T.freimanHom L)).card = T.carrier.card
    rw [T.image_freimanHom L hzero hpair]
    exact Finset.card_image_of_injOn (hinj.mono hTsub)
  have hbound : ((A - S).card : ℝ) ≤ (Q : ℝ) := by
    have h := card_sub_le_of_fourfold_subset A S f (hf.mono (hmn := by decide)) hS
    have h' : (A - S).card ≤ Q := by simpa only [ZMod.card] using h
    exact_mod_cast h'
  have hsize : Real.exp (-(quarticBogolyubovProgressionConstant * (p + 1) ^ 8)) * Q ≤
      (S.card : ℝ) := by rw [hScard]; exact hTsize
  obtain ⟨base, _hbase, F, hFA, hF, hFsize, hFsub⟩ := exists_dense_translate A S hA
    (Real.exp_pos _) (by exact_mod_cast NeZero.pos Q) hbound hsize
  refine ⟨F, hFA, hF, hFsize, T.rank, T.radius, Φ, base, hrank, ?_, ?_, ?_⟩
  · rw [← T.card_carrier_of_proper hT]
    simpa only [ZMod.card] using Finset.card_le_univ T.carrier
  · intro x hx y hy hxy
    exact T.freimanHom_injOn hT L (hinj.mono hTsub) hzero hpair
      (T.mem_coefficientBox_iff_abs_le.mpr hx) (T.mem_coefficientBox_iff_abs_le.mpr hy) hxy
  · intro a ha
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (hFsub a ha)
    refine ⟨x, T.mem_coefficientBox_iff_abs_le.mp hx, ?_⟩
    rw [heq]
    abel

end Erdos3.FreimanModel

end

section

namespace Erdos3.NativeRankRelation.CommonData

open scoped Pointwise BigOperators
open CyclicCrootSisask

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem integer_graph_affine_model {I : Type*} [Fintype I]
    (a : ZMod N → I → ℝ) (c : I → ℝ) (M l : I → ℕ) [∀ i, NeZero (M i)] (ε : I → ℝ)
    (hsmall : ∀ i, (M i : ℝ) * l i * ε i ≤ 1)
    (hnear : ∀ t ∈ D.quadruples, ∃ q ∈ coordinateDenominatorGrid l,
      ∀ i, |c i + (a (rankQuadrupleParameters t 1) i + a (rankQuadrupleParameters t 2) i -
        a (rankQuadrupleParameters t 0) i - a (rankQuadrupleParameters t 3) i) - q i| ≤ ε i) :
    let K := Real.exp (P + 13 * Fintype.card I)
    let z := roundedModelLogBudget P (Fintype.card I)
    let δ := Real.exp (-(quarticBogolyubovProgressionConstant * (z + 1) ^ 8))
    let v := fun h => variableRoundedCoefficient M l (a h)
    ∃ J' ⊆ H, J'.Nonempty ∧
      δ * ((2 ^ 4 : ℝ)⁻¹ * K⁻¹ * H.card) ≤ 16 ^ (Fintype.card I + 2) * (J'.card : ℝ) ∧
      ∃ (r : ℕ) (R : Fin r → ℕ)
        (Φ : (Fin r → ℤ) →+ (Option I → ℤ))
        (base : Option I → ℤ),
        (r : ℝ) ≤ 2 + quarticBogolyubovConstant * (z + 1) ^ 4 ∧
        ((∏ i, (2 * R i + 1) : ℕ) : ℝ) ≤
          2 * ((2 ^ 14 : ℝ) * K ^ 6 * 16 ^ (Fintype.card I + 1)) ^ 16 * H.card ∧
        Set.InjOn Φ {x | ∀ i, |x i| ≤ (R i : ℤ)} ∧
        ∀ h ∈ J', ∃ x : Fin r → ℤ,
          (∀ i, |x i| ≤ (R i : ℤ)) ∧
            FreimanModel.variableIntegerGraphLift N M (h, v h) = base + Φ x := by
  intro K z δ v
  classical
  obtain ⟨J, hJH, hJ, hsize, hsmallJ⟩ :=
    D.variable_graph_small_difference a c M l ε hsmall hnear
  let A := additiveGraph J v
  have hA : A.Nonempty := hJ.image _
  have hAsmall : ((A - A).card : ℝ) ≤ (2 ^ 14 : ℝ) * K ^ 6 * A.card := by
    simpa only [A, additiveGraph_card] using hsmallJ
  obtain ⟨Q, S, B, f, hQ, hS, hSA, hASsize, hB, _hBimage, _hBcard, hf,
      hQsize, hdensity⟩ :=
    FreimanModel.exists_variableIntegerGraph_cyclic_model N M A hA
      (by dsimp [K]; positivity) hAsmall
  let _ : NeZero Q := ⟨hQ.ne'⟩
  have hdensity' : Real.exp (-z) * Q ≤ (B.card : ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hQ : (0 : ℝ) < Q)).mp
    exact (exp_neg_roundedModelLogBudget_le_density P (Fintype.card I)).trans hdensity
  obtain ⟨F, hFS, hF, hFsize, r, R, Φ, base, hrank, hbox, hinj, hrepr⟩ :=
    FreimanModel.exists_bounded_affine_box_of_cyclic_model S hS B hB f hf
      (roundedModelLogBudget_nonneg P (Fintype.card I)) hdensity'
  have hboxSize : ((∏ i, (2 * R i + 1) : ℕ) : ℝ) ≤
      2 * ((2 ^ 14 : ℝ) * K ^ 6 * 16 ^ (Fintype.card I + 1)) ^ 16 * H.card := by
    have hcast : ((∏ i, (2 * R i + 1) : ℕ) : ℝ) ≤ Q := by exact_mod_cast hbox
    have hJcard : (A.card : ℝ) ≤ H.card := by
      rw [show A.card = J.card from additiveGraph_card J v]
      exact_mod_cast Finset.card_le_card hJH
    exact hcast.trans (hQsize.trans (mul_le_mul_of_nonneg_left hJcard (by positivity)))
  have hFA : F ⊆ A.image (FreimanModel.variableIntegerGraphLift N M) := hFS.trans hSA
  let π : (Option I → ℤ) → ZMod N := fun z => (z none : ZMod N)
  have hback (z : Option I → ℤ) (hz : z ∈ F) :
      π z ∈ J ∧ FreimanModel.variableIntegerGraphLift N M (π z, v (π z)) = z := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hFA hz)
    obtain ⟨hyJ, hyv⟩ := (mem_additiveGraph_iff J v y).mp hy
    have hπ : π (FreimanModel.variableIntegerGraphLift N M y) = y.1 := by
      simp [π]
    rw [hπ]
    exact ⟨hyJ, congrArg (FreimanModel.variableIntegerGraphLift N M) (Prod.ext rfl hyv.symm)⟩
  let J' := F.image π
  have hπinj : Set.InjOn π (F : Set _) := by
    intro x hx y hy hxy
    calc
      x = FreimanModel.variableIntegerGraphLift N M (π x, v (π x)) := (hback x hx).2.symm
      _ = FreimanModel.variableIntegerGraphLift N M (π y, v (π y)) := by rw [hxy]
      _ = y := (hback y hy).2
  have hFcard : F.card = J'.card := (Finset.card_image_of_injOn hπinj).symm
  have hJ' : J' ⊆ H := by
    intro h hh
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hh
    exact hJH (hback z hz).1
  have hJS : (J.card : ℝ) ≤ 16 ^ (Fintype.card I + 2) * (S.card : ℝ) := by
    have h : J.card ≤ 16 ^ (Fintype.card I + 2) * S.card := by
      simpa only [A, additiveGraph_card] using hASsize
    exact_mod_cast h
  have hretain : δ * (S.card : ℝ) ≤ (J'.card : ℝ) := by
    simpa only [hFcard] using hFsize
  refine ⟨J', hJ', hF.image _, ?_, r, R, Φ, base, hrank, hboxSize, hinj, ?_⟩
  · calc
      _ ≤ δ * (J.card : ℝ) := mul_le_mul_of_nonneg_left hsize (Real.exp_pos _).le
      _ ≤ δ * (16 ^ (Fintype.card I + 2) * (S.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hJS (Real.exp_pos _).le
      _ = 16 ^ (Fintype.card I + 2) * (δ * S.card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hretain (by positivity)
  · intro h hh
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hh
    rw [(hback z hz).2]
    exact hrepr z hz

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open scoped BigOperators Pointwise
open CyclicCrootSisask

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem integer_affine_graph_recovery {I : Type*} [Fintype I]
    (a : ZMod N → I → ℝ) (c : I → ℝ) (l : I → ℕ) (hl : ∀ i, 0 < l i)
    (ε : I → ℝ) (hε : ∀ i, 0 < ε i) (hsmall : ∀ i, 2 * (l i : ℝ) * ε i ≤ 1)
    (hnear : ∀ t ∈ D.quadruples, ∃ q ∈ coordinateDenominatorGrid l,
      ∀ i, |c i + (a (rankQuadrupleParameters t 1) i + a (rankQuadrupleParameters t 2) i -
        a (rankQuadrupleParameters t 0) i - a (rankQuadrupleParameters t 3) i) - q i| ≤ ε i) :
    let K := Real.exp (P + 13 * Fintype.card I)
    let z := roundedModelLogBudget P (Fintype.card I)
    let δ := Real.exp (-(quarticBogolyubovProgressionConstant * (z + 1) ^ 8))
    ∃ M : I → ℕ, (∀ i, 0 < M i) ∧
      (∀ i, (M i : ℝ) * l i * ε i ≤ 1) ∧
      (∀ i, 1 / ((M i : ℝ) * l i) ≤ 2 * ε i) ∧
      ∃ J' ⊆ H, J'.Nonempty ∧
        δ * ((2 ^ 4 : ℝ)⁻¹ * K⁻¹ * H.card) ≤ 16 ^ (Fintype.card I + 2) * (J'.card : ℝ) ∧
        ∃ (r : ℕ) (R : Fin r → ℕ)
          (Φ : (Fin r → ℤ) →+ (Option I → ℤ))
          (base : Option I → ℤ),
          (r : ℝ) ≤ 2 + quarticBogolyubovConstant * (z + 1) ^ 4 ∧
          ((∏ i, (2 * R i + 1) : ℕ) : ℝ) ≤
            2 * ((2 ^ 14 : ℝ) * K ^ 6 * 16 ^ (Fintype.card I + 1)) ^ 16 * H.card ∧
          Set.InjOn Φ {x | ∀ i, |x i| ≤ (R i : ℤ)} ∧
          (let reduce := FreimanModel.variableIntegerGraphReduction N M
           let ψ := (AddMonoidHom.snd (ZMod N) (∀ i, ZMod (M i))).comp (reduce.comp Φ)
           let α := variableCoefficientLift l (reduce base).2
           let β := fun j => variableCoefficientLift l (ψ (Pi.single j 1))
           (∀ i, α i ∈ Set.Ico (0 : ℝ) (1 / l i)) ∧
           (∀ j i, β j i ∈ Set.Ico (0 : ℝ) (1 / l i)) ∧
           ∀ h ∈ J', ∃ x : Fin r → ℤ,
             (∀ i, |x i| ≤ (R i : ℤ)) ∧
             (h.val : ℤ) = base none + Φ x none ∧
             FreimanModel.variableIntegerGraphLift N M
               (h, variableRoundedCoefficient M l (a h)) = base + Φ x ∧
             (∀ y : Fin r → ℤ, (∀ i, |y i| ≤ (R i : ℤ)) →
               FreimanModel.variableIntegerGraphLift N M
                 (h, variableRoundedCoefficient M l (a h)) = base + Φ y → y = x) ∧
             ∃ q ∈ coordinateDenominatorGrid l, ∀ i,
               |a h i - (α + ∑ j, (x j : ℝ) • β j) i - q i| ≤ 2 * ε i) := by
  intro K z δ
  obtain ⟨M, hM, hMsmall, hMerror⟩ := exists_coordinate_rounding_moduli l hl ε hε hsmall
  let _ : ∀ i, NeZero (M i) := fun i => ⟨(hM i).ne'⟩
  obtain ⟨J', hJH, hJ, hsize, r, R, Φ, base, hrank, hbox, hinj, hrepr⟩ :=
    D.integer_graph_affine_model a c M l ε hMsmall hnear
  refine ⟨M, hM, hMsmall, hMerror, J', hJH, hJ, hsize, r, R, Φ, base,
    hrank, hbox, hinj, ?_⟩
  dsimp only
  refine ⟨variableCoefficientLift_mem_Ico l hl _, ?_, ?_⟩
  · intro j
    exact variableCoefficientLift_mem_Ico l hl _
  · intro h hh
    obtain ⟨x, hx, heq⟩ := hrepr h hh
    refine ⟨x, hx, ?_, heq, ?_, ?_⟩
    · exact congrFun heq none
    · intro y hy hey
      exact hinj hy hx (add_left_cancel (hey.symm.trans heq))
    · let reduce := FreimanModel.variableIntegerGraphReduction N M
      have hred : (h, variableRoundedCoefficient M l (a h)) =
          reduce base + reduce (Φ x) := by
        have hr := congrArg reduce heq
        simpa only [reduce, FreimanModel.variableIntegerGraphReduction_lift, map_add] using hr
      obtain ⟨q, hq, herr⟩ := exists_variable_unrounded_affine l hl (reduce base).2
        ((AddMonoidHom.snd (ZMod N) (∀ i, ZMod (M i))).comp (reduce.comp Φ)) x (a h)
        (congrArg Prod.snd hred)
      exact ⟨q, hq, fun i => (herr i).trans (hMerror i)⟩

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open scoped Pointwise BigOperators
open CyclicCrootSisask

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem proper_integer_graph_affine_model {I : Type*} [Fintype I]
    (a : ZMod N → I → ℝ) (c : I → ℝ) (M l : I → ℕ) [∀ i, NeZero (M i)] (ε : I → ℝ)
    (hsmall : ∀ i, (M i : ℝ) * l i * ε i ≤ 1)
    (hnear : ∀ t ∈ D.quadruples, ∃ q ∈ coordinateDenominatorGrid l,
      ∀ i, |c i + (a (rankQuadrupleParameters t 1) i + a (rankQuadrupleParameters t 2) i -
        a (rankQuadrupleParameters t 0) i - a (rankQuadrupleParameters t 3) i) - q i| ≤ ε i) :
    let K := Real.exp (P + 13 * Fintype.card I)
    let z := roundedModelLogBudget P (Fintype.card I)
    let δ := Real.exp (-(quarticBogolyubovProgressionConstant * (z + 1) ^ 8))
    let v := fun h => variableRoundedCoefficient M l (a h)
    ∃ J₀ ⊆ H, J₀.Nonempty ∧
      δ * ((2 ^ 4 : ℝ)⁻¹ * K⁻¹ * H.card) ≤ 16 ^ (Fintype.card I + 2) * (J₀.card : ℝ) ∧
      ∃ (r : ℕ) (R : Fin r → ℕ) (Φ : (Fin r → ℤ) →+ (Option I → ℤ)),
        (r : ℝ) ≤ 2 + quarticBogolyubovConstant * (z + 1) ^ 4 ∧
        ((∏ i, (2 * R i + 1) : ℕ) : ℝ) ≤
          2 * ((2 ^ 14 : ℝ) * K ^ 6 * 16 ^ (Fintype.card I + 1)) ^ 16 * H.card ∧
        (let k := (2 ^ r * ∏ i, (2 * R i + 1)) / J₀.card + 1
         let reduce := FreimanModel.variableIntegerGraphReduction N M
         let η := (AddMonoidHom.fst (ZMod N) (∀ i, ZMod (M i))).comp (reduce.comp Φ)
         ∃ J ⊆ J₀, J.Nonempty ∧ J₀.card ≤ (4 * k) ^ r * J.card ∧
           ∃ base : Option I → ℤ,
             Set.InjOn η (centeredIntegerBox (fun i => R i / (2 * k)) : Set _) ∧
             ∀ h ∈ J, ∃ x : Fin r → ℤ,
               (∀ i, |x i| ≤ (R i / (2 * k) : ℕ)) ∧
               FreimanModel.variableIntegerGraphLift N M (h, v h) = base + Φ x) := by
  intro K z δ v
  classical
  obtain ⟨J₀, hJ₀H, hJ₀, hsize, r, R, Φ, base, hrank, hvolume, _hfull, hrepr⟩ :=
    D.integer_graph_affine_model a c M l ε hsmall hnear
  let reduce := FreimanModel.variableIntegerGraphReduction N M
  let η := (AddMonoidHom.fst (ZMod N) (∀ i, ZMod (M i))).comp (reduce.comp Φ)
  have hall (h : {h // h ∈ J₀}) : ∃ x : Fin r → ℤ,
      (∀ i, |x i| ≤ (R i : ℤ)) ∧
      FreimanModel.variableIntegerGraphLift N M (h.val, v h.val) = base + Φ x :=
    hrepr h.val h.property
  choose x hx hgraph using hall
  have hspace (h : {h // h ∈ J₀}) : h.val = (reduce base).1 + η (x h) := by
    change h.val = (reduce base).1 + (reduce (Φ (x h))).1
    have hh := congrArg (fun y => (reduce y).1) (hgraph h)
    simpa only [reduce, FreimanModel.variableIntegerGraphReduction_lift, map_add,
      Prod.fst_add] using hh
  obtain ⟨J, hJJ₀, hJ, hretain, t, hproper, hsmallBox⟩ :=
    exists_dense_proper_coordinate_restriction J₀ hJ₀ R η (reduce base).1 x hx hspace
  refine ⟨J₀, hJ₀H, hJ₀, hsize, r, R, Φ, hrank, hvolume, J, hJJ₀,
    hJ, hretain, base + Φ t, hproper, ?_⟩
  intro h hh
  let h₀ : {h // h ∈ J₀} := ⟨h, hJJ₀ hh⟩
  refine ⟨x h₀ - t, hsmallBox ⟨h, hh⟩, ?_⟩
  rw [hgraph h₀, map_sub]
  abel

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open scoped BigOperators Pointwise
open CyclicCrootSisask

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem proper_affine_graph_recovery {I : Type*} [Fintype I] (hP : 0 ≤ P)
    (a : ZMod N → I → ℝ) (c : I → ℝ) (l : I → ℕ) (hl : ∀ i, 0 < l i)
    (ε : I → ℝ) (hε : ∀ i, 0 < ε i) (hsmall : ∀ i, 2 * (l i : ℝ) * ε i ≤ 1)
    (hnear : ∀ t ∈ D.quadruples, ∃ q ∈ coordinateDenominatorGrid l,
      ∀ i, |c i + (a (rankQuadrupleParameters t 1) i + a (rankQuadrupleParameters t 2) i -
        a (rankQuadrupleParameters t 0) i - a (rankQuadrupleParameters t 3) i) - q i| ≤ ε i) :
    let K := Real.exp (P + 13 * Fintype.card I)
    let z := roundedModelLogBudget P (Fintype.card I)
    let δ := Real.exp (-(quarticBogolyubovProgressionConstant * (z + 1) ^ 8))
    ∃ M : I → ℕ, (∀ i, 0 < M i) ∧
      (∀ i, (M i : ℝ) * l i * ε i ≤ 1) ∧
      (∀ i, 1 / ((M i : ℝ) * l i) ≤ 2 * ε i) ∧
      ∃ J₀ ⊆ H, J₀.Nonempty ∧
        δ * ((2 ^ 4 : ℝ)⁻¹ * K⁻¹ * H.card) ≤ 16 ^ (Fintype.card I + 2) * (J₀.card : ℝ) ∧
        ∃ (r : ℕ) (R : Fin r → ℕ) (Φ : (Fin r → ℤ) →+ (Option I → ℤ)),
          (r : ℝ) ≤ 2 + quarticBogolyubovConstant * (z + 1) ^ 4 ∧
          ((∏ i, (2 * R i + 1) : ℕ) : ℝ) ≤
            2 * ((2 ^ 14 : ℝ) * K ^ 6 * 16 ^ (Fintype.card I + 1)) ^ 16 * H.card ∧
          (let k := (2 ^ r * ∏ i, (2 * R i + 1)) / J₀.card + 1
           let reduce := FreimanModel.variableIntegerGraphReduction N M
           let η := (AddMonoidHom.fst (ZMod N) (∀ i, ZMod (M i))).comp (reduce.comp Φ)
           ∃ J ⊆ J₀, J.Nonempty ∧ J₀.card ≤ (4 * k) ^ r * J.card ∧
             Real.exp (-properAffineRecoveryLogLoss P (Fintype.card I)) * H.card ≤ (J.card : ℝ) ∧
             (k : ℝ) ≤ Real.exp (properAffineScaleLog P (Fintype.card I)) ∧
             ∃ base : Option I → ℤ,
               Set.InjOn η (centeredIntegerBox (fun i => R i / (2 * k)) : Set _) ∧
               (let ψ := (AddMonoidHom.snd (ZMod N) (∀ i, ZMod (M i))).comp (reduce.comp Φ)
                let α := variableCoefficientLift l (reduce base).2
                let β := fun j => variableCoefficientLift l (ψ (Pi.single j 1))
                (∀ i, α i ∈ Set.Ico (0 : ℝ) (1 / l i)) ∧
                (∀ j i, β j i ∈ Set.Ico (0 : ℝ) (1 / l i)) ∧
                ∀ h ∈ J, ∃ x : Fin r → ℤ,
                  (∀ i, |x i| ≤ (R i / (2 * k) : ℕ)) ∧
                  h = (reduce base).1 + η x ∧
                  FreimanModel.variableIntegerGraphLift N M
                    (h, variableRoundedCoefficient M l (a h)) = base + Φ x ∧
                  ∃ q ∈ coordinateDenominatorGrid l, ∀ i,
                    |a h i - (α + ∑ j, (x j : ℝ) • β j) i - q i| ≤ 2 * ε i)) := by
  intro K z δ
  obtain ⟨M, hM, hMsmall, hMerror⟩ := exists_coordinate_rounding_moduli l hl ε hε hsmall
  let _ : ∀ i, NeZero (M i) := fun i => ⟨(hM i).ne'⟩
  obtain ⟨J₀, hJ₀H, hJ₀, hsize, r, R, Φ, hrank, hvolume,
      J, hJJ₀, hJ, hretain, base, hproper, hrepr⟩ :=
    D.proper_integer_graph_affine_model a c M l ε hMsmall hnear
  have hcost := properAffineSelection_bounds hP (Fintype.card I) r
    (∏ i, (2 * R i + 1)) H.card J₀.card J.card hJ₀.card_pos hrank hvolume
    (exp_neg_affineRecoveryLogLoss_card_le P (Fintype.card I) H.card J₀.card hsize) hretain
  refine ⟨M, hM, hMsmall, hMerror, J₀, hJ₀H, hJ₀, hsize, r, R, Φ, hrank, hvolume,
    J, hJJ₀, hJ, hretain, hcost.2, hcost.1, base, hproper, ?_⟩
  dsimp only
  refine ⟨variableCoefficientLift_mem_Ico l hl _, ?_, ?_⟩
  · intro j
    exact variableCoefficientLift_mem_Ico l hl _
  · intro h hh
    obtain ⟨x, hx, heq⟩ := hrepr h hh
    let reduce := FreimanModel.variableIntegerGraphReduction N M
    have hred : (h, variableRoundedCoefficient M l (a h)) =
        reduce base + reduce (Φ x) := by
      have hr := congrArg reduce heq
      simpa only [reduce, FreimanModel.variableIntegerGraphReduction_lift, map_add] using hr
    refine ⟨x, hx, congrArg Prod.fst hred, heq, ?_⟩
    obtain ⟨q, hq, herr⟩ := exists_variable_unrounded_affine l hl (reduce base).2
      ((AddMonoidHom.snd (ZMod N) (∀ i, ZMod (M i))).comp (reduce.comp Φ)) x (a h)
      (congrArg Prod.snd hred)
    exact ⟨q, hq, fun i => (herr i).trans (hMerror i)⟩

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonDependentCoveredModel
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open Module
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_controlled_dependentQuotient_model (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {b p q P Q v : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
      (D : R.CommonData P) (B : D.CoefficientBases Q) {n : ℕ}
      (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s n)
      (T : E.DegreeRankStructure r), T.filtration = D.coefficientFreeFiltration →
      0 ≤ v → T.ComplexityLE v →
      (∀ i j, rationalLogHeight (E.basis.repr (D.coefficientFreeGenerator i) j) ≤ v) →
      (∀ i, rationalLogHeight (B.freeFrequency D (E.basis i)) ≤ v) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp v →
      ∃ d : ℕ, d ≤ n ∧ ∃ G : RationalFilteredNilmanifold D.DependentQuotient s d,
        ∃ S : G.DegreeRankStructure r,
          S.filtration = D.dependentQuotientFiltration ∧ S.ComplexityLE ((v + C) ^ C) ∧
          l ∣ G.grid ∧ bchSubgroupCoordinates G.basis G.lattice = scaledIntegerGrid G.grid ∧
          (∀ i j, rationalLogHeight (G.basis.repr (D.dependentQuotientMap (E.basis j)) i) ≤
            (v + C) ^ C) ∧
          ∃ ξ : D.DependentQuotient →ₗ[ℚ] ℚ,
            (∀ x ∈ D.coefficientFreeFiltration.layer s r,
              ξ (D.dependentQuotientMap x) = B.freeFrequency D x) ∧
            (∀ i, rationalLogHeight (ξ (G.basis i)) ≤ (v + C) ^ C) ∧
            ∀ z : G.RealGroup, z ∈ G.realLattice → ∃ a : ℤ, realifyFunctional ξ z.coord = a := by
  let k := (6 * s + 4) * 424
  let a := bchIntegralDenominatorBound s + 5
  let P₀ : Polynomial ℕ := (Polynomial.X + 3) ^ k
  let R₀ := ((P₀ + 2) ^ 2 + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P₀ + R₀)
  refine ⟨C, hC, ?_⟩
  intro r N _ b p q P Q v W out H R D B n E T hT hv hcomplex hgen hfreq l hl hlv
  let H₁ := ⌈Real.exp v⌉₊
  obtain ⟨m, hm, d, hd, u, hu, G, S, hSF, hdiv, hgrid, hcoords, hproj,
      ξ, hξ, hξH, hint, hSc⟩ :=
    B.exists_dependentQuotient_integral_model D E T hT (one_le_ceil_exp v)
      (fun i j k => rationalHeightLE_ceil_exp (hcomplex.1.2.2.1 i j k))
      (fun i a j => rationalHeightLE_ceil_exp (hcomplex.1.2.2.2 i a j))
      (fun i j a k => rationalHeightLE_ceil_exp (hcomplex.2 i j a k))
      (fun i j => rationalHeightLE_ceil_exp (hgen i j))
      (fun i => rationalHeightLE_ceil_exp (hfreq i)) l hl
  let K := rankQuotientHeight n m d u (lieTreeHeight n H₁ s)
  let P₁ := (v + 3) ^ k
  let R₁ := ((P₁ + 2) ^ 2 + a) ^ a
  have hv1 : 0 ≤ v + 1 := by linarith
  have hn : (n : ℝ) ≤ v + 1 := hcomplex.1.1.trans (by linarith)
  have hm' : (m : ℝ) ≤ v + 1 := (Nat.cast_le.mpr hm).trans hn
  have hd' : (d : ℝ) ≤ v + 1 := (Nat.cast_le.mpr hd).trans hn
  have hu' : (u : ℝ) ≤ v + 1 := (Nat.cast_le.mpr hu).trans hd'
  have hK : (K : ℝ) ≤ Real.exp P₁ := by
    have h := dependentQuotientHeight_le_exp s n m d u H₁ hv1 hn hm' hd' hu'
      (ceil_exp_le_exp_add_one hv)
    simpa only [show v + 1 + 2 = v + 3 by ring] using h
  have hvP : v ≤ P₁ := by
    have h := le_power_budget hv1 (show 1 ≤ k by dsimp [k]; omega)
    exact (show v ≤ v + 1 by linarith).trans (by
      simpa only [show v + 1 + 2 = v + 3 by ring] using h)
  have hP : 0 ≤ P₁ := hv.trans hvP
  have hdP : (d : ℝ) ≤ P₁ := (Nat.cast_le.mpr hd).trans (hcomplex.1.1.trans hvP)
  have hgrid' : (G.grid : ℝ) ≤ Real.exp R₁ :=
    (Nat.cast_le.mpr hgrid).trans (integral_frequency_grid_allowance_le_exp
      (bchIntegralDenominatorBound s) d K l hP hdP hK
      (hlv.trans (Real.exp_le_exp.mpr hvP)))
  have htotal : P₁ + R₁ ≤ (v + C) ^ C := by
    simpa [P₀, R₀, P₁, R₁, Polynomial.eval₂_pow] using hbudget v hv
  have hPC : P₁ ≤ (v + C) ^ C :=
    (le_add_of_nonneg_right (by dsimp [R₁]; positivity)).trans htotal
  have hRC : R₁ ≤ (v + C) ^ C := (le_add_of_nonneg_left hP).trans htotal
  refine ⟨d, hd, G, S, hSF, hSc _ (hdP.trans hPC)
    (hgrid'.trans (Real.exp_le_exp.mpr hRC)) (hK.trans (Real.exp_le_exp.mpr hPC)),
    hdiv, hcoords, ?_, ξ, hξ, ?_, G.realLattice_functional_integral ξ hint⟩
  · intro i j
    exact (rationalLogHeight_le_of_height (hproj i j) hK).trans hPC
  · intro i
    exact (rationalLogHeight_le_of_height (hξH i) hK).trans hPC

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open scoped TensorProduct

noncomputable def restrictVertical {L I : Type*} [LieRing L] [LieAlgebra ℚ L]
    [Fintype I] [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {s d : ℕ}
    {D : RationalFilteredNilmanifold L s d} {T : Subgroup D.RealGroup} {p : ℝ}
    (V : D.UnitVerticalObservable T I p) (S : Subgroup D.RealGroup) (hS : S ≤ T) :
    D.UnitVerticalObservable S I p where
  observable := V.observable
  unit := V.unit
  norm := V.norm
  lipBound := V.lipBound
  lip_bound := V.lip_bound
  lipschitz := V.lipschitz
  frequency := V.frequency
  height := V.height
  vertical i z hz := V.vertical i z (hS hz)
  integral z hz := V.integral z (hS hz)

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

namespace Erdos3.NativeRankRelation.CommonData

open Module
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_dependentQuotient_unit_model (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {b p q P Q v : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
      (D : R.CommonData P) (B : D.CoefficientBases Q) {n : ℕ}
      (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s n)
      (T : E.DegreeRankStructure r), T.filtration = D.coefficientFreeFiltration →
      0 ≤ v → T.ComplexityLE v →
      (∀ i j, rationalLogHeight (E.basis.repr (D.coefficientFreeGenerator i) j) ≤ v) →
      (∀ i, rationalLogHeight (B.freeFrequency D (E.basis i)) ≤ v) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp v →
      ∃ d : ℕ, d ≤ n ∧ ∃ G : RationalFilteredNilmanifold D.DependentQuotient s d,
        ∃ S : G.DegreeRankStructure r,
          S.filtration = D.dependentQuotientFiltration ∧ S.ComplexityLE ((v + C) ^ C) ∧
          l ∣ G.grid ∧ bchSubgroupCoordinates G.basis G.lattice = scaledIntegerGrid G.grid ∧
          (∀ i j, rationalLogHeight (G.basis.repr (D.dependentQuotientMap (E.basis j)) i) ≤
            (v + C) ^ C) ∧
          ∃ ξ : D.DependentQuotient →ₗ[ℚ] ℚ,
            (∀ x ∈ D.coefficientFreeFiltration.layer s r,
              ξ (D.dependentQuotientMap x) = B.freeFrequency D x) ∧
            (∀ i, rationalLogHeight (ξ (G.basis i)) ≤ (v + C) ^ C) ∧
            (∀ z : G.RealGroup, z ∈ G.realLattice → ∃ a : ℤ, realifyFunctional ξ z.coord = a) ∧
            (letI := moduleTopology ℝ (ℝ ⊗[ℚ] D.DependentQuotient)
             letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.DependentQuotient) :=
               IsModuleTopology.isTopologicalAddGroup ℝ _
             letI := realification_moduleTopology_t2 G.basis
             ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ Real.exp ((v + C) ^ C) ∧
               ∃ U : G.UnitVerticalObservable (S.realSubgroup s r) (Fin k) ((v + C) ^ C),
                 U.frequency = ξ) := by
  obtain ⟨a, _, hmodel⟩ := exists_controlled_dependentQuotient_model s
  obtain ⟨c, _, hunit⟩ := RationalFilteredNilmanifold.exists_native_prescribed_unit s
  let A₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (A₀ + (A₀ + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro r N _ b p q P Q v W out H R D B n E T hT hv hcomplex hgen hfreq l hl hlv
  obtain ⟨d, hd, G, S, hSF, hSc, hdiv, hcoords, hproj, ξ, hξ, hξH, hint⟩ :=
    hmodel D B E T hT hv hcomplex hgen hfreq l hl hlv
  let A := (v + a) ^ a
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have htotal : A + (A + c) ^ c ≤ (v + C) ^ C := by
    simpa [A₀, A, Polynomial.eval₂_pow] using hbudget v hv
  have hAC : A ≤ (v + C) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (A + c) ^ c)).trans htotal
  have hUC : (A + c) ^ c ≤ (v + C) ^ C := (le_add_of_nonneg_left hA).trans htotal
  refine ⟨d, hd, G, S, hSF, hSc.mono S hAC, hdiv, hcoords,
    (fun i j => (hproj i j).trans hAC), ξ, hξ, (fun i => (hξH i).trans hAC), hint, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] D.DependentQuotient)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.DependentQuotient) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 G.basis
  obtain ⟨k, hk, hkbound, U, hU⟩ := hunit G hA hSc.1 ξ hξH hint
  refine ⟨k, hk, hkbound.trans (Real.exp_le_exp.mpr hUC),
    (U.restrictVertical (S.realSubgroup s r) (S.realSubgroup_le_degree s r)).mono hUC, ?_⟩
  exact hU

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module NilpotentLieBCHGroup RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

def HasCoveredDependentComparison {s r N : ℕ} [NeZero N] {b p q P v : ℝ}
    {W : NativeDegreeRankFamily s (r + 1) (ZMod N) b} {out : Fin W.outputDim}
    {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
    (D : R.CommonData P) {n : ℕ}
    (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s n)
    (T : E.DegreeRankStructure (r + 1)) {I : Type} [Fintype I]
    [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    (V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) I v) (l : ℕ) (Q : ℝ) : Prop :=
  ∃ d : ℕ, d ≤ n ∧ ∃ G : RationalFilteredNilmanifold D.DependentQuotient s d,
    ∃ S : G.DegreeRankStructure (r + 1),
      S.filtration = D.dependentQuotientFiltration ∧ S.ComplexityLE Q ∧
      l ∣ G.grid ∧ bchSubgroupCoordinates G.basis G.lattice = scaledIntegerGrid G.grid ∧
      (∀ i j, rationalLogHeight (G.basis.repr (D.dependentQuotientMap (E.basis j)) i) ≤ Q) ∧
      ∃ Λ : Subgroup E.filtration.Group, Λ ≤ E.lattice ∧
        (Λ.subgroupOf E.lattice).Characteristic ∧ (Λ.subgroupOf E.lattice).Normal ∧
        (Λ.subgroupOf E.lattice).FiniteIndex ∧ (Λ.relIndex E.lattice : ℝ) ≤ Real.exp Q ∧
        ∃ (m : ℕ) (hm : 0 < m)
          (hin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates E.basis Λ)
          (hout : bchSubgroupCoordinates E.basis Λ ⊆ denominatorGrid m),
          (T.withLattice Λ m hm hin hout).ComplexityLE Q ∧
          ∃ hmap : Λ ≤ G.lattice.comap (mapOfSteps
              (hL := E.filtration.lowerCentralSeries_eq_bot)
              (hM := G.filtration.lowerCentralSeries_eq_bot) D.dependentQuotientMap),
            ∃ V₀ : (E.withLattice Λ m hm hin hout).UnitVerticalObservable
                ((T.withLattice Λ m hm hin hout).realSubgroup s (r + 1)) I Q,
              V₀.frequency = V.frequency ∧ V₀.lipBound = V.lipBound ∧
              (∀ i x, V₀.observable i (QuotientGroup.mk x) = V.observable i (QuotientGroup.mk x)) ∧
              (letI := moduleTopology ℝ (ℝ ⊗[ℚ] D.DependentQuotient)
               letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.DependentQuotient) :=
                 IsModuleTopology.isTopologicalAddGroup ℝ _
               letI := realification_moduleTopology_t2 G.basis
               ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ Real.exp Q ∧
                 ∃ U : G.UnitVerticalObservable (S.realSubgroup s (r + 1)) (Fin k) Q,
                   (∀ x ∈ D.coefficientFreeFiltration.layer s (r + 1),
                     U.frequency (D.dependentQuotientMap x) = V.frequency x) ∧
                   (∀ z : G.RealGroup, z ∈ G.realLattice →
                     ∃ a : ℤ, realifyFunctional U.frequency z.coord = a) ∧
                   ∀ (σ : Type) (w : σ → ℕ),
                     (E.withLattice Λ m hm hin hout).HasUniformLowerRankUnitFamily
                       (T.withLattice Λ m hm hin hout)
                       (mapDifferenceObservable V₀ U D.dependentQuotientMap hmap) w Q)

theorem exists_covered_dependentQuotient_comparison (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {b p q P Q v : ℝ}
      {W : NativeDegreeRankFamily s (r + 1) (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
      (D : R.CommonData P) (J : D.CoefficientBases Q) {n : ℕ}
      (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s n)
      (T : E.DegreeRankStructure (r + 1)) {I : Type} [Fintype I]
      [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
      [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
      (V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) I v),
      T.filtration = D.coefficientFreeFiltration → 0 ≤ v → T.ComplexityLE v →
      (∀ i j, rationalLogHeight (E.basis.repr (D.coefficientFreeGenerator i) j) ≤ v) →
      V.frequency = J.freeFrequency D →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp v →
        D.HasCoveredDependentComparison E T V l ((v + C) ^ C) := by
  obtain ⟨a, ha, hmodel⟩ := exists_native_dependentQuotient_unit_model s
  obtain ⟨c, hc, hcover⟩ := exists_native_source_unit_cover
  obtain ⟨b, _, hcomparison⟩ := exists_uniform_dependentQuotient_comparison s
  let A₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let K₀ := (A₀ + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (K₀ + (K₀ + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro r N _ b₀ p q P Q v W out H R D J n E T I _ _ _ _ _ V hT hv hTc hgen hV l hl hlv
  have hshift (x : ℝ) (hx : 0 ≤ x) (a : ℕ) (ha : 2 ≤ a) : x ≤ (x + a) ^ a := by
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    calc
      x ≤ x + a := le_add_of_nonneg_right (Nat.cast_nonneg _)
      _ = (x + a) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ a)
  let A := (v + a) ^ a
  let K := (A + c) ^ c
  have hvA : v ≤ A := hshift v hv a ha
  have hA : 0 ≤ A := hv.trans hvA
  have hAK : A ≤ K := hshift A hA c hc
  have hK : 0 ≤ K := hA.trans hAK
  have htotal : K + (K + b) ^ b ≤ (v + C) ^ C := by
    simpa [A₀, K₀, A, K, Polynomial.eval₂_pow] using hbudget v hv
  have hKC : K ≤ (v + C) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (K + b) ^ b)).trans htotal
  have hAC : A ≤ (v + C) ^ C := hAK.trans hKC
  have hcomparisonC : (K + b) ^ b ≤ (v + C) ^ C := (le_add_of_nonneg_left hK).trans htotal
  obtain ⟨d, hd, G, S, hSF, hSc, hdiv, hcoords, hproj, ξ, hξ, _, hint, hunit⟩ :=
    hmodel D J E T hT hv hTc hgen (fun i => by rw [← hV]; exact V.height i) l hl hlv
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, m, hm, hin, hout, hcoverT, hmap, hpreserve⟩ :=
    hcover (I := I) E T G D.dependentQuotientMap hA (hTc.mono T hvA) hSc.1 hproj
  obtain ⟨V₀, hV₀, hVlip, hVobs⟩ := hpreserve (V.mono hvA)
  refine ⟨d, hd, G, S, hSF, hSc.mono S hAC, hdiv, hcoords,
    (fun i j => (hproj i j).trans hAC), Λ, hΛ, hchar, hnormal, hfinite,
    hindex.trans (Real.exp_le_exp.mpr hKC), m, hm, hin, hout,
    hcoverT.mono _ hKC, hmap, V₀.mono hKC, hV₀, hVlip, hVobs, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] D.DependentQuotient)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.DependentQuotient) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 G.basis
  obtain ⟨k, hk, hkbound, U, hU⟩ := hunit
  refine ⟨k, hk, hkbound.trans (Real.exp_le_exp.mpr hAC), U.mono hAC, ?_, ?_, ?_⟩
  · intro x hx
    change U.frequency (D.dependentQuotientMap x) = V.frequency x
    rw [hU, hV]
    exact hξ x hx
  · intro z hz
    change ∃ a : ℤ, realifyFunctional U.frequency z.coord = a
    rw [hU]
    exact hint z hz
  · intro σ w
    have hfreq₀ : V₀.frequency = J.freeFrequency D := hV₀.trans hV
    have hfreqU : ∀ x ∈ D.coefficientFreeFiltration.layer s (r + 1),
        (U.mono hAK).frequency (D.dependentQuotientMap x) = J.freeFrequency D x := by
      intro x hx
      change U.frequency (D.dependentQuotientMap x) = _
      rw [hU]
      exact hξ x hx
    have h := hcomparison D J (E.withLattice Λ m hm hin hout) G
      (T.withLattice Λ m hm hin hout) S I (Fin k) σ V₀ (U.mono hAK) hmap
      hT hSF hK hcoverT (hSc.mono S hAK) (fun i j => (hproj i j).trans hAK)
      hfreq₀ hfreqU w
    exact h.mono hcomparisonC

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.InducedMarkedBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

def inducedMarkedLogBudget (C A B : ℕ) (p : ℝ) : ℝ :=
  let q := 6 * p + (p + C) ^ C + 2
  let a := (q + A) ^ A
  let t := a + q + 8 * p + 3
  let b := (t + B) ^ B
  2 * (b + 2 * a + 8 * p + (p + 3) ^ 2 + q + 10) + 132

theorem exists_inducedMarkedLogBudget_bound (C A B : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ p : ℝ, 0 ≤ p → inducedMarkedLogBudget C A B p ≤ (p + N) ^ N := by
  let q : Polynomial ℕ := 6 * Polynomial.X + (Polynomial.X + Polynomial.C C) ^ C + 2
  let a := (q + Polynomial.C A) ^ A
  let t := a + q + 8 * Polynomial.X + 3
  let b := (t + Polynomial.C B) ^ B
  let P : Polynomial ℕ := 2 * (b + 2 * a + 8 * Polynomial.X + (Polynomial.X + 3) ^ 2 + q + 10) + 132
  obtain ⟨N, hN, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨N, hN, ?_⟩
  intro p hp
  have heq : P.eval₂ (Nat.castRingHom ℝ) p = inducedMarkedLogBudget C A B p := by
    simp [P, q, a, t, b, inducedMarkedLogBudget, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow]
  rw [← heq]
  exact hbound p hp

theorem exists_inducedMarkedLipschitzBound_exp_bound (s u C : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (d e : ℕ) (p : ℝ) (R : ℝ≥0),
      0 ≤ p → (d : ℝ) ≤ p → (e : ℝ) ≤ p → (R : ℝ) ≤ Real.exp ((p + C) ^ C) →
      (inducedMarkedLipschitzBound s d u e p R : ℝ) ≤ Real.exp ((p + N) ^ N) := by
  obtain ⟨A, _, hsource⟩ := exists_bchBoxMetricConstant_exp_bound (s + 1) 1
  obtain ⟨B, _, htarget⟩ := exists_bchBoxMetricConstant_exp_bound u 1
  obtain ⟨N, hN, hbudget⟩ := exists_inducedMarkedLogBudget_bound C A B
  refine ⟨N, hN, ?_⟩
  intro d e p R hp hd he hR
  apply le_trans ?_ (Real.exp_le_exp.mpr (hbudget p hp))
  let r := (p + C) ^ C
  let q := 6 * p + r + 2
  let a := (q + A) ^ A
  let t := a + q + 8 * p + 3
  let b := (t + B) ^ B
  let W := b + 2 * a + 8 * p + (p + 3) ^ 2 + q + 10
  let H := ⌈Real.exp p⌉₊
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hpq : p + 1 ≤ q := by dsimp [q]; linarith
  have hqt : q ≤ t := by dsimp [t]; linarith
  have hH : (H : ℝ) ≤ Real.exp q :=
    (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr hpq)
  have hplus (x : ℝ) (hx : 0 ≤ x) : Real.exp x + 1 ≤ Real.exp (x + 1) := by
    calc
      _ ≤ Real.exp x * 2 := by linarith [Real.one_le_exp hx]
      _ ≤ Real.exp x * Real.exp 1 := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  have hRplus : ((R + 1 : ℝ≥0) : ℝ) ≤ Real.exp (r + 1) := by
    change (R : ℝ) + 1 ≤ Real.exp (r + 1)
    exact (add_le_add hR (le_refl (1 : ℝ))).trans (hplus r hr)
  have hRq : (R : ℝ) ≤ Real.exp q := hR.trans (Real.exp_le_exp.mpr (by dsimp [q]; linarith))
  have hbox (D : ℝ≥0) (hD : (D : ℝ) ≤ Real.exp q) :
      bchBoxCoordinateBound (s + 1) d H D ≤ Real.exp a := by
    apply (bchBoxCoordinateBound_le_bchBoxMetricConstant (s + 1) d H D).trans
    apply hsource d H D q hq (hd.trans (by linarith)) hH
    simpa only [pow_one] using hD.trans (Real.exp_le_exp.mpr (by linarith : q ≤ q + 2))
  have hlog (D : ℝ≥0) (hD : (D : ℝ) ≤ Real.exp q) :
      (bchLogMetricConstant (s + 1) d H D : ℝ) ≤ Real.exp (a + 1) := by
    change bchBoxCoordinateBound (s + 1) d H D + 1 ≤ _
    exact (add_le_add (hbox D hD) (le_refl (1 : ℝ))).trans (hplus a ha)
  have hC0 : (bchLogMetricConstant (s + 1) d H 1 : ℝ) ≤ Real.exp (a + 1) :=
    hlog 1 (Real.one_le_exp hq)
  have hcoord : (phaseBandCoordinateConstant (s + 1) d H R : ℝ) ≤ Real.exp (2 * (a + 1)) := by
    change (bchLogMetricConstant (s + 1) d H R : ℝ) * (bchLogMetricConstant (s + 1) d H 1 : ℝ) ≤ _
    calc
      _ ≤ Real.exp (a + 1) * Real.exp (a + 1) :=
        mul_le_mul (hlog R hRq) hC0 (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hinput : Real.exp (5 * p) * ((R + 1 : ℝ≥0) : ℝ) ≤ Real.exp q := by
    calc
      _ ≤ Real.exp (5 * p) * Real.exp (r + 1) := mul_le_mul_of_nonneg_left hRplus (Real.exp_nonneg _)
      _ = Real.exp (5 * p + (r + 1)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [q]; linarith)
  have hret : (markedRetractionBoxConstant s d H p (R + 1) : ℝ) ≤ Real.exp (a + 5 * p) := by
    change bchBoxCoordinateBound (s + 1) d H (Real.exp (5 * p) * ((R + 1 : ℝ≥0) : ℝ)) * Real.exp (5 * p) ≤ _
    calc
      _ ≤ Real.exp a * Real.exp (5 * p) := mul_le_mul_of_nonneg_right
        (hbox ⟨Real.exp (5 * p) * ((R + 1 : ℝ≥0) : ℝ),
          mul_nonneg (Real.exp_nonneg _) (R + 1).coe_nonneg⟩ hinput) (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  have hT : (markedEvaluationBoxRadius s d H p (R + 1) : ℝ) ≤ Real.exp t := by
    change Real.exp (2 * p) * (markedRetractionBoxConstant s d H p (R + 1) : ℝ) *
      ((R + 1 : ℝ≥0) : ℝ) + 1 ≤ _
    calc
      _ ≤ Real.exp (2 * p) * Real.exp (a + 5 * p) * Real.exp (r + 1) + 1 := by gcongr
      _ = Real.exp (a + 7 * p + r + 1) + 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (a + 7 * p + r + 1 + 1) := hplus _ (by positivity)
      _ ≤ Real.exp t := Real.exp_le_exp.mpr (by dsimp [t, q]; linarith)
  have htargetMetric : (bchBoxMetricConstant u e H (markedEvaluationBoxRadius s d H p (R + 1)) : ℝ) ≤
      Real.exp b := by
    apply htarget e H _ t ht (he.trans (by linarith)) (hH.trans (Real.exp_le_exp.mpr hqt))
    simpa only [pow_one] using hT.trans (Real.exp_le_exp.mpr (by linarith : t ≤ t + 2))
  have hlocal : (markedLocalBoxConstant s d H u e H p (R + 1) ⟨Real.exp p, Real.exp_nonneg _⟩ : ℝ) ≤
      Real.exp (b + a + 8 * p) := by
    change Real.exp p * (bchBoxMetricConstant u e H (markedEvaluationBoxRadius s d H p (R + 1)) : ℝ) *
      Real.exp (2 * p) * (markedRetractionBoxConstant s d H p (R + 1) : ℝ) ≤ _
    calc
      _ ≤ Real.exp p * Real.exp b * Real.exp (2 * p) * Real.exp (a + 5 * p) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hcoordW := hcoord.trans (Real.exp_le_exp.mpr (show 2 * (a + 1) ≤ W by dsimp [W]; nlinarith [sq_nonneg (p + 3)]))
  have hlocalW := hlocal.trans (Real.exp_le_exp.mpr (show b + a + 8 * p ≤ W by dsimp [W]; nlinarith [sq_nonneg (p + 3)]))
  have hC0W := hC0.trans (Real.exp_le_exp.mpr (show a + 1 ≤ W by dsimp [W]; nlinarith [sq_nonneg (p + 3)]))
  have hphaseW : Real.exp ((p + 3) ^ 2) ≤ Real.exp W := Real.exp_le_exp.mpr (by dsimp [W]; linarith)
  have honeW : 1 ≤ Real.exp W := Real.one_le_exp hW
  change 2 * (2 * (phaseBandCoordinateConstant (s + 1) d H R : ℝ) *
      (markedLocalBoxConstant s d H u e H p (R + 1) ⟨Real.exp p, Real.exp_nonneg _⟩ : ℝ) +
      16 * (Real.exp ((p + 3) ^ 2) + (bchLogMetricConstant (s + 1) d H 1 : ℝ) +
        (phaseBandCoordinateConstant (s + 1) d H R : ℝ) + 1)) ≤ Real.exp (2 * W + 132)
  calc
    _ ≤ 2 * (2 * Real.exp W * Real.exp W +
        16 * (Real.exp W + Real.exp W + Real.exp W + Real.exp W)) := by gcongr
    _ = 4 * Real.exp (2 * W) + 128 * Real.exp W := by
      rw [show 2 * W = W + W by ring, Real.exp_add W W]
      ring
    _ ≤ 132 * Real.exp (2 * W) := by
      have hexp : Real.exp W ≤ Real.exp (2 * W) := Real.exp_le_exp.mpr (by linarith)
      linarith
    _ ≤ Real.exp 132 * Real.exp (2 * W) := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (132 : ℝ)]) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SmallDifferenceGraphCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Pointwise BigOperators
open CyclicCrootSisask

theorem exists_small_difference_graph_coordinates {I : Type*} [Fintype I]
    (N : ℕ) (M : I → ℕ) [NeZero N] [∀ i, NeZero (M i)]
    (H : Finset (ZMod N)) (hH : H.Nonempty) (b : ZMod N → ∀ i, ZMod (M i))
    {p : ℝ} (hp : 0 ≤ p)
    (hsmall : ((additiveGraph H b - additiveGraph H b).card : ℝ) ≤ Real.exp p * H.card) :
    let K := (2 ^ 14 : ℝ) * (Real.exp (p + 13 * Fintype.card I)) ^ 6
    let z := roundedModelLogBudget p (Fintype.card I)
    let δ := Real.exp (-(quarticBogolyubovProgressionConstant * (z + 1) ^ 8))
    ∃ J ⊆ H, J.Nonempty ∧ δ * H.card ≤ 16 ^ (Fintype.card I + 2) * (J.card : ℝ) ∧
      ∃ (r : ℕ) (R : Fin r → ℕ) (Φ : (Fin r → ℤ) →+ (Option I → ℤ))
        (base : Option I → ℤ),
        (r : ℝ) ≤ 2 + quarticBogolyubovConstant * (z + 1) ^ 4 ∧
        ((∏ i, (2 * R i + 1) : ℕ) : ℝ) ≤
          2 * (K * 16 ^ (Fintype.card I + 1)) ^ 16 * H.card ∧
        Set.InjOn Φ {x | ∀ i, |x i| ≤ (R i : ℤ)} ∧
        ∀ h ∈ J, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧
          FreimanModel.variableIntegerGraphLift N M (h, b h) = base + Φ x := by
  intro K z δ
  classical
  let A := additiveGraph H b
  have hK : Real.exp p ≤ K := by
    calc
      _ ≤ Real.exp (6 * (p + 13 * Fintype.card I)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
      _ = Real.exp (p + 13 * Fintype.card I) ^ 6 := by
        rw [← Real.exp_nat_mul]
        norm_num
      _ ≤ K := le_mul_of_one_le_left (by positivity) (by norm_num)
  have hAsmall : ((A - A).card : ℝ) ≤ K * A.card := by
    rw [show A.card = H.card from additiveGraph_card H b]
    exact hsmall.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))
  obtain ⟨Q, S, B, f, hQ, hS, hSA, hASsize, hB, _, _, hf, hQsize, hdensity⟩ :=
    FreimanModel.exists_variableIntegerGraph_cyclic_model N M A (hH.image _) (by positivity) hAsmall
  let _ : NeZero Q := ⟨hQ.ne'⟩
  have hdensity' : Real.exp (-z) * Q ≤ (B.card : ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hQ : (0 : ℝ) < Q)).mp
    exact (exp_neg_roundedModelLogBudget_le_density p (Fintype.card I)).trans hdensity
  obtain ⟨F, hFS, hF, hFsize, r, R, Φ, base, hrank, hbox, hinj, hrepr⟩ :=
    FreimanModel.exists_bounded_affine_box_of_cyclic_model S hS B hB f hf
      (roundedModelLogBudget_nonneg p (Fintype.card I)) hdensity'
  have hboxSize : ((∏ i, (2 * R i + 1) : ℕ) : ℝ) ≤
      2 * (K * 16 ^ (Fintype.card I + 1)) ^ 16 * H.card := by
    have hcast : ((∏ i, (2 * R i + 1) : ℕ) : ℝ) ≤ Q := by exact_mod_cast hbox
    exact hcast.trans (by simpa only [A, additiveGraph_card] using hQsize)
  have hFA : F ⊆ A.image (FreimanModel.variableIntegerGraphLift N M) := hFS.trans hSA
  let π : (Option I → ℤ) → ZMod N := fun v => (v none : ZMod N)
  have hback (v : Option I → ℤ) (hv : v ∈ F) :
      π v ∈ H ∧ FreimanModel.variableIntegerGraphLift N M (π v, b (π v)) = v := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hFA hv)
    obtain ⟨hyH, hyb⟩ := (mem_additiveGraph_iff H b y).mp hy
    have hπ : π (FreimanModel.variableIntegerGraphLift N M y) = y.1 := by simp [π]
    rw [hπ]
    exact ⟨hyH, congrArg (FreimanModel.variableIntegerGraphLift N M) (Prod.ext rfl hyb.symm)⟩
  let J := F.image π
  have hπinj : Set.InjOn π (F : Set _) := by
    intro x hx y hy hxy
    calc
      x = FreimanModel.variableIntegerGraphLift N M (π x, b (π x)) := (hback x hx).2.symm
      _ = FreimanModel.variableIntegerGraphLift N M (π y, b (π y)) := by rw [hxy]
      _ = y := (hback y hy).2
  have hFcard : F.card = J.card := (Finset.card_image_of_injOn hπinj).symm
  have hJ : J ⊆ H := by
    intro h hh
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hh
    exact (hback v hv).1
  have hHS : (H.card : ℝ) ≤ 16 ^ (Fintype.card I + 2) * (S.card : ℝ) := by
    exact_mod_cast (show H.card ≤ 16 ^ (Fintype.card I + 2) * S.card by
      simpa only [A, additiveGraph_card] using hASsize)
  have hretain : δ * (S.card : ℝ) ≤ (J.card : ℝ) := by
    simpa only [hFcard] using hFsize
  refine ⟨J, hJ, hF.image _, ?_, r, R, Φ, base, hrank, hboxSize, hinj, ?_⟩
  · calc
      δ * (H.card : ℝ) ≤ δ * (16 ^ (Fintype.card I + 2) * (S.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hHS (Real.exp_nonneg _)
      _ = 16 ^ (Fintype.card I + 2) * (δ * S.card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hretain (by positivity)
  · intro h hh
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hh
    rw [(hback v hv).2]
    exact hrepr v hv

theorem exists_small_difference_graph_proper_coordinates {I : Type*} [Fintype I]
    (N : ℕ) (M : I → ℕ) [NeZero N] [∀ i, NeZero (M i)]
    (H : Finset (ZMod N)) (hH : H.Nonempty) (b : ZMod N → ∀ i, ZMod (M i))
    {p : ℝ} (hp : 0 ≤ p)
    (hsmall : ((additiveGraph H b - additiveGraph H b).card : ℝ) ≤ Real.exp p * H.card) :
    let K := (2 ^ 14 : ℝ) * (Real.exp (p + 13 * Fintype.card I)) ^ 6
    let z := roundedModelLogBudget p (Fintype.card I)
    let δ := Real.exp (-(quarticBogolyubovProgressionConstant * (z + 1) ^ 8))
    ∃ J₀ ⊆ H, J₀.Nonempty ∧ δ * H.card ≤ 16 ^ (Fintype.card I + 2) * (J₀.card : ℝ) ∧
      ∃ (r : ℕ) (R : Fin r → ℕ) (Φ : (Fin r → ℤ) →+ (Option I → ℤ)),
        (r : ℝ) ≤ 2 + quarticBogolyubovConstant * (z + 1) ^ 4 ∧
        ((∏ i, (2 * R i + 1) : ℕ) : ℝ) ≤
          2 * (K * 16 ^ (Fintype.card I + 1)) ^ 16 * H.card ∧
        (let k := (2 ^ r * ∏ i, (2 * R i + 1)) / J₀.card + 1
         let reduce := FreimanModel.variableIntegerGraphReduction N M
         let η := (AddMonoidHom.fst (ZMod N) (∀ i, ZMod (M i))).comp (reduce.comp Φ)
         ∃ J ⊆ J₀, J.Nonempty ∧ J₀.card ≤ (4 * k) ^ r * J.card ∧
           ∃ base : Option I → ℤ,
             Set.InjOn η (centeredIntegerBox (fun i => R i / (2 * k)) : Set _) ∧
             ∀ h ∈ J, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i / (2 * k) : ℕ)) ∧
               FreimanModel.variableIntegerGraphLift N M (h, b h) = base + Φ x) := by
  intro K z δ
  classical
  obtain ⟨J₀, hJ₀H, hJ₀, hsize, r, R, Φ, base, hrank, hvolume, _, hrepr⟩ :=
    exists_small_difference_graph_coordinates N M H hH b hp hsmall
  let reduce := FreimanModel.variableIntegerGraphReduction N M
  let η := (AddMonoidHom.fst (ZMod N) (∀ i, ZMod (M i))).comp (reduce.comp Φ)
  have hall (h : {h // h ∈ J₀}) : ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧
      FreimanModel.variableIntegerGraphLift N M (h.val, b h.val) = base + Φ x :=
    hrepr h.val h.property
  choose x hx hgraph using hall
  have hspace (h : {h // h ∈ J₀}) : h.val = (reduce base).1 + η (x h) := by
    change h.val = (reduce base).1 + (reduce (Φ (x h))).1
    have hh := congrArg (fun v => (reduce v).1) (hgraph h)
    simpa only [reduce, FreimanModel.variableIntegerGraphReduction_lift, map_add,
      Prod.fst_add] using hh
  obtain ⟨J, hJJ₀, hJ, hretain, t, hproper, hsmallBox⟩ :=
    exists_dense_proper_coordinate_restriction J₀ hJ₀ R η (reduce base).1 x hx hspace
  refine ⟨J₀, hJ₀H, hJ₀, hsize, r, R, Φ, hrank, hvolume, J, hJJ₀,
    hJ, hretain, base + Φ t, hproper, ?_⟩
  intro h hh
  let h₀ : {h // h ∈ J₀} := ⟨h, hJJ₀ hh⟩
  refine ⟨x h₀ - t, hsmallBox ⟨h, hh⟩, ?_⟩
  rw [hgraph h₀, map_sub]
  abel

theorem exists_small_difference_graph_affine_coordinates {I : Type*} [Fintype I]
    (N : ℕ) (M : I → ℕ) [NeZero N] [∀ i, NeZero (M i)]
    (H : Finset (ZMod N)) (hH : H.Nonempty) (b : ZMod N → ∀ i, ZMod (M i))
    {p : ℝ} (hp : 0 ≤ p)
    (hsmall : ((additiveGraph H b - additiveGraph H b).card : ℝ) ≤ Real.exp p * H.card) :
    ∃ J ⊆ H, J.Nonempty ∧
      Real.exp (-properAffineRecoveryLogLoss p (Fintype.card I)) * H.card ≤ (J.card : ℝ) ∧
      ∃ (r : ℕ) (R : Fin r → ℕ) (Φ : (Fin r → ℤ) →+ (Option I → ℤ))
        (base : Option I → ℤ),
        (r : ℝ) ≤ properAffineRankBound p (Fintype.card I) ∧
        (let reduce := FreimanModel.variableIntegerGraphReduction N M
         let η := (AddMonoidHom.fst (ZMod N) (∀ i, ZMod (M i))).comp (reduce.comp Φ)
         Set.InjOn η (centeredIntegerBox R : Set _)) ∧
        ∀ h ∈ J, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧
          FreimanModel.variableIntegerGraphLift N M (h, b h) = base + Φ x := by
  classical
  obtain ⟨J₀, hJ₀H, hJ₀, hsize, r, R, Φ, hrank, hvolume,
      J, hJJ₀, hJ, hretain, base, hproper, hrepr⟩ :=
    exists_small_difference_graph_proper_coordinates N M H hH b hp hsmall
  have hfactor : ((2 : ℝ) ^ 4)⁻¹ * (Real.exp (p + 13 * Fintype.card I))⁻¹ ≤ 1 := by
    calc
      _ ≤ (Real.exp (p + 13 * Fintype.card I))⁻¹ :=
        mul_le_of_le_one_left (by positivity) (by norm_num)
      _ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp_iff.mpr (by positivity))
  have hweaker : Real.exp (-(quarticBogolyubovProgressionConstant *
      (roundedModelLogBudget p (Fintype.card I) + 1) ^ 8)) *
      ((2 ^ 4 : ℝ)⁻¹ * (Real.exp (p + 13 * Fintype.card I))⁻¹ * H.card) ≤
      16 ^ (Fintype.card I + 2) * (J₀.card : ℝ) := by
    apply le_trans _ hsize
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hfactor
  have hdense₀ := exp_neg_affineRecoveryLogLoss_card_le p (Fintype.card I) H.card J₀.card hweaker
  have hcost := properAffineSelection_bounds hp (Fintype.card I) r
    (∏ i, (2 * R i + 1)) H.card J₀.card J.card hJ₀.card_pos hrank hvolume hdense₀ hretain
  exact ⟨J, hJJ₀.trans hJ₀H, hJ, hcost.2, r,
    (fun i => R i / (2 * ((2 ^ r * ∏ j, (2 * R j + 1)) / J₀.card + 1))),
    Φ, base, hrank, hproper, hrepr⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoveredInducedCorrelationFamily
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {I ι ν L : Type*} [Fintype I] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (hω : ∀ i, ω i ≤ s) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
  {H : ℕ} (hH : 1 ≤ H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
  (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)

include hF hω hH hc hgen in
theorem exists_markedShift_evaluation_model_with_budget (t : ℕ)
    (J : LieIdeal ℚ L) (hJ : markedLieSpan v w marked 0 2 0 ≤ J.toSubmodule)
    (c : Basis ν ℚ (L ⧸ J)) {K : ℕ}
    (hcoef : ∀ i j, RationalHeightLE (c.repr (lieQuotientMap J (b j)) i) K)
    (l : ℕ) (hl : 0 < l) {p : ℝ} (hp : 0 ≤ p)
    (hn : (Fintype.card ι : ℝ) ≤ p) (ht : (t : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hKp : (K : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ q : ℕ, q ≤ Fintype.card ι * (s + 1) * (t + 1) ^ s + t ∧
      ∃ D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) q,
        ∃ M : D.MultidegreeStructure (mixedCorrelationDegree s),
          M.filtration = markedShiftMultidegree F v w marked hw hv t ∧
          M.ComplexityLE (markedShiftModelBudget s p) ∧ l ∣ D.grid ∧
          bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid D.grid ∧
          (∀ i j, rationalLogHeight
            (D.basis.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) ≤
              markedShiftModelBudget s p) ∧
          (∀ i j, rationalLogHeight (markedQuotientPhase F v w marked t (D.basis j) i) ≤
            markedShiftModelBudget s p) ∧
          ∀ i j, rationalLogHeight (c.repr (markedBaseEvaluation F v w marked t J hJ 0 (D.basis j)) i) ≤
            markedShiftModelBudget s p := by
  classical
  let _ := F.associatedDegree.polynomialShift_finiteDimensional b ω hF hω t
  let _ : FiniteDimensional ℚ (markedShiftSubalgebra F v w marked t) :=
    inferInstanceAs (FiniteDimensional ℚ (markedShiftSubalgebra F v w marked t).toSubmodule)
  let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
  let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
  have ha : a ≤ Fintype.card ι * (s + 1) * (t + 1) ^ s + t :=
    F.associatedDegree.polynomialShift_finrank_le b ω hF hω t
  have hd : d ≤ a := (markedShiftSubalgebra F v w marked t).toSubmodule.finrank_le
  have hi : finrank ℚ (markedShiftSecondIdeal F v w marked t).toSubmodule ≤ d :=
    (markedShiftSecondIdeal F v w marked t).toSubmodule.finrank_le
  let R := markedShiftInputBudget s p
  let Q := markedShiftHeightBudget s p
  have hpR : p ≤ R := le_markedShiftInputBudget s hp
  have hR : 0 ≤ R := markedShiftInputBudget_nonneg s hp
  have hRQ : R ≤ Q := markedShiftInputBudget_le_height s hp
  have hQS : Q ≤ markedShiftModelBudget s p := markedShiftHeightBudget_le_model s hp
  have haR : (a : ℝ) ≤ R := (Nat.cast_le.mpr ha).trans
    (markedShift_dimension_budget s (Fintype.card ι) t hp hn ht)
  have hdR : (d : ℝ) ≤ R := (Nat.cast_le.mpr hd).trans haR
  obtain ⟨m, hm, q, hq, f, hstructure, hlayers, hdirection, hphase, heval⟩ :=
    exists_markedShiftQuotient_bounded_evaluation_data F b ω hF hω v w marked hw hv hH hc hgen
      t J hJ c hcoef
  choose c' hc' using hlayers
  let M₀ := markedShiftMultidegree F v w marked hw hv t
  obtain ⟨B, hB, hdiv, hbound, D, M, hMF, hDf, hgrid, hcoords, hcomplex⟩ :=
    M₀.exists_bounded_integral_model f c' hc' hstructure l hl
  have hmR : (m : ℝ) ≤ R := (Nat.cast_le.mpr (hm.trans hi)).trans hdR
  have hqR : (q : ℝ) ≤ R := (Nat.cast_le.mpr hq).trans hdR
  have hheight : (markedEvaluationHeight s (Fintype.card ι) a d m q H K : ℝ) ≤ Real.exp Q :=
    markedEvaluationHeight_le_exp s (Fintype.card ι) a d m q H K hR
      (step_le_markedShiftInputBudget s hp) (hn.trans hpR) haR hdR hmR hqR
      (hHp.trans (Real.exp_le_exp.mpr hpR)) (hKp.trans (Real.exp_le_exp.mpr hpR))
  have hgridS : (B : ℝ) ≤ Real.exp (markedShiftModelBudget s p) := by
    have hb := integral_grid_allowance_le_exp (bchIntegralDenominatorBound (s + 1)) q
      (markedEvaluationHeight s (Fintype.card ι) a d m q H K) l
      (hR.trans hRQ) (hqR.trans hRQ) hheight
      (hlp.trans (Real.exp_le_exp.mpr (hpR.trans hRQ)))
    exact (Nat.cast_le.mpr hbound).trans (hb.trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hR.trans hRQ))))
  refine ⟨q, hq.trans (hd.trans ha), D, M, hMF,
    hcomplex _ (hqR.trans (hRQ.trans hQS)) hgridS
      (hheight.trans (Real.exp_le_exp.mpr hQS)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgrid]
    exact hdiv
  · simpa only [hgrid] using hcoords
  · intro i j
    rw [hDf]
    exact (rationalLogHeight_le_of_height (hdirection i j) hheight).trans hQS
  · intro i j
    rw [hDf]
    exact (rationalLogHeight_le_of_height (hphase i j) hheight).trans hQS
  · intro i j
    rw [hDf]
    exact (rationalLogHeight_le_of_height (heval i j) hheight).trans hQS

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup

theorem exists_compatible_marked_evaluation_model (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I ι L : Type*} [Fintype I] [Fintype ι]
      [LieRing L] [LieAlgebra ℚ L] {r t e u : ℕ}
      (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (_hω : ∀ i, ω i ≤ s) (v : I → L) (w : I → ℕ) (marked : I → Bool)
      (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
      (J : LieIdeal ℚ L) (hJ : markedLieSpan v w marked 0 2 0 ≤ J.toSubmodule)
      (E : RationalFilteredNilmanifold (L ⧸ J) u e) {p : ℝ},
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (t : ℝ) ≤ p →
      (∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ p) →
      (∀ i j, rationalLogHeight (b.repr (v i) j) ≤ p) → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap J (b j)) i) ≤ p) →
      ∃ q : ℕ, q ≤ Fintype.card ι * (s + 1) * (t + 1) ^ s + t ∧
        ∃ D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) q,
          ∃ M : D.MultidegreeStructure (mixedCorrelationDegree s),
            M.filtration = markedShiftMultidegree F v w marked hw hv t ∧
            M.ComplexityLE ((p + C) ^ C) ∧
            bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid D.grid ∧
            (∀ i j, rationalLogHeight
              (D.basis.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) ≤
                (p + C) ^ C) ∧
            (∀ i j, rationalLogHeight (markedQuotientPhase F v w marked t (D.basis j) i) ≤
              (p + C) ^ C) ∧
            (∀ i j, rationalLogHeight
              (E.basis.repr (markedBaseEvaluation F v w marked t J hJ 0 (D.basis j)) i) ≤
                (p + C) ^ C) ∧
            (∀ z : D.filtration.Group, z ∈ D.lattice →
              (⟨markedBaseEvaluation F v w marked t J hJ 0 z.coord⟩ : E.filtration.Group) ∈ E.lattice) ∧
            (∀ z : D.filtration.Group, z ∈ D.lattice →
              IntegralVector (markedQuotientPhase F v w marked t z.coord)) ∧
            (∀ z : D.RealGroup, z ∈ D.realLattice →
              (⟨(markedBaseEvaluation F v w marked t J hJ 0).baseChange ℝ z.coord⟩ : E.RealGroup) ∈
                E.realLattice) ∧
            ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              ∀ a : Fin t → ℤ,
                (⟨(m : ℚ) • markedQuotientDirection F v w marked t (fun i => (a i : ℚ))⟩ :
                  D.filtration.Group) ∈ D.lattice := by
  obtain ⟨a, ha, hmodelbudget⟩ := exists_markedShiftModel_budget s
  obtain ⟨c, hcoverC, hcover⟩ := exists_marked_evaluation_lattice s
  let X : Polynomial ℕ := Polynomial.X
  let P₀ := (X + 1 + Polynomial.C a) ^ a
  let Q₀ := (P₀ + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P₀ + Q₀ + (Q₀ + 3) ^ 3)
  refine ⟨C, hC, ?_⟩
  intro I ι L _ _ _ _ r t e u F b ω hF hω v w marked hw hv J hJ E p hp hn ht hc hgen hE hcoef
  let P := (p + 1 + a) ^ a
  let Q := (P + c) ^ c
  have hp1 : p ≤ p + 1 := by linarith
  have hp1P : p + 1 ≤ P := by
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    calc
      p + 1 ≤ p + 1 + a := le_add_of_nonneg_right (Nat.cast_nonneg _)
      _ = (p + 1 + a) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ a)
  have hpP : p ≤ P := hp1.trans hp1P
  have hP : 0 ≤ P := hp.trans hpP
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hPQ : P ≤ Q := by
    have hc1 : 1 ≤ c := by omega
    have hc1' : (1 : ℝ) ≤ c := by exact_mod_cast hc1
    calc
      P ≤ P + c := le_add_of_nonneg_right (Nat.cast_nonneg _)
      _ = (P + c) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hc1
  have htotal : P + Q + (Q + 3) ^ 3 ≤ (p + C) ^ C := by
    simpa [X, P₀, Q₀, P, Q, Polynomial.eval₂_pow] using hbudget p hp
  have hPC : P ≤ (p + C) ^ C := by
    have hn3 : 0 ≤ (Q + 3) ^ 3 := by positivity
    linarith
  have hQC : Q ≤ (p + C) ^ C := by
    have hn3 : 0 ≤ (Q + 3) ^ 3 := by positivity
    linarith
  have hmC : (Q + 3) ^ 3 ≤ (p + C) ^ C := by linarith
  have hS : markedShiftModelBudget s (p + 1) ≤ P := hmodelbudget (p + 1) (by linarith)
  obtain ⟨q, hqdim, D, M, hMF, hM, _, hcoords, hdir, hphase, heval⟩ :=
    exists_markedShift_evaluation_model_with_budget F b ω hF hω v w marked hw hv
      (one_le_ceil_exp p) (fun i j k => rationalHeightLE_ceil_exp (hc i j k))
      (fun i j => rationalHeightLE_ceil_exp (hgen i j)) t J hJ E.basis
      (fun i j => rationalHeightLE_ceil_exp (hcoef i j)) 1 (by decide)
      (by linarith : 0 ≤ p + 1) (hn.trans hp1) (ht.trans hp1)
      (ceil_exp_le_exp_add_one hp) (ceil_exp_le_exp_add_one hp)
      (by exact_mod_cast Real.one_le_exp (by linarith : 0 ≤ p + 1))
  have hMP : M.ComplexityLE P := hM.mono M hS
  have hdirP (i j) := (hdir i j).trans hS
  have hphaseP (i j) := (hphase i j).trans hS
  have hevalP (i j) := (heval i j).trans hS
  obtain ⟨B, Λ, hB, hin, hout, _, _, hgrid, hMQ, hmap, hintegral, hrealmap⟩ :=
    hcover F v w marked D M J hJ E hP hMP (hE.mono E hpP) (ht.trans hpP) hevalP hphaseP
  let D' := D.withLattice Λ B hB hin hout
  let M' := M.withLattice Λ B hB hin hout
  have hdirQ : ∀ i j, rationalLogHeight
      (D'.basis.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) ≤ Q :=
    fun i j => (hdirP i j).trans hPQ
  have htQ : (t : ℝ) ≤ Q := (ht.trans hpP).trans hPQ
  obtain ⟨m, hm, hmb, hmlattice⟩ := exists_marked_direction_lattice_scale F v w marked t D'
    hQ hMQ.1.1 htQ hMQ.1.2.1 hdirQ
  refine ⟨q, hqdim, D', M', hMF, hMQ.mono M' hQC, hgrid,
    (fun i j => (hdirP i j).trans hPC), (fun i j => (hphaseP i j).trans hPC),
    (fun i j => (hevalP i j).trans hPC), hmap, hintegral, hrealmap,
    m, hm, hmb.trans (Real.exp_le_exp.mpr hmC), hmlattice⟩

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup

theorem exists_normalized_marked_model (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I ι L : Type*} [Fintype I] [Fintype ι]
      [LieRing L] [LieAlgebra ℚ L] {r t e u : ℕ}
      (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (_hω : ∀ i, ω i ≤ s) (v : I → L) (w : I → ℕ) (marked : I → Bool)
      (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
      (J : LieIdeal ℚ L) (hJ : markedLieSpan v w marked 0 2 0 ≤ J.toSubmodule)
      (E : RationalFilteredNilmanifold (L ⧸ J) u e) {p : ℝ},
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (t : ℝ) ≤ p →
      (∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ p) →
      (∀ i j, rationalLogHeight (b.repr (v i) j) ≤ p) → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap J (b j)) i) ≤ p) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ q : ℕ, q ≤ Fintype.card ι * (s + 1) * (t + 1) ^ s + t ∧
          ∃ D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) q,
            ∃ M : D.MultidegreeStructure (mixedCorrelationDegree s),
              M.filtration = markedShiftMultidegree F v w marked hw hv t ∧
              M.ComplexityLE ((p + C) ^ C) ∧
              (∀ i j, rationalLogHeight
                (D.basis.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) ≤
                  (p + C) ^ C) ∧
              (∀ i j, rationalLogHeight (normalizedMarkedPhase F v w marked t m (D.basis j) i) ≤
                (p + C) ^ C) ∧
              (∀ i j, rationalLogHeight
                (E.basis.repr (markedBaseEvaluation F v w marked t J hJ 0 (D.basis j)) i) ≤
                  (p + C) ^ C) ∧
              (∀ z : D.filtration.Group, z ∈ D.lattice →
                (⟨markedBaseEvaluation F v w marked t J hJ 0 z.coord⟩ : E.filtration.Group) ∈ E.lattice) ∧
              (∀ z : D.RealGroup, z ∈ D.realLattice →
                (⟨(markedBaseEvaluation F v w marked t J hJ 0).baseChange ℝ z.coord⟩ : E.RealGroup) ∈
                  E.realLattice) ∧
              (∀ z : D.filtration.Group, z ∈ D.lattice →
                IntegralVector (normalizedMarkedPhase F v w marked t m z.coord)) ∧
              ∀ a : Fin t → ℤ,
                (⟨(m : ℚ) • markedQuotientDirection F v w marked t (fun i => (a i : ℚ))⟩ :
                  D.filtration.Group) ∈ D.lattice := by
  obtain ⟨a, ha, hmodel⟩ := exists_compatible_marked_evaluation_model s
  let X : Polynomial ℕ := Polynomial.X
  let P₀ := (X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P₀ + (2 * P₀ + 3) ^ 5)
  refine ⟨C, hC, ?_⟩
  intro I ι L _ _ _ _ r t e u F b ω hF hω v w marked hw hv J hJ E p hp hn ht hc hgen hE hcoef
  let P := (p + a) ^ a
  let Q := (2 * P + 3) ^ 5
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hpP : p ≤ P := by
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    calc
      p ≤ p + a := le_add_of_nonneg_right (Nat.cast_nonneg _)
      _ = (p + a) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ a)
  have hTQ : 2 * P + 1 ≤ Q := by
    simpa only [show 2 * P + 1 + 2 = 2 * P + 3 by ring] using
      le_power_budget (by linarith : 0 ≤ 2 * P + 1) (by decide : 1 ≤ 5)
  have htotal : P + Q ≤ (p + C) ^ C := by
    simpa [X, P₀, P, Q, Polynomial.eval₂_pow] using hbudget p hp
  have hPC : P ≤ (p + C) ^ C := (le_add_of_nonneg_right hQ).trans htotal
  have hQC : Q ≤ (p + C) ^ C := (le_add_of_nonneg_left hP).trans htotal
  obtain ⟨q, hqdim, D, M, hMF, hM, _, hdir, hphase, heval, hmap, _, hrealmap,
      m, hm, hmb, hmlattice⟩ := hmodel F b ω hF hω v w marked hw hv J hJ E hp hn ht hc hgen hE hcoef
  obtain ⟨N, hN, hin, hout, _, hM'⟩ := exists_normalizedMarkedLattice_model F v w marked t D m M
    hP hM (ht.trans hpP) hm hmb hphase
  let Λ := normalizedMarkedLattice F v w marked t D m
  let D' := D.withLattice Λ N hN hin hout
  let M' := M.withLattice Λ N hN hin hout
  have hlatR : D'.realLattice ≤ D.realLattice :=
    Subgroup.map_mono (normalizedMarkedLattice_le F v w marked t D m)
  refine ⟨m, hm, hmb.trans (Real.exp_le_exp.mpr hPC), q, hqdim, D', M', hMF,
    hM'.mono M' hQC, (fun i j => (hdir i j).trans hPC), ?_,
    (fun i j => (heval i j).trans hPC), ?_, ?_, ?_, ?_⟩
  · intro i j
    exact (normalizedMarkedPhase_height F v w marked t m hm hP hmb (D.basis j) i
      (hphase i j)).trans (hTQ.trans hQC)
  · intro z hz
    exact hmap z hz.1
  · intro z hz
    exact hrealmap z (hlatR hz)
  · exact normalizedMarkedLattice_integral F v w marked t D m
  · exact fun a => normalizedMarkedLattice_direction F v w marked t D m hm a (hmlattice a)

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_induced_marked_observable (s u : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {r d t m e : ℕ}
      (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
      (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1) (hm : 0 < m)
      [TopologicalSpace (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)]
      [T2Space (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)]
      (D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) d)
      (J : LieIdeal ℚ L) (hJ : markedLieSpan v w marked 0 2 0 ≤ J.toSubmodule)
      [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ J))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ J))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ J))] [T2Space (ℝ ⊗[ℚ] (L ⧸ J))]
      (E : RationalFilteredNilmanifold (L ⧸ J) u e)
      (hmap : ∀ z : D.RealGroup, z ∈ D.realLattice →
        (⟨(markedBaseEvaluation F v w marked t J hJ 0).baseChange ℝ z.coord⟩ : E.RealGroup) ∈ E.realLattice)
      {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (t : ℝ) ≤ p → (m : ℝ) ≤ Real.exp p →
      (∀ i j, rationalLogHeight
        (D.basis.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) ≤ p) →
      (∀ i j, rationalLogHeight (normalizedMarkedPhase F v w marked t m (D.basis j) i) ≤ p) →
      (∀ i j, rationalLogHeight (E.basis.repr
        (markedBaseEvaluation F v w marked t J hJ 0 (D.basis j)) i) ≤ p) →
      (∀ z : D.filtration.Group, z ∈ D.lattice →
        IntegralVector (normalizedMarkedPhase F v w marked t m z.coord)) →
      (∀ a : Fin t → ℤ,
        (⟨(m : ℚ) • markedQuotientDirection F v w marked t (fun i => (a i : ℚ))⟩ :
          D.filtration.Group) ∈ D.lattice) →
      ∀ V : E.Space → ℂ, (∀ x, ‖V x‖ ≤ 1) →
      (letI := E.metricSpace; LipschitzWith ⟨Real.exp p, Real.exp_nonneg _⟩ V) →
      letI := D.metricSpace
      ∃ G : D.Space → ℂ,
        LipschitzWith ⟨Real.exp ((p + C) ^ C), Real.exp_nonneg _⟩ G ∧
        (∀ g : D.RealGroup,
          (∀ i, |torusPhaseLinear (normalizedMarkedPhase F v w marked t m) g.coord i| ≤ 1 / 4) →
          G (QuotientGroup.mk g) = markedLocalCoefficientValue F v w marked hw hv t m hm D J hJ E hmap V g) ∧
        ∀ x, ‖G x‖ ≤ 2 := by
  obtain ⟨A, _, hext⟩ := exists_induced_marked_observable_explicit s hs
  obtain ⟨C, hC, hbound⟩ := exists_inducedMarkedLipschitzBound_exp_bound s u A
  refine ⟨C, hC, ?_⟩
  intro I L _ _ r d t m e F v w marked hw hv hm _ _ _ _ D J hJ _ _ _ _ E hmap p hp hD hE ht hmp hdir hphase heval hint hlat V hnorm hV
  let := D.metricSpace
  obtain ⟨G, hG, hGeq, hGnorm⟩ := hext F v w marked hw hv hm D J hJ E hmap
    hp hD hE ht hmp hdir hphase heval hint hlat V hnorm hV
  refine ⟨G, hG.weaken ?_, hGeq, hGnorm⟩
  change (inducedMarkedLipschitzBound s d u e p
    ⟨Real.exp ((p + A) ^ A), Real.exp_nonneg _⟩ : ℝ) ≤ Real.exp ((p + C) ^ C)
  exact hbound d e p ⟨Real.exp ((p + A) ^ A), Real.exp_nonneg _⟩ hp hD.1 hE.1 le_rfl

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_induced_marked_model (s u : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I ι J L : Type*} [Fintype I] [Fintype ι]
      [LieRing L] [LieAlgebra ℚ L] {r t e : ℕ}
      (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (_hω : ∀ i, ω i ≤ s) (v : I → L) (w : I → ℕ) (marked : I → Bool)
      (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
      (Q : LieIdeal ℚ L) (hQ : markedLieSpan v w marked 0 2 0 ≤ Q.toSubmodule)
      [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ Q))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ Q))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ Q))] [T2Space (ℝ ⊗[ℚ] (L ⧸ Q))]
      (E : RationalFilteredNilmanifold (L ⧸ Q) u e) (V : J → E.Space → ℂ) {p : ℝ},
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (t : ℝ) ≤ p →
      (∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ p) →
      (∀ i j, rationalLogHeight (b.repr (v i) j) ≤ p) → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap Q (b j)) i) ≤ p) →
      (∀ i x, ‖V i x‖ ≤ 1) →
      (letI := E.metricSpace; ∀ i, LipschitzWith ⟨Real.exp p, Real.exp_nonneg _⟩ (V i)) →
      ∃ (m : ℕ) (hm : 0 < m), (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ d : ℕ, d ≤ Fintype.card ι * (s + 1) * (t + 1) ^ s + t ∧
          ∃ D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) d,
            ∃ M : D.MultidegreeStructure (mixedCorrelationDegree s),
              M.filtration = markedShiftMultidegree F v w marked hw hv t ∧
              M.ComplexityLE ((p + C) ^ C) ∧
              ∃ hmap : ∀ z : D.RealGroup, z ∈ D.realLattice →
                  (⟨(markedBaseEvaluation F v w marked t Q hQ 0).baseChange ℝ z.coord⟩ : E.RealGroup) ∈ E.realLattice,
                (∀ z : D.filtration.Group, z ∈ D.lattice →
                  IntegralVector (normalizedMarkedPhase F v w marked t m z.coord)) ∧
                (∀ a : Fin t → ℤ,
                  (⟨(m : ℚ) • markedQuotientDirection F v w marked t (fun i => (a i : ℚ))⟩ :
                    D.filtration.Group) ∈ D.lattice) ∧
                (letI := moduleTopology ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)
                 letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :=
                   IsModuleTopology.isTopologicalAddGroup ℝ _
                 letI := realification_moduleTopology_t2 D.basis
                 letI := D.metricSpace
                 ∃ G : J → D.Space → ℂ,
                   (∀ i x, ‖G i x‖ ≤ 2) ∧
                   (∀ i, LipschitzWith ⟨Real.exp ((p + C) ^ C), Real.exp_nonneg _⟩ (G i)) ∧
                   ∀ i (g : D.RealGroup),
                     (∀ j, |torusPhaseLinear (normalizedMarkedPhase F v w marked t m) g.coord j| ≤ 1 / 4) →
                     G i (QuotientGroup.mk g) =
                       markedLocalCoefficientValue F v w marked hw hv t m hm D Q hQ E hmap (V i) g) := by
  classical
  obtain ⟨A, hA, hmodel⟩ := exists_normalized_marked_model s
  obtain ⟨B, _, hext⟩ := exists_induced_marked_observable s u hs
  let P₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P₀ + (P₀ + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro I ι J L _ _ _ _ r t e F b ω hF hω v w marked hw hv Q hQ _ _ _ _ E V p hp hd ht hc hgen hE hproj hVnorm hV
  let P := (p + A) ^ A
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hpP : p ≤ P := by
    apply (le_power_budget hp (a := A) (by omega)).trans
    change (p + 2) ^ A ≤ (p + A) ^ A
    exact pow_le_pow_left₀ (by linarith) (add_le_add le_rfl (by exact_mod_cast hA)) A
  have htotal : P + (P + B) ^ B ≤ (p + C) ^ C := by
    simpa [P₀, P, Polynomial.eval₂_pow] using hbudget p hp
  have hPC : P ≤ (p + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans htotal
  have hEC : (P + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left hP).trans htotal
  obtain ⟨m, hm, hmp, d, hdim, D, M, hMF, hM, hdir, hphase, heval, _, hmap, hint, hlat⟩ :=
    hmodel F b ω hF hω v w marked hw hv Q hQ E hp hd ht hc hgen hE hproj
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hPC), d, hdim, D, M, hMF,
    hM.mono M hPC, hmap, hint, hlat, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 D.basis
  let := D.metricSpace
  let := E.metricSpace
  have hchoose (i : J) := hext F v w marked hw hv hm D Q hQ E hmap hP hM.1
    (hE.mono E hpP) (ht.trans hpP) hmp hdir hphase heval hint hlat (V i) (hVnorm i)
    ((hV i).weaken (show (⟨Real.exp p, Real.exp_nonneg p⟩ : ℝ≥0) ≤
      ⟨Real.exp P, Real.exp_nonneg P⟩ from Real.exp_le_exp.mpr hpP))
  choose G hG hGeq hGnorm using hchoose
  refine ⟨G, hGnorm, ?_, hGeq⟩
  intro i
  exact (hG i).weaken (show (⟨Real.exp ((P + B) ^ B), Real.exp_nonneg _⟩ : ℝ≥0) ≤
    ⟨Real.exp ((p + C) ^ C), Real.exp_nonneg _⟩ from Real.exp_le_exp.mpr hEC)

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_native_induced_marked_model (s u : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I J L : Type*} [Fintype I]
      [LieRing L] [LieAlgebra ℚ L] {r t e n : ℕ}
      (F : DegreeRankLieFiltration L s r) (A : RationalFilteredNilmanifold L s n)
      (_hFA : F.associatedDegree = A.filtration) (v : I → L) (w : I → ℕ) (marked : I → Bool)
      (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
      (Q : LieIdeal ℚ L) (hQ : markedLieSpan v w marked 0 2 0 ≤ Q.toSubmodule)
      [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ Q))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ Q))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ Q))] [T2Space (ℝ ⊗[ℚ] (L ⧸ Q))]
      (E : RationalFilteredNilmanifold (L ⧸ Q) u e) (V : J → E.Space → ℂ) {p : ℝ},
      0 ≤ p → A.GeometryComplexityLE p → (t : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (A.basis.repr (v i) j) ≤ p) → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap Q (A.basis j)) i) ≤ p) →
      (∀ i x, ‖V i x‖ ≤ 1) →
      (letI := E.metricSpace; ∀ i, LipschitzWith ⟨Real.exp p, Real.exp_nonneg _⟩ (V i)) →
      ∃ (m : ℕ) (hm : 0 < m), (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ d : ℕ, d ≤ n * (s + 1) * (t + 1) ^ s + t ∧
          ∃ D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) d,
            ∃ M : D.MultidegreeStructure (mixedCorrelationDegree s),
              M.filtration = markedShiftMultidegree F v w marked hw hv t ∧
              M.ComplexityLE ((p + C) ^ C) ∧
              ∃ hmap : ∀ z : D.RealGroup, z ∈ D.realLattice →
                  (⟨(markedBaseEvaluation F v w marked t Q hQ 0).baseChange ℝ z.coord⟩ : E.RealGroup) ∈ E.realLattice,
                (∀ z : D.filtration.Group, z ∈ D.lattice →
                  IntegralVector (normalizedMarkedPhase F v w marked t m z.coord)) ∧
                (∀ a : Fin t → ℤ,
                  (⟨(m : ℚ) • markedQuotientDirection F v w marked t (fun i => (a i : ℚ))⟩ :
                    D.filtration.Group) ∈ D.lattice) ∧
                (letI := moduleTopology ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)
                 letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :=
                   IsModuleTopology.isTopologicalAddGroup ℝ _
                 letI := realification_moduleTopology_t2 D.basis
                 letI := D.metricSpace
                 ∃ G : J → D.Space → ℂ,
                   (∀ i x, ‖G i x‖ ≤ 2) ∧
                   (∀ i, LipschitzWith ⟨Real.exp ((p + C) ^ C), Real.exp_nonneg _⟩ (G i)) ∧
                   ∀ i (g : D.RealGroup),
                     (∀ j, |torusPhaseLinear (normalizedMarkedPhase F v w marked t m) g.coord j| ≤ 1 / 4) →
                     G i (QuotientGroup.mk g) =
                       markedLocalCoefficientValue F v w marked hw hv t m hm D Q hQ E hmap (V i) g) := by
  obtain ⟨B, _, hmodel⟩ := exists_induced_marked_model s u hs
  let X : Polynomial ℕ := Polynomial.X + (Polynomial.X + 3) ^ 11 + 1
  let P₀ := X + (X + 2) ^ 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P₀ + (P₀ + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro I J L _ _ _ r t e n F A hFA v w marked hw hv Q hQ _ _ _ _ E V p hp hA ht hgen hE hproj hVnorm hV
  obtain ⟨b, ω, N, _, _, hfil, hb, hbinv, hbc, _, _, _, _⟩ := A.exists_controlled_adapted_basis hp hA
  have hFb : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}) := by
    simpa only [hFA] using hfil
  have hω := F.associatedDegree.adaptedBasis_weight_le_step b ω hFb
  let x := p + (p + 3) ^ 11 + 1
  let P := x + (x + 2) ^ 4
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hpx : p ≤ x := by dsimp [x]; linarith [pow_nonneg (by linarith : 0 ≤ p + 3) 11]
  have hpx1 : p + 1 ≤ x := by dsimp [x]; linarith [pow_nonneg (by linarith : 0 ≤ p + 3) 11]
  have hxP : x ≤ P := le_add_of_nonneg_right (by positivity)
  have hpP : p ≤ P := hpx.trans hxP
  have hpowP : (x + 2) ^ 4 ≤ P := by dsimp [P]; linarith
  have h5x : (p + 3) ^ 5 ≤ x := by
    have hh := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + 3) (by decide : 5 ≤ 11)
    dsimp [x]
    linarith
  have h11P : (p + 3) ^ 11 ≤ P := by
    apply le_trans ?_ hxP
    dsimp [x]
    linarith
  have hdim : (Fintype.card (Fin (finrank ℚ L)) : ℝ) ≤ P := by
    rw [Fintype.card_fin, finrank_eq_card_basis A.basis, Fintype.card_fin]
    exact hA.1.trans hpP
  have hdimx : (Fintype.card (Fin n) : ℝ) ≤ x := by simpa only [Fintype.card_fin] using hA.1.trans hpx
  have hgenb (i j) : rationalLogHeight (b.repr (v i) j) ≤ P := by
    have hh := linearMap_coordinate_logHeight A.basis b (LinearMap.id : L →ₗ[ℚ] L) hx hdimx
      (fun a c => (hbinv a c).trans h5x) (v i) (fun a => (hgen i a).trans hpx) j
    exact hh.trans hpowP
  have hprojb (i j) : rationalLogHeight (E.basis.repr (lieQuotientMap Q (b j)) i) ≤ P := by
    exact (linearMap_coordinate_logHeight A.basis E.basis (lieQuotientMap Q).toLinearMap hx hdimx
      (fun a c => (hproj c a).trans hpx) (b j) (fun a => (hb j a).trans hpx1) i).trans hpowP
  have htotal : P + (P + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, P₀, P, x, Polynomial.eval₂_pow] using hbudget p hp
  have hbound : (P + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left hP).trans htotal
  let := E.metricSpace
  obtain ⟨m, hm, hmp, d, hdimd, D, M, hMF, hM, hmap, hint, hlat, hobs⟩ :=
    hmodel F b ω hFb hω v w marked hw hv Q hQ E V hP hdim (ht.trans hpP)
      (fun i j k => (hbc i j k).trans h11P) hgenb (hE.mono E hpP) hprojb hVnorm
      (fun i => (hV i).weaken (show (⟨Real.exp p, Real.exp_nonneg p⟩ : ℝ≥0) ≤
        ⟨Real.exp P, Real.exp_nonneg P⟩ from Real.exp_le_exp.mpr hpP))
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hbound), d, ?_, D, M, hMF,
    hM.mono M hbound, hmap, hint, hlat, ?_⟩
  · simpa only [Fintype.card_fin, finrank_eq_card_basis A.basis] using hdimd
  · let := moduleTopology ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)
    let : IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
    let := realification_moduleTopology_t2 D.basis
    let := D.metricSpace
    obtain ⟨G, hGn, hGL, hGe⟩ := hobs
    refine ⟨G, hGn, ?_, hGe⟩
    intro i
    exact (hGL i).weaken (show (⟨Real.exp ((P + B) ^ B), Real.exp_nonneg _⟩ : ℝ≥0) ≤
      ⟨Real.exp ((p + C) ^ C), Real.exp_nonneg _⟩ from Real.exp_le_exp.mpr hbound)

end Erdos3

end

section

namespace Erdos3.QuadraticMarked

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

abbrev Seed := RationalTorus.Algebra 1

noncomputable def filtration : DegreeRankLieFiltration Seed 1 1 :=
  (RationalTorus.filtration 1).canonicalDegreeRank

noncomputable def generators : Fin 1 → Seed := RationalTorus.basis 1

def weights : Fin 1 → ℕ := fun _ => 1

def marked : Fin 1 → Bool := fun _ => true

theorem weight_pos (i : Fin 1) : 0 < weights i := by
  change 0 < (1 : ℕ)
  omega

theorem generator_mem (i : Fin 1) : generators i ∈ filtration.layer (weights i) 1 := by
  change generators i ∈ (RationalTorus.filtration 1).rankLayer 1 1
  rw [NilpotentLieFiltration.rankLayer_one, (RationalTorus.filtration 1).one_eq_top]
  trivial

theorem second_marked_span : markedLieSpan generators weights marked 0 2 0 ≤
    (⊥ : LieIdeal ℚ Seed).toSubmodule := by
  rw [markedLieSpan_marked_terminal filtration generators weights marked weight_pos generator_mem]
  exact bot_le

abbrev Algebra (t : ℕ) := MarkedShiftQuotient filtration generators weights marked t

noncomputable def multidegree (t : ℕ) :
    MultidegreeLieFiltration (Fin 2) (Algebra t) 2 (mixedCorrelationDegree 1) :=
  markedShiftMultidegree filtration generators weights marked weight_pos generator_mem t

noncomputable def phase (t m : ℕ) := normalizedMarkedPhase filtration generators weights marked t m

noncomputable def evaluation (t : ℕ) :=
  markedBaseEvaluation filtration generators weights marked t (⊥ : LieIdeal ℚ Seed) second_marked_span 0

noncomputable def localCharacter {t d : ℕ} (m : ℕ)
    (D : RationalFilteredNilmanifold (Algebra t) 2 d)
    (η : RationalTorus.BottomQuotient 1 →ₗ[ℚ] ℚ) (g : D.RealGroup) : ℂ :=
  CircleFourier.character ((realifyFunctional η ((evaluation t).baseChange ℝ
    (normalizedMarkedRetraction filtration generators weights marked weight_pos generator_mem t m D g).coord) : ℝ) :
      CircleFourier.Circle)

def Model (t : ℕ) (η : RationalTorus.BottomQuotient 1 →ₗ[ℚ] ℚ) (p : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp p ∧
    ∃ (d : ℕ) (D : RationalFilteredNilmanifold (Algebra t) 2 d),
      d ≤ 3 * t + 2 ∧ ∃ M : D.MultidegreeStructure (mixedCorrelationDegree 1),
        M.filtration = multidegree t ∧ M.ComplexityLE p ∧
        (∀ z : D.filtration.Group, z ∈ D.lattice → IntegralVector (phase t m z.coord)) ∧
        (∀ a : Fin t → ℤ, (⟨(m : ℚ) • markedQuotientDirection
          filtration generators weights marked t (fun i => (a i : ℚ))⟩ : D.filtration.Group) ∈ D.lattice) ∧
        (letI := moduleTopology ℝ (ℝ ⊗[ℚ] Algebra t)
         letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] Algebra t) := IsModuleTopology.isTopologicalAddGroup ℝ _
         letI := realification_moduleTopology_t2 D.basis
         letI := D.metricSpace
         ∃ G : D.Space → ℂ, (∀ x, ‖G x‖ ≤ 2) ∧
           LipschitzWith ⟨Real.exp p, Real.exp_nonneg _⟩ G ∧
           ∀ g : D.RealGroup,
             (∀ i, |torusPhaseLinear (phase t m) g.coord i| ≤ 1 / 4) →
             G (QuotientGroup.mk g) = localCharacter m D η g)

theorem Model.mono {t : ℕ} {η : RationalTorus.BottomQuotient 1 →ₗ[ℚ] ℚ}
    {p q : ℝ} (h : Model t η p) (hpq : p ≤ q) : Model t η q := by
  obtain ⟨m, hm, hmp, d, D, hd, M, hMF, hM, hint, hlat, hG⟩ := h
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hpq), d, D, hd, M, hMF,
    hM.mono M hpq, hint, hlat, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] Algebra t)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] Algebra t) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 D.basis
  let := D.metricSpace
  obtain ⟨G, hn, hl, he⟩ := hG
  exact ⟨G, hn, hl.weaken (Real.exp_le_exp.mpr hpq), he⟩

theorem filtration_layers (j : ℕ) : filtration.associatedDegree.layer j =
    Submodule.span ℚ (RationalTorus.basis 1 '' {i | j ≤ weights i}) := by
  simpa only [filtration, NilpotentLieFiltration.canonicalDegreeRank_associatedDegree_layer, weights]
    using RationalTorus.basis_layers 1 j

theorem structure_height {p : ℝ} (hp : 0 ≤ p) (i j k : Fin 1) :
    rationalLogHeight (lieStructureConstants (RationalTorus.basis 1) i j k) ≤ p := by
  simpa [lieStructureConstants, RationalTorus.lie_eq_zero, rationalLogHeight] using hp

theorem generator_height {p : ℝ} (hp : 0 ≤ p) (i j : Fin 1) :
    rationalLogHeight ((RationalTorus.basis 1).repr (generators i) j) ≤ p :=
  rationalLogHeight_le_of_height (basis_repr_height_one _ _ _)
    (by simpa only [Nat.cast_one] using Real.one_le_exp hp)

theorem exists_model_from_seed :
    ∃ C : ℕ, 2 ≤ C ∧ ∀
      [TopologicalSpace (ℝ ⊗[ℚ] RationalTorus.BottomQuotient 1)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] RationalTorus.BottomQuotient 1)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] RationalTorus.BottomQuotient 1)]
      [T2Space (ℝ ⊗[ℚ] RationalTorus.BottomQuotient 1)] {e : ℕ}
      (E : RationalFilteredNilmanifold (RationalTorus.BottomQuotient 1) 1 e)
      (η : RationalTorus.BottomQuotient 1 →ₗ[ℚ] ℚ) (V : E.Space → ℂ)
      {p : ℝ}, 1 ≤ p → ∀ t : ℕ, (t : ℝ) ≤ p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap (⊥ : LieIdeal ℚ Seed)
        (RationalTorus.basis 1 j)) i) ≤ p) →
      (∀ x, ‖V x‖ ≤ 1) →
      (letI := E.metricSpace; LipschitzWith ⟨Real.exp p, Real.exp_nonneg _⟩ V) →
      (∀ z : E.RealGroup, V (QuotientGroup.mk z) = logCharacter (realifyFunctional η) z) →
      Model t η ((p + C) ^ C) := by
  obtain ⟨C, hC, hmodel⟩ := exists_induced_marked_model 1 1 (by decide)
  refine ⟨C, hC, ?_⟩
  intro _ _ _ _ e E η V p hp t ht hE hproj hVnorm hVLip hVeq
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  obtain ⟨m, hm, hmp, d, hdim, D, M, hMF, hM, hmap, hint, hlat, hG⟩ :=
    hmodel (t := t) filtration (RationalTorus.basis 1) weights filtration_layers (fun _ => le_rfl)
      generators weights marked weight_pos generator_mem (⊥ : LieIdeal ℚ Seed) second_marked_span
      E (fun _ : Unit => V) hp0 (by simpa only [Fintype.card_fin, Nat.cast_one] using hp)
      ht (structure_height hp0) (generator_height hp0) hE hproj
      (fun _ => hVnorm) (fun _ => hVLip)
  refine ⟨m, hm, hmp, d, D, ?_, M, hMF, hM, hint, hlat, ?_⟩
  · norm_num only [Fintype.card_fin, Nat.reduceAdd, pow_one, one_mul] at hdim
    omega
  · let := moduleTopology ℝ (ℝ ⊗[ℚ] Algebra t)
    let : IsTopologicalAddGroup (ℝ ⊗[ℚ] Algebra t) := IsModuleTopology.isTopologicalAddGroup ℝ _
    let := realification_moduleTopology_t2 D.basis
    let := D.metricSpace
    obtain ⟨G, hGnorm, hGLip, hGeq⟩ := hG
    refine ⟨G (), hGnorm (), hGLip (), ?_⟩
    intro g hg
    rw [hGeq () g hg, markedLocalCoefficientValue_apply, hVeq]
    rfl

theorem exists_model :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}, 1 ≤ p → ∀ t : ℕ, (t : ℝ) ≤ p →
      ∃ η : RationalTorus.BottomQuotient 1 →ₗ[ℚ] ℚ,
        (∀ x : Seed, η (lieQuotientMap (⊥ : LieIdeal ℚ Seed) x) = x 0) ∧
        Model t η ((p + C) ^ C) := by
  obtain ⟨A, hA, hseed⟩ := RationalTorus.exists_bottom_quotient_character
  obtain ⟨B, _, hmodel⟩ := exists_model_from_seed
  let X : Polynomial ℕ := Polynomial.X
  let P : Polynomial ℕ := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + (P + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p hp t ht
  classical
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    apply (le_power_budget hp0 (a := A) (by omega)).trans
    change (p + 2) ^ A ≤ (p + A) ^ A
    exact pow_le_pow_left₀ (by linarith) (add_le_add le_rfl (by exact_mod_cast hA)) A
  have htotal : q + (q + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp0
  have hBC : (q + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left hq).trans htotal
  have hspan : (⊥ : LieIdeal ℚ Seed).toSubmodule =
      Submodule.span ℚ (RationalTorus.basis 1 '' (∅ : Set (Fin 1))) := by simp
  let qb := NilpotentLieFiltration.quotientFinBasis (RationalTorus.basis 1)
    (⊥ : LieIdeal ℚ Seed) ∅ hspan
  let := moduleTopology ℝ (ℝ ⊗[ℚ] RationalTorus.BottomQuotient 1)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] RationalTorus.BottomQuotient 1) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 qb
  obtain ⟨e, E, hE, hproj, η, V, hη, hVLip, hVnorm, hVeq⟩ := hseed 1 0 hp0 (by simpa using hp)
  have hm : Model t η ((q + B) ^ B) := hmodel E η V (hp.trans hpq) t (ht.trans hpq)
    (hE.mono E hpq) (fun i j => (hproj i j).trans hpq) (fun x => (hVnorm x).le) hVLip hVeq
  exact ⟨η, hη, hm.mono hBC⟩

end Erdos3.QuadraticMarked

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module NilpotentLieBCHGroup VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

def HasCommonInducedCorrelationFamily
    {τ K I J : Type*} [Fintype I] [Fintype J]
    {s k r N n e degree : ℕ} [NeZero N] {b p q P Z : ℝ}
    {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
    {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
    (D : R.CommonData P) (t : ℕ)
    (A : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s n)
    (Q : RationalFilteredNilmanifold D.DependentQuotient k e)
    [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [TopologicalSpace (ℝ ⊗[ℚ] D.DependentQuotient)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.DependentQuotient)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.DependentQuotient)]
    [T2Space (ℝ ⊗[ℚ] D.DependentQuotient)]
    {S : Subgroup A.RealGroup} {T : Subgroup Q.RealGroup}
    (V : A.UnitVerticalObservable S I Z) (U : Q.UnitVerticalObservable T J Z)
    (hφ : A.lattice ≤ Q.lattice.comap (mapOfSteps
      (hL := A.filtration.lowerCentralSeries_eq_bot)
      (hM := Q.filtration.lowerCentralSeries_eq_bot) D.dependentQuotientMap))
    (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
    (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
    (u c : Fin t → ℝ) (h₀ : ZMod N) (h : τ → ZMod N)
    (a v : τ → A.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (f : τ → K → ZMod N → ℂ) (B : ℝ) : Prop :=
    ∃ (m : ℕ) (_hm : 0 < m), (m : ℝ) ≤ Real.exp B ∧
            ∃ d : ℕ, d ≤ n * (s + 1) * (t + 1) ^ s + t ∧
              ∃ E : RationalFilteredNilmanifold
                (MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
                  D.coefficientWeight D.coefficientIsDependent t) (s + 1) d,
                ∃ M : E.MultidegreeStructure (mixedCorrelationDegree s),
                  M.filtration = D.markedQuotientMultidegree t ∧ M.ComplexityLE B ∧
                  (letI := moduleTopology ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
                     D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t)
                   letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
                     D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t) :=
                       IsModuleTopology.isTopologicalAddGroup ℝ _
                   letI := realification_moduleTopology_t2 E.basis
                   letI := E.metricSpace
                   ∃ G : J → E.Space → ℂ,
                     (∀ j z, ‖G j z‖ ≤ 2) ∧
                     (∀ j, LipschitzWith ⟨Real.exp B, Real.exp_nonneg _⟩ (G j)) ∧
                     ∀ z, Nonempty (NativeVectorCorrelation degree N B
                       (fun ij : K × ((I × I) × (I × J)) => fun n =>
                         f z ij.1 n * star (G ij.2.2.2 (QuotientGroup.mk
                           ((D.markedQuotientMultidegree t).realification.polynomialOrbitEval
                             (correlationInput ((h z).val : ℤ) (n.val : ℤ))
                             (D.localPhaseMarkedOrbit t x y u c h₀ m)))) *
                         star (V.observable ij.2.1.1 (QuotientGroup.mk
                             (A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                               (fun _ => (n.val : ℤ)) (v z))) *
                           star (V.observable ij.2.1.2 (QuotientGroup.mk
                             (A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                               (fun _ => (n.val : ℤ)) (a z))))) *
                         star (mapDifferenceObservable V U D.dependentQuotientMap hφ ij.2.2 (QuotientGroup.mk
                           (A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                             (fun _ => (n.val : ℤ)) (a z)))))))

theorem hasCommonInducedCorrelationFamily_of_model
    {τ K I J : Type*} [Fintype I] [Fintype J]
    {s k r N n e degree : ℕ} [NeZero N] {b p q P Z : ℝ}
    {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
    {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
    (D : R.CommonData P) (t : ℕ)
    (A : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s n)
    (Q : RationalFilteredNilmanifold D.DependentQuotient k e)
    [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [TopologicalSpace (ℝ ⊗[ℚ] D.DependentQuotient)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.DependentQuotient)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.DependentQuotient)]
    [T2Space (ℝ ⊗[ℚ] D.DependentQuotient)]
    {S : Subgroup A.RealGroup} {T : Subgroup Q.RealGroup}
    (V : A.UnitVerticalObservable S I Z) (U : Q.UnitVerticalObservable T J Z)
    (hφ : A.lattice ≤ Q.lattice.comap (mapOfSteps
      (hL := A.filtration.lowerCentralSeries_eq_bot)
      (hM := Q.filtration.lowerCentralSeries_eq_bot) D.dependentQuotientMap))
    (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
    (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
    (u c : Fin t → ℝ) (h₀ : ZMod N) (h : τ → ZMod N)
    (a v : τ → A.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (f : τ → K → ZMod N → ℂ) (B C : ℝ) (hs : 1 ≤ s)
    (hZ : 0 ≤ Z) (hI : (Fintype.card I : ℝ) ≤ Real.exp Z)
    (hJ : (Fintype.card J : ℝ) ≤ Real.exp Z)
    (hsmall : ∀ z i, |affineCyclicTorusLocalLift u c h₀ (h z) i| ≤ 1 / 4)
    (ha : ∀ z, (a z).log = positiveUnivariate (fun j => (x j).val +
      ∑ i, affineCyclicTorusLocalLift u c h₀ (h z) i • (y j i).val))
    (hcorr : ∀ z, Nonempty (NativeVectorCorrelation degree N Z (fun ij : K × I => fun n =>
      f z ij.1 n * star (V.observable ij.2 (QuotientGroup.mk
        (A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
          (fun _ => (n.val : ℤ)) (v z)))))))
    (m : ℕ) (hm : 0 < m) (hmp : (m : ℝ) ≤ Real.exp B)
    (d : ℕ) (hdim : d ≤ n * (s + 1) * (t + 1) ^ s + t)
    (E : RationalFilteredNilmanifold
      (MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t) (s + 1) d)
    (M : E.MultidegreeStructure (mixedCorrelationDegree s))
    (hMF : M.filtration = D.markedQuotientMultidegree t) (hM : M.ComplexityLE B)
    (hmap : ∀ z : E.RealGroup, z ∈ E.realLattice →
      (⟨(D.markedDependentEvaluation t 0).baseChange ℝ z.coord⟩ : Q.RealGroup) ∈ Q.realLattice)
    (hlat : ∀ b : Fin t → ℤ,
      (⟨(m : ℚ) • markedQuotientDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t (fun i => (b i : ℚ))⟩ : E.filtration.Group) ∈ E.lattice)
    (hobs :
      letI := moduleTopology ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
        D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t)
      letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
        D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t) :=
          IsModuleTopology.isTopologicalAddGroup ℝ _
      letI := realification_moduleTopology_t2 E.basis
      letI := E.metricSpace
      ∃ G : J → E.Space → ℂ, (∀ j z, ‖G j z‖ ≤ 2) ∧
        (∀ j, LipschitzWith ⟨Real.exp B, Real.exp_nonneg _⟩ (G j)) ∧
        ∀ j (g : E.RealGroup),
          (∀ i, |torusPhaseLinear (normalizedMarkedPhase D.coefficientFreeFiltration D.coefficientFreeGenerator
            D.coefficientWeight D.coefficientIsDependent t m) g.coord i| ≤ 1 / 4) →
          G j (QuotientGroup.mk g) = markedLocalCoefficientValue
            D.coefficientFreeFiltration D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent
            D.coefficientWeight_pos D.coefficientFreeGenerator_mem_layer t m hm E
            (D.dependentWordIdeal 0 2 0) le_rfl Q hmap (U.observable j) g)
    (hBC : B ≤ C) (hthree : Z + Z + Z ≤ C) :
    D.HasCommonInducedCorrelationFamily (degree := degree) t A Q V U hφ x y u c h₀ h a v f C := by
  unfold HasCommonInducedCorrelationFamily
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hBC), d, hdim, E, M, hMF,
    hM.mono M hBC, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 E.basis
  let := E.metricSpace
  obtain ⟨G, hGn, hGL, hGe⟩ := hobs
  refine ⟨G, hGn, ?_, ?_⟩
  · intro j
    exact (hGL j).weaken (show (⟨Real.exp B, Real.exp_nonneg _⟩ : ℝ≥0) ≤
      ⟨Real.exp C, Real.exp_nonneg _⟩ from Real.exp_le_exp.mpr hBC)
  · intro z
    refine Nonempty.map (fun Cz => NativeVectorCorrelation.mono Cz hthree) ?_
    exact D.exists_local_induced_comparison_correlation
      (d := d) (e := e) (k := k) (l := n) (A := K) (I := I) (J := J)
      (degree := degree) (z := Z) (q₁ := Z) (q₂ := Z) (qV := Z) (S := S) (T := T)
      t x y u c h₀ m hm hs E A Q hφ hmap hlat
      V U G hGe (a z) (v z) (h z) (hsmall z) (ha z) (f z) hZ hZ hI hJ
      (Classical.choice (hcorr z))

theorem exists_common_induced_correlation_family (s k : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {τ K I J : Type*} [Fintype I] [Fintype J]
      {r N n e degree : ℕ} [NeZero N] {b p q P Z : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
      (D : R.CommonData P) (t : ℕ)
      (A : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s n)
      (_hFA : D.coefficientFreeFiltration.associatedDegree = A.filtration)
      (Q : RationalFilteredNilmanifold D.DependentQuotient k e)
      [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
      [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
      [TopologicalSpace (ℝ ⊗[ℚ] D.DependentQuotient)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.DependentQuotient)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.DependentQuotient)]
      [T2Space (ℝ ⊗[ℚ] D.DependentQuotient)]
      {S : Subgroup A.RealGroup} {T : Subgroup Q.RealGroup}
      (V : A.UnitVerticalObservable S I Z) (U : Q.UnitVerticalObservable T J Z)
      (hφ : A.lattice ≤ Q.lattice.comap (mapOfSteps
        (hL := A.filtration.lowerCentralSeries_eq_bot) (hM := Q.filtration.lowerCentralSeries_eq_bot) D.dependentQuotientMap)),
      0 ≤ Z → A.GeometryComplexityLE Z → Q.GeometryComplexityLE Z → (t : ℝ) ≤ Z →
      (∀ i j, rationalLogHeight (A.basis.repr (D.coefficientFreeGenerator i) j) ≤ Z) →
      (∀ i j, rationalLogHeight (Q.basis.repr (D.dependentQuotientMap (A.basis j)) i) ≤ Z) →
      (Fintype.card I : ℝ) ≤ Real.exp Z → (Fintype.card J : ℝ) ≤ Real.exp Z →
      ∀ (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
        (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
        (u c : Fin t → ℝ) (h₀ : ZMod N) (h : τ → ZMod N)
        (a v : τ → A.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)),
        (∀ z i, |affineCyclicTorusLocalLift u c h₀ (h z) i| ≤ 1 / 4) →
        (∀ z, (a z).log = positiveUnivariate (fun j => (x j).val +
          ∑ i, affineCyclicTorusLocalLift u c h₀ (h z) i • (y j i).val)) →
        ∀ f : τ → K → ZMod N → ℂ,
          (∀ z, Nonempty (NativeVectorCorrelation degree N Z (fun ij : K × I => fun n =>
            f z ij.1 n * star (V.observable ij.2 (QuotientGroup.mk
              (A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => (n.val : ℤ)) (v z))))))) →
          D.HasCommonInducedCorrelationFamily (degree := degree) t A Q V U hφ
            x y u c h₀ h a v f ((Z + C) ^ C) := by
  obtain ⟨B, _, hmodel⟩ := exists_native_induced_marked_model s k hs
  let P₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (3 * Polynomial.X + P₀)
  refine ⟨C, hC, ?_⟩
  intro τ K I J _ _ r N n e degree _ b p q P Z W out H R D t A hFA Q _ _ _ _ _ _ _ _ S T V U hφ
    hZ hA hQ ht hgen hproj hI hJ x y u c h₀ h a v hsmall ha f hcorr
  let Q₀ := (Z + B) ^ B
  have hQ₀ : 0 ≤ Q₀ := by dsimp [Q₀]; positivity
  have htotal : 3 * Z + Q₀ ≤ (Z + C) ^ C := by
    simpa [P₀, Q₀, Polynomial.eval₂_pow] using hbudget Z hZ
  have hQC : Q₀ ≤ (Z + C) ^ C := by linarith
  have hthree : Z + Z + Z ≤ (Z + C) ^ C := by linarith
  let := Q.metricSpace
  obtain ⟨m, hm, hmp, d, hdim, E, M, hMF, hM, hmap, hint, hlat, hobs⟩ :=
    hmodel D.coefficientFreeFiltration A hFA D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent
      D.coefficientWeight_pos D.coefficientFreeGenerator_mem_layer (D.dependentWordIdeal 0 2 0) le_rfl Q U.observable
      hZ hA ht hgen hQ hproj U.norm
      (fun j => (U.lipschitz j).weaken (show U.lipBound ≤ ⟨Real.exp Z, Real.exp_nonneg _⟩ from U.lip_bound))
  exact D.hasCommonInducedCorrelationFamily_of_model t A Q V U hφ x y u c h₀ h a v f
    Q₀ ((Z + C) ^ C) hs hZ hI hJ hsmall ha hcorr m hm hmp d hdim E M hMF hM hmap hlat hobs hQC hthree

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module NilpotentLieBCHGroup RationalFilteredNilmanifold
open scoped TensorProduct NNReal

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem HasCommonInducedCorrelationFamily.mono
    {τ K I J : Type*} [Fintype I] [Fintype J]
    {s k r N n e degree : ℕ} [NeZero N] {b p q P Z : ℝ}
    {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
    {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
    (D : R.CommonData P) (t : ℕ)
    (A : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s n)
    (Q : RationalFilteredNilmanifold D.DependentQuotient k e)
    [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
    [TopologicalSpace (ℝ ⊗[ℚ] D.DependentQuotient)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.DependentQuotient)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.DependentQuotient)]
    [T2Space (ℝ ⊗[ℚ] D.DependentQuotient)]
    {S : Subgroup A.RealGroup} {T : Subgroup Q.RealGroup}
    (V : A.UnitVerticalObservable S I Z) (U : Q.UnitVerticalObservable T J Z)
    (hφ : A.lattice ≤ Q.lattice.comap (mapOfSteps
      (hL := A.filtration.lowerCentralSeries_eq_bot)
      (hM := Q.filtration.lowerCentralSeries_eq_bot) D.dependentQuotientMap))
    (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
    (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
    (u c : Fin t → ℝ) (h₀ : ZMod N) (h : τ → ZMod N)
    (a v : τ → A.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (f : τ → K → ZMod N → ℂ) {B C : ℝ}
    (hfamily : D.HasCommonInducedCorrelationFamily (degree := degree) t A Q V U hφ x y u c h₀ h a v f B)
    (hBC : B ≤ C) :
    D.HasCommonInducedCorrelationFamily (degree := degree) t A Q V U hφ x y u c h₀ h a v f C := by
  obtain ⟨m, hm, hmp, d, hdim, E, M, hMF, hM, hobs⟩ := hfamily
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hBC), d, hdim, E, M, hMF,
    hM.mono M hBC, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 E.basis
  let := E.metricSpace
  obtain ⟨G, hGn, hGL, hcorr⟩ := hobs
  refine ⟨G, hGn, ?_, ?_⟩
  · intro j
    exact (hGL j).weaken (show (⟨Real.exp B, Real.exp_nonneg _⟩ : ℝ≥0) ≤
      ⟨Real.exp C, Real.exp_nonneg _⟩ from Real.exp_le_exp.mpr hBC)
  · intro z
    exact (hcorr z).map (fun W => W.mono hBC)

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module NilpotentLieBCHGroup VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {τ K I : Type} [Fintype I] {s r N n degree : ℕ} [NeZero N]
  {b p q P Z : ℝ} {W : NativeDegreeRankFamily s (r + 1) (ZMod N) b}
  {out : Fin W.outputDim} {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
  (D : R.CommonData P) (t : ℕ)
  (A : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s n)
  (T : A.DegreeRankStructure (r + 1))
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : A.UnitVerticalObservable (T.realSubgroup s (r + 1)) I Z)
  (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
  (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
  (u c : Fin t → ℝ) (h₀ : ZMod N) (h : τ → ZMod N)
  (a v : τ → A.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (f : τ → K → ZMod N → ℂ)

def HasCoveredInducedCorrelationFamily (B : ℝ) : Prop :=
  ∃ Λ : Subgroup A.filtration.Group, Λ ≤ A.lattice ∧
    ∃ (m : ℕ) (hm : 0 < m)
      (hin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates A.basis Λ)
      (hout : bchSubgroupCoordinates A.basis Λ ⊆ denominatorGrid m),
      let A₀ := A.withLattice Λ m hm hin hout
      let T₀ := T.withLattice Λ m hm hin hout
      T₀.ComplexityLE B ∧
      ∃ e : ℕ, e ≤ n ∧ ∃ Q : RationalFilteredNilmanifold D.DependentQuotient s e,
        ∃ S : Q.DegreeRankStructure (r + 1),
          S.filtration = D.dependentQuotientFiltration ∧ S.ComplexityLE B ∧
          ∃ hφ : A₀.lattice ≤ Q.lattice.comap (mapOfSteps
            (hL := A₀.filtration.lowerCentralSeries_eq_bot)
            (hM := Q.filtration.lowerCentralSeries_eq_bot) D.dependentQuotientMap),
            ∃ V₀ : A₀.UnitVerticalObservable (T₀.realSubgroup s (r + 1)) I B,
              V₀.frequency = V.frequency ∧
              (∀ i z, V₀.observable i (QuotientGroup.mk z) = V.observable i (QuotientGroup.mk z)) ∧
              (letI := moduleTopology ℝ (ℝ ⊗[ℚ] D.DependentQuotient)
               letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.DependentQuotient) :=
                 IsModuleTopology.isTopologicalAddGroup ℝ _
               letI := realification_moduleTopology_t2 Q.basis
               ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ Real.exp B ∧
                 ∃ U : Q.UnitVerticalObservable (S.realSubgroup s (r + 1)) (Fin k) B,
                   D.HasCommonInducedCorrelationFamily (degree := degree)
                     t A₀ Q V₀ U hφ x y u c h₀ h a v f B ∧
                   A₀.HasLowerRankOrbitFamily T₀ (fun _ : Unit => 1)
                     (fun z ij w => mapDifferenceObservable V₀ U D.dependentQuotientMap hφ ij
                       (QuotientGroup.mk (A₀.filtration.realification.polynomialOrbitEval
                         (fun _ : Unit => 1) w (a z)))) B)

theorem exists_covered_induced_correlation_family (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {τ K I : Type} [Fintype I]
      {r N n degree : ℕ} [NeZero N] {b p q P Q₀ Z : ℝ}
      {W : NativeDegreeRankFamily s (r + 1) (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
      (D : R.CommonData P) (J : D.CoefficientBases Q₀) (t : ℕ)
      (A : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s n)
      (T : A.DegreeRankStructure (r + 1))
      [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
      [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
      (V : A.UnitVerticalObservable (T.realSubgroup s (r + 1)) I Z),
      T.filtration = D.coefficientFreeFiltration →
      V.frequency = J.freeFrequency D →
      0 ≤ Z → T.ComplexityLE Z → (t : ℝ) ≤ Z →
      (∀ i j, rationalLogHeight (A.basis.repr (D.coefficientFreeGenerator i) j) ≤ Z) →
      (Fintype.card I : ℝ) ≤ Real.exp Z →
      ∀ (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
        (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
        (u c : Fin t → ℝ) (h₀ : ZMod N) (h : τ → ZMod N)
        (a v : τ → A.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)),
        (∀ z i, |affineCyclicTorusLocalLift u c h₀ (h z) i| ≤ 1 / 4) →
        (∀ z, (a z).log = positiveUnivariate (fun j => (x j).val +
          ∑ i, affineCyclicTorusLocalLift u c h₀ (h z) i • (y j i).val)) →
        (∀ z, A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (a z) = 1) →
        ∀ f : τ → K → ZMod N → ℂ,
          (∀ z, Nonempty (NativeVectorCorrelation degree N Z (fun ij : K × I => fun w =>
            f z ij.1 w * star (V.observable ij.2 (QuotientGroup.mk
              (A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                (fun _ => (w.val : ℤ)) (v z))))))) →
          D.HasCoveredInducedCorrelationFamily (degree := degree)
            t A T V x y u c h₀ h a v f ((Z + C) ^ C) := by
  obtain ⟨a₀, _, hcover⟩ := exists_covered_dependentQuotient_comparison s
  obtain ⟨b₀, _, hinduce⟩ := exists_common_induced_correlation_family s s hs
  let Y₀ : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C a₀) ^ a₀
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Y₀ + (Y₀ + Polynomial.C b₀) ^ b₀)
  refine ⟨C, hC, ?_⟩
  intro τ K I _ r N n degree _ b p q P Q₀ Z W out H R D J t A T _ _ _ _ V
    hTF hV hZ hT ht hgen hI x y u c h₀ h a v hsmall ha ha0 f hcorr
  let B := (Z + a₀) ^ a₀
  let Y := Z + B
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hY : 0 ≤ Y := add_nonneg hZ hB
  have hZY : Z ≤ Y := le_add_of_nonneg_right hB
  have hBY : B ≤ Y := le_add_of_nonneg_left hZ
  have htotal : Y + (Y + b₀) ^ b₀ ≤ (Z + C) ^ C := by
    simpa [Y₀, Y, B, Polynomial.eval₂_pow] using hbudget Z hZ
  have hYC : Y ≤ (Z + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans htotal
  have hBC : B ≤ (Z + C) ^ C := hBY.trans hYC
  have hindC : (Y + b₀) ^ b₀ ≤ (Z + C) ^ C := (le_add_of_nonneg_left hY).trans htotal
  obtain ⟨e, he, Q, S, hSF, hS, _, _, hproj, Λ, hΛ, _, _, _, _,
    m, hm, hin, hout, hT₀, hφ, V₀, hVfreq, _, hVobs, hcoeff⟩ :=
    hcover D J A T V hTF hZ hT hgen hV 1 (by decide) (by simpa using Real.one_le_exp hZ)
  let A₀ := A.withLattice Λ m hm hin hout
  let T₀ := T.withLattice Λ m hm hin hout
  refine ⟨Λ, hΛ, m, hm, hin, hout, hT₀.mono T₀ hBC, e, he, Q, S, hSF,
    hS.mono S hBC, hφ, V₀.mono hBC, hVfreq, hVobs, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] D.DependentQuotient)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.DependentQuotient) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q.basis
  obtain ⟨k, hk, hkB, U, _, _, hcomparison⟩ := hcoeff
  refine ⟨k, hk, hkB.trans (Real.exp_le_exp.mpr hBC), U.mono hBC, ?_, ?_⟩
  · have hFA : D.coefficientFreeFiltration.associatedDegree = A₀.filtration := by
      rw [← hTF]
      exact T.associated
    have hcorrY (z : τ) : Nonempty (NativeVectorCorrelation degree N Y
        (fun ij : K × I => fun w => f z ij.1 w *
          star ((V₀.mono hBY).observable ij.2 (QuotientGroup.mk
            (A₀.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
              (fun _ => (w.val : ℤ)) (v z)))))) := by
      obtain ⟨Bz⟩ := hcorr z
      have hvalue (i : I) (w : ZMod N) :
          (V₀.mono hBY).observable i (QuotientGroup.mk
            (A₀.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
              (fun _ => (w.val : ℤ)) (v z))) =
          V.observable i (QuotientGroup.mk
            (A.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
              (fun _ => (w.val : ℤ)) (v z))) := hVobs i _
      simpa only [hvalue] using
        (show Nonempty (NativeVectorCorrelation degree N Y _) from ⟨Bz.mono hZY⟩)
    have hfamily := hinduce D t A₀ hFA Q (V₀.mono hBY) (U.mono hBY) hφ
      hY (hT₀.1.mono A₀ hBY) (hS.1.mono Q hBY) (ht.trans hZY)
      (fun i j => (hgen i j).trans hZY) (fun i j => (hproj i j).trans hBY)
      (hI.trans (Real.exp_le_exp.mpr hZY))
      (by simpa only [Fintype.card_fin] using hkB.trans (Real.exp_le_exp.mpr hBY))
      x y u c h₀ h a v hsmall ha f hcorrY
    exact HasCommonInducedCorrelationFamily.mono D t A₀ Q (V₀.mono hBY) (U.mono hBY)
      hφ x y u c h₀ h a v f hfamily hindC
  · apply ((hcomparison Unit (fun _ => 1)).mono hBC).realizeFamily
    intro z
    exact ⟨a z, ha0 z, fun _ _ => rfl⟩

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.QuadraticFrequencyCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem finiteFourierCoeff_convolution (f g : G → ℂ) (χ : AddChar G ℂ) :
    finiteFourierCoeff (finiteConvolution f g) χ = finiteFourierCoeff f χ * finiteFourierCoeff g χ := by
  calc
    _ = 𝔼 x, f x * finiteFourierCoeff (fun y => g (y - x)) χ := by
      simp only [finiteFourierCoeff, finiteConvolution, Finset.expect_mul, Finset.mul_expect]
      rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      intro x _
      apply Finset.expect_congr rfl
      intro y _
      ring
    _ = 𝔼 x, f x * (star (χ x) * finiteFourierCoeff g χ) := by
      simp_rw [finiteFourierCoeff_translate]
    _ = _ := by
      change (𝔼 x, f x * (star (χ x) * finiteFourierCoeff g χ)) =
        (𝔼 x, f x * star (χ x)) * finiteFourierCoeff g χ
      rw [Finset.expect_mul]
      apply Finset.expect_congr rfl
      intro x _
      ring

theorem finiteFourierCoeff_reflected_conjugate (f : G → ℂ) (χ : AddChar G ℂ) :
    finiteFourierCoeff (fun x => star (f (-x))) χ = star (finiteFourierCoeff f χ) := by
  rw [finiteFourierCoeff, star_finiteFourierCoeff]
  apply Fintype.expect_equiv (Equiv.neg G)
  intro x
  simp only [Equiv.neg_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
  rfl

theorem gowersNorm_two_fourier (f : G → ℂ) :
    gowersNorm 2 f ^ 4 = ∑ χ : AddChar G ℂ, ‖finiteFourierCoeff f χ‖ ^ 4 := by
  let C := finiteConvolution f (fun x => star (f (-x)))
  calc
    _ = 𝔼 h, ‖𝔼 x, multiplicativeDerivative f h x‖ ^ 2 := by
      simpa only [gowersNorm_one, Nat.zero_add, show 2 ^ 2 = 4 by norm_num,
        show 2 ^ 1 = 2 by norm_num] using gowersNorm_derivative 0 f
    _ = 𝔼 h, ‖C h‖ ^ 2 := by
      apply Fintype.expect_equiv (Equiv.neg G)
      intro h
      simp only [C, finiteConvolution, Equiv.neg_apply, neg_sub,
        sub_neg_eq_add, multiplicativeDerivative]
    _ = ∑ χ : AddChar G ℂ, ‖finiteFourierCoeff C χ‖ ^ 2 := (finiteFourier_parseval C).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro χ _
      simp only [C, finiteFourierCoeff_convolution, finiteFourierCoeff_reflected_conjugate,
        norm_mul, norm_star]
      ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem cross_correlation_fourier_energy (f g : G → ℂ) :
    (𝔼 h, ‖𝔼 x, f x * star (g (x + h))‖ ^ 2) =
      ∑ χ : AddChar G ℂ, ‖finiteFourierCoeff f χ‖ ^ 2 * ‖finiteFourierCoeff g χ‖ ^ 2 := by
  let C := finiteConvolution f (fun x => star (g (-x)))
  calc
    _ = 𝔼 h, ‖C h‖ ^ 2 := by
      apply Fintype.expect_equiv (Equiv.neg G)
      intro h
      simp only [C, finiteConvolution, Equiv.neg_apply, neg_sub, sub_neg_eq_add]
    _ = ∑ χ : AddChar G ℂ, ‖finiteFourierCoeff C χ‖ ^ 2 := (finiteFourier_parseval C).symm
    _ = _ := by
      simp only [C, finiteFourierCoeff_convolution, finiteFourierCoeff_reflected_conjugate,
        norm_mul, norm_star, mul_pow]

theorem exists_large_fourier_of_mean_cross_correlation (f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ χ : AddChar G ℂ, (𝔼 h, ‖𝔼 x, f x * star (g (x + h))‖) ≤ ‖finiteFourierCoeff g χ‖ := by
  classical
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun χ : AddChar G ℂ => ‖finiteFourierCoeff g χ‖) Finset.univ_nonempty
  have hmass : (∑ ψ : AddChar G ℂ, ‖finiteFourierCoeff f ψ‖ ^ 2) ≤ 1 := by
    rw [finiteFourier_parseval]
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
  have henergy : (𝔼 h, ‖𝔼 x, f x * star (g (x + h))‖ ^ 2) ≤ ‖finiteFourierCoeff g χ‖ ^ 2 := by
    rw [cross_correlation_fourier_energy]
    calc
      _ ≤ ∑ ψ : AddChar G ℂ, ‖finiteFourierCoeff f ψ‖ ^ 2 * ‖finiteFourierCoeff g χ‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro ψ _
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hmax ψ (Finset.mem_univ ψ)) 2) (sq_nonneg _)
      _ = (∑ ψ : AddChar G ℂ, ‖finiteFourierCoeff f ψ‖ ^ 2) * ‖finiteFourierCoeff g χ‖ ^ 2 :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ ‖finiteFourierCoeff g χ‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hmass
  refine ⟨χ, (sq_le_sq₀ (Finset.expect_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg _)).mp ?_⟩
  exact (expect_square_le (fun h => ‖𝔼 x, f x * star (g (x + h))‖)).trans henergy

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_large_fourier_of_gowers_two {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ χ : AddChar G ℂ, gowersNorm 2 f ^ 2 ≤ ‖finiteFourierCoeff f χ‖ := by
  classical
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun χ : AddChar G ℂ => ‖finiteFourierCoeff f χ‖) Finset.univ_nonempty
  have hmass : (∑ ψ : AddChar G ℂ, ‖finiteFourierCoeff f ψ‖ ^ 2) ≤ 1 := by
    rw [finiteFourier_parseval]
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg (f x)) (hf x) 2
  have hfourth : gowersNorm 2 f ^ 4 ≤ ‖finiteFourierCoeff f χ‖ ^ 2 := by
    rw [gowersNorm_two_fourier]
    calc
      _ ≤ ∑ ψ : AddChar G ℂ, ‖finiteFourierCoeff f χ‖ ^ 2 * ‖finiteFourierCoeff f ψ‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro ψ _
        have h := pow_le_pow_left₀ (norm_nonneg (finiteFourierCoeff f ψ))
          (hmax ψ (Finset.mem_univ ψ)) 2
        nlinarith [sq_nonneg (‖finiteFourierCoeff f ψ‖)]
      _ = ‖finiteFourierCoeff f χ‖ ^ 2 * ∑ ψ : AddChar G ℂ, ‖finiteFourierCoeff f ψ‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ ‖finiteFourierCoeff f χ‖ ^ 2 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hmass (sq_nonneg ‖finiteFourierCoeff f χ‖)
  refine ⟨χ, (sq_le_sq₀ (sq_nonneg (gowersNorm 2 f)) (norm_nonneg (finiteFourierCoeff f χ))).mp ?_⟩
  simpa only [← pow_mul, show 2 * 2 = 4 by norm_num] using hfourth

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem mean_derivative_fourier_fourth_le_gowers_three {G : Type*}
    [AddCommGroup G] [Fintype G] (f : G → ℂ) (χ : G → AddChar G ℂ) :
    (𝔼 k, ‖finiteFourierCoeff (multiplicativeDerivative f k) (χ k)‖) ^ 4 ≤
      gowersNorm 3 f ^ 8 := by
  classical
  let z (k : G) := ‖finiteFourierCoeff (multiplicativeDerivative f k) (χ k)‖
  have hp (x : ℝ) : (x ^ 2) ^ 2 = x ^ 4 := by ring
  have hJ : (𝔼 k, z k) ^ 4 ≤ 𝔼 k, z k ^ 4 := by
    rw [← hp]
    apply (pow_le_pow_left₀ (sq_nonneg _) (expect_square_le z) 2).trans
    calc
      _ ≤ 𝔼 k, (z k ^ 2) ^ 2 := expect_square_le (fun k => z k ^ 2)
      _ = 𝔼 k, z k ^ 4 := by
        apply Finset.expect_congr rfl
        intro k _
        ring
  have hpoint (k : G) : z k ^ 4 ≤ gowersNorm 2 (multiplicativeDerivative f k) ^ 4 := by
    rw [gowersNorm_two_fourier]
    exact Finset.single_le_sum (fun ψ _ => pow_nonneg (norm_nonneg _) 4) (Finset.mem_univ (χ k))
  apply hJ.trans
  calc
    _ ≤ 𝔼 k, gowersNorm 2 (multiplicativeDerivative f k) ^ 4 :=
      Finset.expect_le_expect (fun k _ => hpoint k)
    _ = gowersNorm 3 f ^ 8 := by simpa using (gowersNorm_derivative 1 f).symm

theorem exp_le_gowers_three_of_mean_derivative_fourier {G : Type*}
    [AddCommGroup G] [Fintype G] (f : G → ℂ) (χ : G → AddChar G ℂ) {p : ℝ}
    (hp : 0 ≤ p)
    (hcorr : Real.exp (-p) ≤ 𝔼 k, ‖finiteFourierCoeff (multiplicativeDerivative f k) (χ k)‖) :
    Real.exp (-p) ≤ gowersNorm 3 f := by
  have hexp : Real.exp (-p) ^ 8 ≤ Real.exp (-p) ^ 4 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have hpower := hexp.trans ((pow_le_pow_left₀ (Real.exp_nonneg _) hcorr 4).trans
    (mean_derivative_fourier_fourth_le_gowers_three f χ))
  exact (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (gowersNorm_nonneg 2 f) (by norm_num : (8 : ℕ) ≠ 0)).mp hpower

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem character_relation_of_quadruple_pos (χ : G → AddChar G ℂ) (a h k : G)
    (hpos : 0 < additiveQuadrupleCorrelation (fun h x => χ h x) a h k) :
    χ (h - a) + χ k = χ h + χ (k - a) := by
  let ψ := χ (h - a) + χ k - χ h - χ (k - a)
  let c := χ (h - a) a * star (χ (k - a) a)
  have hfactor (x : G) :
      star (χ h x) * χ (h - a) (x + a) * χ k x * star (χ (k - a) (x + a)) =
        c * ψ x := by
    simp only [ψ, c, AddChar.sub_apply, AddChar.add_apply, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj, Complex.star_def, map_mul]
    ring
  have hmean : (𝔼 x, star (χ h x) * χ (h - a) (x + a) * χ k x *
      star (χ (k - a) (x + a))) = c * (𝔼 x, ψ x) := by
    simp_rw [hfactor]
    exact (Finset.mul_expect _ _ _).symm
  have hψ : ψ = 0 := by
    by_contra hn
    have hz : (𝔼 x, ψ x) = 0 := AddChar.expect_eq_zero_iff_ne_zero.mpr hn
    change 0 < ‖𝔼 x, star (χ h x) * χ (h - a) (x + a) * χ k x *
      star (χ (k - a) (x + a))‖ at hpos
    rw [hmean, hz, mul_zero, norm_zero] at hpos
    exact (lt_irrefl 0) hpos
  apply sub_eq_zero.mp
  calc
    (χ (h - a) + χ k) - (χ h + χ (k - a)) = ψ := by dsimp [ψ]; abel
    _ = 0 := hψ

theorem exists_many_derivative_character_relations
    (f : G → ℂ) (H : Finset G) (χ : G → AddChar G ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hdense : α * Fintype.card G ≤ (H.card : ℝ))
    (hcorr : ∀ h ∈ H, δ ≤ ‖finiteFourierCoeff (multiplicativeDerivative f h) (χ h)‖) :
    ∃ Q : Finset (G × G × G), Q.Nonempty ∧
      (α * δ) ^ 4 / 2 * (Fintype.card G : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
      ∀ t ∈ Q, t.2.1 ∈ H ∧ t.2.1 - t.1 ∈ H ∧ t.2.2 ∈ H ∧ t.2.2 - t.1 ∈ H ∧
        χ (t.2.1 - t.1) + χ t.2.2 = χ t.2.1 + χ (t.2.2 - t.1) := by
  classical
  let g (h x : G) : ℂ := if h ∈ H then χ h x else 0
  have hg (h x : G) : ‖g h x‖ ≤ 1 := by
    dsimp [g]
    split_ifs
    · exact (AddChar.norm_apply _ _).le
    · simp
  have hzero (h : G) (hh : h ∉ H) (x : G) : g h x = 0 := by simp [g, hh]
  have hcorr' (h : G) (hh : h ∈ H) :
      δ ≤ ‖𝔼 x, multiplicativeDerivative f h x * star (g h x)‖ := by
    simpa only [g, ite_eq_left hh, finiteFourierCoeff] using hcorr h hh
  obtain ⟨Q, hQ, hcard, hrelations⟩ :=
    exists_many_correlated_additive_quadruples f g H hf hg hzero hα hδ hdense hcorr'
  refine ⟨Q, hQ, hcard, ?_⟩
  intro t ht
  obtain ⟨h₁, h₂, h₃, h₄, hlarge⟩ := hrelations t ht
  refine ⟨h₁, h₂, h₃, h₄, character_relation_of_quadruple_pos χ t.1 t.2.1 t.2.2 ?_⟩
  have heq : additiveQuadrupleCorrelation g t.1 t.2.1 t.2.2 =
      additiveQuadrupleCorrelation (fun h x => χ h x) t.1 t.2.1 t.2.2 := by
    simp only [additiveQuadrupleCorrelation, g, ite_eq_left h₁, ite_eq_left h₂, ite_eq_left h₃, ite_eq_left h₄]
  rw [heq] at hlarge
  exact lt_of_lt_of_le (by positivity) hlarge

theorem derivative_character_graph_energy [DecidableEq G]
    (f : G → ℂ) (H : Finset G) (χ : G → AddChar G ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hdense : α * Fintype.card G ≤ (H.card : ℝ))
    (hcorr : ∀ h ∈ H, δ ≤ ‖finiteFourierCoeff (multiplicativeDerivative f h) (χ h)‖) :
    (α * δ) ^ 4 / 2 * (Fintype.card G : ℝ) ^ 3 ≤
      (Finset.addEnergy (additiveGraph H χ) (additiveGraph H χ) : ℝ) := by
  classical
  obtain ⟨Q, _, hcard, hrelations⟩ :=
    exists_many_derivative_character_relations f H χ hf hα hδ hdense hcorr
  have henergy := graph_energy_of_few_quadruple_differences H Q χ {0}
    (fun t ht => let h := hrelations t ht; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    (by
      intro t ht
      simp only [Finset.mem_singleton]
      rw [(hrelations t ht).2.2.2.2]
      abel)
  have henergy' : Q.card ≤ Finset.addEnergy (additiveGraph H χ) (additiveGraph H χ) := by
    simpa only [Finset.card_singleton, one_mul] using henergy
  exact hcard.trans (by exact_mod_cast henergy')

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem exists_quadratic_frequency_graph {p : ℝ} (hp : 0 ≤ p)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hG : Real.exp (-p) ≤ gowersNorm 3 f) :
    ∃ H : Finset G, H.Nonempty ∧
      Real.exp (-(128 * (p + 1))) * Fintype.card G ≤ (H.card : ℝ) ∧
      ∃ χ : G → AddChar G ℂ,
        (∀ h ∈ H, Real.exp (-(128 * (p + 1))) ≤
          ‖finiteFourierCoeff (multiplicativeDerivative f h) (χ h)‖) ∧
        Real.exp (-(128 * (p + 1))) * (Fintype.card G : ℝ) ^ 3 ≤
          (Finset.addEnergy (additiveGraph H χ) (additiveGraph H χ) : ℝ) := by
  classical
  obtain ⟨H, hH, hdense, hderivative⟩ := exists_many_large_gowers_derivatives 1 f hf hp hG
  choose χ hχ using fun h =>
    exists_large_fourier_of_gowers_two (multiplicativeDerivative f h)
      (multiplicativeDerivative_norm_le_one f hf h)
  let d := derivativeInverseBudget 1 p
  have hd : d = 8 * p + 2 := by norm_num [d, derivativeInverseBudget]
  have hcorr (h : G) (hh : h ∈ H) : Real.exp (-(2 * d)) ≤
      ‖finiteFourierCoeff (multiplicativeDerivative f h) (χ h)‖ := by
    calc
      _ = Real.exp (-d) ^ 2 := by rw [pow_two, ← Real.exp_add]; congr 1; ring
      _ ≤ gowersNorm 2 (multiplicativeDerivative f h) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_nonneg _) (hderivative h hh) 2
      _ ≤ _ := hχ h
  have hdP : d ≤ 128 * (p + 1) := by rw [hd]; linarith
  have h2dP : 2 * d ≤ 128 * (p + 1) := by rw [hd]; linarith
  have henergy := derivative_character_graph_energy f H χ hf
    (Real.exp_pos (-d)) (Real.exp_pos (-(2 * d))) hdense hcorr
  have hthreshold : Real.exp (-(128 * (p + 1))) ≤
      (Real.exp (-d) * Real.exp (-(2 * d))) ^ 4 / 2 := by
    rw [derivative_quadruple_exp_threshold]
    calc
      _ ≤ Real.exp (-(12 * d) - 1) := Real.exp_le_exp.mpr (by rw [hd]; linarith)
      _ ≤ _ := exp_sub_one_le_half_exp _
  refine ⟨H, hH, ?_, χ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hdP))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg h2dP)).trans (hcorr h hh)
  · exact (mul_le_mul_of_nonneg_right hthreshold (by positivity)).trans henergy

theorem exists_quadratic_frequency_small_difference {p : ℝ} (hp : 0 ≤ p)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hG : Real.exp (-p) ≤ gowersNorm 3 f) :
    ∃ H : Finset G, H.Nonempty ∧
      Real.exp (-(1024 * (p + 1))) * Fintype.card G ≤ (H.card : ℝ) ∧
      ∃ χ : G → AddChar G ℂ,
        (∀ h ∈ H, Real.exp (-(1024 * (p + 1))) ≤
          ‖finiteFourierCoeff (multiplicativeDerivative f h) (χ h)‖) ∧
        ((additiveGraph H χ - additiveGraph H χ).card : ℝ) ≤
          Real.exp (1024 * (p + 1)) * H.card := by
  classical
  obtain ⟨H, hH, hdense, χ, hcorr, henergy⟩ := exists_quadratic_frequency_graph hp f hf hG
  let q := 128 * (p + 1)
  let P := 1024 * (p + 1)
  have hqP : q ≤ P := by dsimp [q, P]; linarith
  have henergy' : (Real.exp q)⁻¹ * (H.card : ℝ) ^ 3 ≤
      (Finset.addEnergy (additiveGraph H χ) (additiveGraph H χ) : ℝ) := by
    rw [← Real.exp_neg]
    apply le_trans _ henergy
    gcongr
    exact_mod_cast Finset.card_le_univ H
  obtain ⟨J, hJH, hJ, hsize, hdiff⟩ :=
    exists_large_graph_subset_small_difference H hH χ (Real.exp_pos q) henergy'
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hfour : (2 : ℝ) ^ 4 ≤ Real.exp 4 := by
    calc
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) htwo 4
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hfourteen : (2 : ℝ) ^ 14 ≤ Real.exp 14 := by
    calc
      _ ≤ Real.exp 1 ^ 14 := pow_le_pow_left₀ (by norm_num) htwo 14
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hnegfour : Real.exp (-4) ≤ ((2 : ℝ) ^ 4)⁻¹ := by
    simpa only [Real.exp_neg, one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 4) hfour
  have hsize' : Real.exp (-P) * Fintype.card G ≤ (J.card : ℝ) := by
    calc
      _ ≤ Real.exp (-(2 * q + 4)) * Fintype.card G :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by dsimp [q, P]; linarith)) (Nat.cast_nonneg _)
      _ = Real.exp (-4) * (Real.exp (-q) * (Real.exp (-q) * Fintype.card G)) := by
        rw [show -(2 * q + 4) = -4 + -q + -q by ring, Real.exp_add, Real.exp_add]
        ring
      _ ≤ ((2 : ℝ) ^ 4)⁻¹ * (Real.exp (-q) * (Real.exp (-q) * Fintype.card G)) :=
        mul_le_mul_of_nonneg_right hnegfour (by positivity)
      _ ≤ ((2 : ℝ) ^ 4)⁻¹ * (Real.exp (-q) * H.card) := by
        gcongr
      _ = ((2 : ℝ) ^ 4)⁻¹ * (Real.exp q)⁻¹ * H.card := by
        rw [Real.exp_neg]
        ring
      _ ≤ _ := hsize
  refine ⟨J, hJ, hsize', χ, ?_, ?_⟩
  · intro h hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hqP)).trans (hcorr h (hJH hh))
  · apply hdiff.trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      (2 : ℝ) ^ 14 * Real.exp q ^ 6 ≤ Real.exp 14 * Real.exp q ^ 6 := by gcongr
      _ = Real.exp (6 * q + 14) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp P := Real.exp_le_exp.mpr (by dsimp [q, P]; linarith)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_cyclic_interval_fourier_smoothing {N : ℕ} [NeZero N]
    (a : ZMod N) (L : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (v : ZMod N → ℂ) (c : AddChar (ZMod N) ℂ → ℂ),
      (∀ x, ‖v x‖ ≤ 1) ∧
      (𝔼 x, ‖finiteIndicator (cyclicInterval a L) x - v x‖) ≤ 2 * δ ∧
      (∑ χ, ‖c χ‖) ≤ 2 / δ ∧ ∀ x, v x = ∑ χ, c χ * χ x := by
  obtain ⟨K, hK, hKN, hsmall, hratio⟩ := exists_smoothing_scale (NeZero.pos N) hδ hδ1
  let I := cyclicInterval a L
  let B := cyclicInterval (0 : ZMod N) K
  have hB : B.Nonempty := cyclicInterval_nonempty 0 hK
  have hcard : B.card = K := cyclicInterval_card 0 hKN
  refine ⟨smoothedIndicator I B,
    (fun χ => finiteFourierCoeff (averagingKernel B) χ * finiteFourierCoeff (finiteIndicator I) χ),
    smoothedIndicator_norm_le_one I hB, ?_, ?_, ?_⟩
  · apply mean_indicator_smoothing_error I hB
    intro h hh
    obtain ⟨m, hm, he⟩ := Finset.mem_image.mp hh
    have hmK : m ≤ K - 1 := by have := Finset.mem_range.mp hm; omega
    have hmreal : (m : ℝ) ≤ δ * N := (Nat.cast_le.mpr hmK).trans hsmall
    have hmean := cyclicInterval_nat_shift_error a L m
    have hhcast : (m : ZMod N) = h := by simpa using he
    rw [hhcast] at hmean
    apply hmean.trans
    apply (div_le_iff₀ (by exact_mod_cast NeZero.pos N : (0 : ℝ) < N)).mpr
    nlinarith
  · have hmass := smoothedIndicator_fourier_mass hB I
    rw [ZMod.card, hcard] at hmass
    exact hmass.trans hratio
  · intro x
    rw [smoothedIndicator_eq_convolution]
    simpa only [finiteFourierCoeff_convolution] using
      (finiteFourier_inversion (finiteConvolution (averagingKernel B) (finiteIndicator I)) x).symm

end Erdos3

end

section

namespace Erdos3

open scoped Pointwise

theorem additiveGraph_difference_card_hom
    {G K L : Type*} [AddCommGroup G] [AddCommGroup K] [AddCommGroup L]
    [DecidableEq G] [DecidableEq K] [DecidableEq L]
    (H : Finset G) (b : G → K) (e : K →+ L) (he : Function.Injective e) :
    (additiveGraph H (fun h => e (b h)) - additiveGraph H (fun h => e (b h))).card =
      (additiveGraph H b - additiveGraph H b).card := by
  let F : G × K →+ G × L := {
    toFun := fun x => (x.1, e x.2)
    map_zero' := by simp
    map_add' := by intro x y; simp }
  have hF : Function.Injective F := by
    intro x y h
    exact Prod.ext (congrArg (fun z : G × L => z.1) h)
      (he (congrArg (fun z : G × L => z.2) h))
  have hgraph : additiveGraph H (fun h => e (b h)) = (additiveGraph H b).image F := by
    unfold additiveGraph
    rw [Finset.image_image]
    rfl
  rw [hgraph]
  apply FreimanModel.card_difference_image_of_freiman
  exact FreimanModel.isAddFreimanIso_of_injOn_iterated_sums F (additiveGraph H b) 2
    hF.injOn hF.injOn

theorem exists_quadratic_affine_frequency_coordinates
    {N : ℕ} [NeZero N] {p : ℝ} (hp : 0 ≤ p) (f : ZMod N → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hG : Real.exp (-p) ≤ gowersNorm 3 f) :
    let P := 1024 * (p + 1)
    ∃ H : Finset (ZMod N), H.Nonempty ∧
      Real.exp (-(P + properAffineRecoveryLogLoss P 1)) * N ≤ (H.card : ℝ) ∧
      ∃ (r : ℕ) (R : Fin r → ℕ) (η ξ : (Fin r → ℤ) →+ ZMod N) (h₀ ξ₀ : ZMod N),
        (r : ℝ) ≤ properAffineRankBound P 1 ∧
        Set.InjOn η (centeredIntegerBox R : Set _) ∧
        ∀ h ∈ H, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x ∧
          Real.exp (-P) ≤ ‖finiteFourierCoeff (multiplicativeDerivative f h)
            (AddChar.zmodAddEquiv (ξ₀ + ξ x))‖ := by
  intro P
  classical
  obtain ⟨H, hH, hdense, χ, hcorr, hsmall⟩ := exists_quadratic_frequency_small_difference hp f hf hG
  let e₀ : AddChar (ZMod N) ℂ ≃+ ZMod N := (AddChar.zmodAddEquiv (n := N)).symm
  let e : AddChar (ZMod N) ℂ →+ (Unit → ZMod N) := {
    toFun := fun c _ => e₀ c
    map_zero' := by ext; simp
    map_add' := by intro c d; ext; simp }
  have he : Function.Injective e := by
    intro c d h
    exact e₀.injective (congrFun h ())
  let b (h : ZMod N) := e (χ h)
  have hsmall' : ((additiveGraph H b - additiveGraph H b).card : ℝ) ≤ Real.exp P * H.card := by
    rw [additiveGraph_difference_card_hom H χ e he]
    exact hsmall
  obtain ⟨J, hJH, hJ, hJdense, r, R, Φ, base, hrank, hproper, hrepr⟩ :=
    exists_small_difference_graph_affine_coordinates N (fun _ : Unit => N) H hH b
      (by dsimp [P]; positivity) hsmall'
  let reduce := FreimanModel.variableIntegerGraphReduction N (fun _ : Unit => N)
  let η := (AddMonoidHom.fst (ZMod N) (Unit → ZMod N)).comp (reduce.comp Φ)
  let ξ : (Fin r → ℤ) →+ ZMod N := {
    toFun := fun x => (reduce (Φ x)).2 ()
    map_zero' := by simp
    map_add' := by intro x y; simp }
  have hdense' : Real.exp (-P) * N ≤ (H.card : ℝ) := by
    simpa only [ZMod.card] using hdense
  have hJdense' : Real.exp (-properAffineRecoveryLogLoss P 1) * H.card ≤ (J.card : ℝ) := by
    simpa only [Fintype.card_unique] using hJdense
  refine ⟨J, hJ, ?_, r, R, η, ξ, (reduce base).1, (reduce base).2 (), ?_, hproper, ?_⟩
  · calc
      _ = Real.exp (-properAffineRecoveryLogLoss P 1) * (Real.exp (-P) * N) := by
        rw [neg_add, Real.exp_add]
        ring
      _ ≤ Real.exp (-properAffineRecoveryLogLoss P 1) * H.card :=
        mul_le_mul_of_nonneg_left hdense' (Real.exp_nonneg _)
      _ ≤ _ := hJdense'
  · simpa only [Fintype.card_unique] using hrank
  · intro h hh
    obtain ⟨x, hx, heq⟩ := hrepr h hh
    have hred : (h, b h) = reduce base + reduce (Φ x) := by
      have h := congrArg reduce heq
      simpa only [reduce, FreimanModel.variableIntegerGraphReduction_lift, map_add] using h
    have hfreq : AddChar.zmodAddEquiv ((reduce base).2 () + ξ x) = χ h := by
      have hv : e₀ (χ h) = (reduce base).2 () + ξ x := congrArg (fun v => v.2 ()) hred
      rw [← hv]
      exact (AddChar.zmodAddEquiv (n := N)).apply_symm_apply _
    refine ⟨x, hx, congrArg Prod.fst hred, ?_⟩
    rw [hfreq]
    exact hcorr h (hJH hh)

theorem exists_quadratic_affine_frequency_coordinates_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ (r : ℕ) (R : Fin r → ℕ) (η ξ : (Fin r → ℤ) →+ ZMod N) (h₀ ξ₀ : ZMod N),
          (r : ℝ) ≤ (p + C) ^ C ∧ Set.InjOn η (centeredIntegerBox R : Set _) ∧
          ∀ h ∈ H, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x ∧
            Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff (multiplicativeDerivative f h)
              (AddChar.zmodAddEquiv (ξ₀ + ξ x))‖ := by
  obtain ⟨C, hC, hbudget⟩ := exists_quadratic_affine_budget
  refine ⟨C, hC, ?_⟩
  intro N _ p hp f hf hG
  obtain ⟨H, hH, hdense, r, R, η, ξ, h₀, ξ₀, hrank, hproper, hcorr⟩ :=
    exists_quadratic_affine_frequency_coordinates hp f hf hG
  obtain ⟨hcost, hrankCost, hcorrCost⟩ := hbudget p hp
  refine ⟨H, hH, ?_, r, R, η, ξ, h₀, ξ₀, hrank.trans hrankCost, hproper, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hcost))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    obtain ⟨x, hx, hshift, hlarge⟩ := hcorr h hh
    exact ⟨x, hx, hshift, (Real.exp_le_exp.mpr (neg_le_neg hcorrCost)).trans hlarge⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.QuadraticMarkedAffine
noncomputable section
namespace OAI

section

namespace Erdos3.QuadraticMarked

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

noncomputable def seedVector (a : ℝ) : ℝ ⊗[ℚ] Seed := a ⊗ₜ[ℚ] generators 0

theorem seedVector_mem (a : ℝ) :
    seedVector a ∈ (markedLieSpan generators weights marked 1 1 1).baseChange ℝ := by
  apply Submodule.tmul_mem_baseChange_of_mem
  simpa only [weights, marked, Bool.true_eq, ite_true] using
    markedLieSpan_leaf generators weights marked (0 : Fin 1)

noncomputable def affineCoefficient (t : ℕ) (a : ℝ) (b : Fin t → ℝ) :
    (markedPolynomialLayer (σ := Fin t) generators weights marked 1 0 1).baseChange ℝ :=
  ⟨realAffinePolynomial (seedVector a) (fun i => seedVector (b i)),
    realAffinePolynomial_mem_marked generators weights marked
      (Submodule.baseChange_mono ℝ
        (markedLieSpan_antitone generators weights marked le_rfl (by omega) le_rfl)
        (seedVector_mem a)) (fun i => seedVector_mem (b i))⟩

noncomputable def sourceLift (t : ℕ) (a : ℝ) (b : Fin t → ℝ) :
    ℝ ⊗[ℚ] markedShiftSubalgebra filtration generators weights marked t :=
  realMarkedPolynomialLift filtration generators weights marked weight_pos generator_mem t 1 0 1
    (affineCoefficient t a b)

noncomputable def projectedLift (t : ℕ) (a : ℝ) (b : Fin t → ℝ) : ℝ ⊗[ℚ] Algebra t :=
  (lieQuotientMap (markedShiftSecondIdeal filtration generators weights marked t)).toLinearMap.baseChange ℝ
    (sourceLift t a b)

theorem sourceLift_eval (t : ℕ) (a : ℝ) (b : Fin t → ℝ) (u : Fin t → ℚ) :
    (markedShiftEval filtration generators weights marked t u).baseChange ℝ (sourceLift t a b) =
      seedVector a + ∑ i, (u i : ℝ) • seedVector (b i) := by
  apply (realMarkedPolynomialLift_eval filtration generators weights marked weight_pos generator_mem
    t 1 0 1 (affineCoefficient t a b) u).trans
  simpa only [affineCoefficient, ← Rat.cast_smul_eq_qsmul ℝ] using
    realAffinePolynomial_eval (seedVector a) (fun i => seedVector (b i)) u

theorem projectedLift_mem (t : ℕ) (a : ℝ) (b : Fin t → ℝ) :
    projectedLift t a b ∈ (multidegree t).realification.layer (correlationInput 0 1) :=
  realMarkedPolynomialLift_quotient_mem filtration generators weights marked weight_pos generator_mem
    t 1 0 1 (affineCoefficient t a b)

theorem projectedLift_pure (t : ℕ) (a : ℝ) (b : Fin t → ℝ) :
    projectedLift t a b ∈
      (markedQuotientPolynomialAlgebra filtration generators weights marked t).toSubmodule.baseChange ℝ := by
  change projectedLift t a b ∈
    (LinearMap.ker (markedQuotientPhase filtration generators weights marked t).toLinearMap).baseChange ℝ
  rw [realification_ker, LinearMap.mem_ker]
  change (markedQuotientPhase filtration generators weights marked t).toLinearMap.baseChange ℝ
    ((lieQuotientMap (markedShiftSecondIdeal filtration generators weights marked t)).toLinearMap.baseChange ℝ
      (sourceLift t a b)) = 0
  rw [markedQuotientPhase_real_map]
  exact realMarkedPolynomialLift_phase filtration generators weights marked weight_pos generator_mem
    t 1 0 1 (by decide) (affineCoefficient t a b)

theorem projectedLift_phase (t m : ℕ) (a : ℝ) (b : Fin t → ℝ) :
    torusPhaseLinear (phase t m) (projectedLift t a b) = 0 :=
  normalizedMarkedPhase_real_pure filtration generators weights marked t m _
    (projectedLift_pure t a b)

noncomputable def seedCoordinate (η : RationalTorus.BottomQuotient 1 →ₗ[ℚ] ℚ) :
    (ℝ ⊗[ℚ] Seed) →ₗ[ℝ] ℝ :=
  (realifyFunctional η).comp ((lieQuotientMap (⊥ : LieIdeal ℚ Seed)).toLinearMap.baseChange ℝ)

theorem seedCoordinate_seedVector (η : RationalTorus.BottomQuotient 1 →ₗ[ℚ] ℚ)
    (hη : ∀ x : Seed, η (lieQuotientMap (⊥ : LieIdeal ℚ Seed) x) = x 0) (a : ℝ) :
    seedCoordinate η (seedVector a) = a := by
  have he : generators (0 : Fin 1) (0 : Fin 1) = 1 := by
    change (Pi.basisFun ℚ (Fin 1)) 0 0 = 1
    simp
  simp only [seedCoordinate, seedVector, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    realifyFunctional_tmul]
  change a * ((η (lieQuotientMap (⊥ : LieIdeal ℚ Seed) (generators 0))) : ℝ) = a
  rw [hη, he, Rat.cast_one, mul_one]

theorem sourceLift_shift_coordinate (η : RationalTorus.BottomQuotient 1 →ₗ[ℚ] ℚ)
    (hη : ∀ x : Seed, η (lieQuotientMap (⊥ : LieIdeal ℚ Seed) x) = x 0)
    (t : ℕ) (a : ℝ) (b u : Fin t → ℝ) :
    seedCoordinate η ((markedShiftEval filtration generators weights marked t 0).baseChange ℝ
      (realMarkedAffineShift filtration generators weights marked weight_pos generator_mem t u
        (sourceLift t a b))) = a + ∑ i, u i * b i := by
  rw [realMarkedAffineShift_eval_affine filtration generators weights marked weight_pos generator_mem
    t u (sourceLift t a b) (seedVector a) (fun i => seedVector (b i)) (sourceLift_eval t a b)]
  simp only [map_add, map_sum, map_smul, seedCoordinate_seedVector η hη, smul_eq_mul]

theorem shiftedLift_coordinate (η : RationalTorus.BottomQuotient 1 →ₗ[ℚ] ℚ)
    (hη : ∀ x : Seed, η (lieQuotientMap (⊥ : LieIdeal ℚ Seed) x) = x 0)
    (t : ℕ) (a : ℝ) (b u : Fin t → ℝ) :
    realifyFunctional η ((evaluation t).baseChange ℝ
      ((lieQuotientMap (markedShiftSecondIdeal filtration generators weights marked t)).toLinearMap.baseChange ℝ
        (realMarkedAffineShift filtration generators weights marked weight_pos generator_mem t u
          (sourceLift t a b)))) = a + ∑ i, u i * b i := by
  rw [evaluation, markedBaseEvaluation_real_map]
  exact sourceLift_shift_coordinate η hη t a b u

noncomputable def pureOrbit (t : ℕ) (a : ℝ) (b : Fin t → ℝ) :
    (multidegree t).realification.PolynomialOrbit :=
  (multidegree t).realification.polynomialOrbitOfLog
    (monomial (correlationExponent 0 1) (projectedLift t a b)) (by
      apply (multidegree t).realification.monomial_mem_adaptedSubmodule
      simpa only [correlationExponent_apply] using projectedLift_mem t a b)

theorem pureOrbit_eval (t : ℕ) (a : ℝ) (b : Fin t → ℝ) (h n : ℤ) :
    ((multidegree t).realification.polynomialOrbitEval (correlationInput h n) (pureOrbit t a b)).coord =
      (n : ℝ) • projectedLift t a b := by
  change eval (fun i => ((correlationInput h n i : ℤ) : ℚ))
    (monomial (correlationExponent 0 1) (projectedLift t a b)) = _
  rw [eval_correlation_monomial]
  change ((h : ℚ) ^ 0 * (n : ℚ) ^ 1) • projectedLift t a b = _
  rw [pow_zero, pow_one, one_mul]
  simpa only [Rat.cast_intCast] using
    (Rat.cast_smul_eq_qsmul ℝ (n : ℚ) (projectedLift t a b)).symm

theorem pureOrbit_phase (t m : ℕ) (a : ℝ) (b : Fin t → ℝ) (h n : ℤ) :
    torusPhaseLinear (phase t m)
      ((multidegree t).realification.polynomialOrbitEval (correlationInput h n) (pureOrbit t a b)).coord = 0 := by
  rw [pureOrbit_eval, map_smul, projectedLift_phase, smul_zero]

theorem pureOrbit_at_zero (t : ℕ) (a : ℝ) (b : Fin t → ℝ) (h : ℤ) :
    (multidegree t).realification.polynomialOrbitEval (correlationInput h 0) (pureOrbit t a b) = 1 := by
  apply NilpotentLieBCHGroup.ext
  rw [pureOrbit_eval]
  simp

end Erdos3.QuadraticMarked

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SharedFreeCommonProjection
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem dependent_le_refined_firstProjection
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (C D : Submodule R V) (K : Submodule R (Fin 4 → V)) :
    D ≤ (fourRefinedRelation C D K).map (LinearMap.proj 0) := by
  intro v hv
  refine ⟨fun _ : Fin 4 => v, fourBalancedDependent_le_refined C D K ?_, rfl⟩
  exact (mem_fourBalancedDependent D _).mpr ⟨fun _ => hv, by abel⟩

theorem realification_firstProjection
    {V : Type*} [AddCommGroup V] [Module ℚ V] (K : Submodule ℚ (Fin 4 → V)) :
    (K.map (LinearMap.proj 0)).baseChange ℝ =
      ((K.baseChange ℝ).map (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).toLinearMap).map
        (LinearMap.proj 0) := by
  rw [realification_map]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, (real_four_projection y 0).symm⟩
  · rintro ⟨v, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, real_four_projection y 0⟩

theorem real_four_projection_norm_le
    {V ι : Type*} [LieRing V] [LieAlgebra ℚ V] [Fintype ι]
    (b : Basis ι ℚ V) (x : ℝ ⊗[ℚ] (Fin 4 → V)) (k : Fin 4) :
    ‖(b.baseChange ℝ).equivFun ((LinearMap.proj k).baseChange ℝ x)‖ ≤
      ‖((Pi.basis (fun _ : Fin 4 => b)).baseChange ℝ).equivFun x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change |(b.baseChange ℝ).repr ((LinearMap.proj k).baseChange ℝ x) i| ≤ _
  rw [real_pi_projection_coordinates]
  exact norm_le_pi_norm (((Pi.basis (fun _ : Fin 4 => b)).baseChange ℝ).equivFun x) ⟨k, i⟩

theorem real_four_projection_grid
    {V ι : Type*} [LieRing V] [LieAlgebra ℚ V] [Fintype ι]
    (b : Basis ι ℚ V) (x : ℝ ⊗[ℚ] (Fin 4 → V)) (k : Fin 4) (l : ℕ)
    (hx : ((Pi.basis (fun _ : Fin 4 => b)).baseChange ℝ).equivFun x ∈ realDenominatorGrid l) :
    (b.baseChange ℝ).equivFun ((LinearMap.proj k).baseChange ℝ x) ∈ realDenominatorGrid l := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨fun i => z ⟨k, i⟩, funext fun i => ?_⟩
  exact (congrFun hz ⟨k, i⟩).trans (congrArg (fun a : ℝ => (l : ℝ) * a)
    (real_pi_projection_coordinates b x k i).symm)

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial CyclicCrootSisask
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure r) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  (F : FreeCoordinateFrame E.basis Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

include F

theorem exists_shared_free_common_projection
    (hs : 2 ≤ s) (hp' : 0 ≤ p') (hP' : 0 ≤ P') (hQP' : Q ≤ P') (hpp' : p' ≤ P')
    (ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (v : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hsplit : ∀ h, g h = ξ * v h)
    (hξ : ∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
      (D.commonFreeSpan d).baseChange ℝ)
    (hv : ∀ h (d : Fin s), coefficients (v h).log (Finsupp.single () (d.val + 1)) ∈
      (D.dependentFreeSpan d).baseChange ℝ)
    (hN : Real.exp ((P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s) ≤ (N : ℝ)) :
    let Λ := (P' + sharedFreeAffineConstant s) ^ sharedFreeAffineConstant s
    ∃ (m : Fin s → ℕ) (γ e q : Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra),
      ∀ d, 0 < m d ∧ (m d : ℝ) ≤ Real.exp Λ ∧
        γ d ∈ ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
          (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ ∧
        coefficients ξ.log (Finsupp.single () (d.val + 1)) = γ d + e d + q d ∧
        ‖(E.basis.baseChange ℝ).equivFun (e d)‖ ≤ Real.exp Λ / (N : ℝ) ^ (d.val + 1) ∧
        (E.basis.baseChange ℝ).equivFun (q d) ∈ realDenominatorGrid (m d) := by
  intro Λ
  classical
  let z := 8 * sharedRefinementInputBudget s P' + 1
  let A₀ := sharedFreeEquationInputBudget s Q P'
  have hQ : 0 ≤ Q := (Nat.cast_nonneg _).trans hT.1.1
  have hbudget := (sharedFreeAffineConstant_spec s).2 Q P' hQ hQP' hP' 0
    (by simpa only [Nat.cast_zero] using
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg s)) hP')
  have hcut := sharedFreeRecoveryThreshold_spec s hQ hP' N
    ((Real.exp_le_exp.mpr hbudget.1).trans hN)
  have hb := sharedFreeEquationInputBudget_bounds s hQ hP'
  have hA₀ : 0 ≤ A₀ := hb.1
  have hcoeff := sharedFreeRecoveryThreshold_coefficient_bounds s hQ hP'
  have hAΛ : A₀ ≤ Λ :=
    (le_power_budget hb.1 (by decide : 1 ≤ 4)).trans (hcoeff.1.trans hbudget.1)
  have hnum : Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z) ≤ Real.exp Λ := by
    have hfac : 1 ≤ 2 * Real.exp ((A₀ + 2) ^ 3) := by
      have h := Real.one_le_exp_iff.mpr (show 0 ≤ (A₀ + 2) ^ 3 by positivity)
      linarith
    calc
      _ ≤ 2 * (Real.exp ((A₀ + 2) ^ 3) *
          (Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z))) := by
        have h := mul_le_mul_of_nonneg_right hfac
          (show 0 ≤ Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z) by positivity)
        simpa only [one_mul, mul_assoc] using h
      _ ≤ _ := hcoeff.2.trans (Real.exp_le_exp.mpr hbudget.1)
  obtain ⟨D₁, _hsub, _hspaces, hcorr⟩ :=
    D.exists_controlled_shared_free_refinement E T hbQ hT F V g hg D'
      hs hp' hP' hQP' hpp' ξ v hsplit hξ hv hcut.1
  obtain ⟨t, ht⟩ := D₁.nonempty
  choose m hm hmb hcorr using hcorr
  have hdenom (d : Fin s) : (m d : ℝ) ≤ Real.exp Λ :=
    (hmb d).trans (Real.exp_le_exp.mpr (hb.2.2.2.trans hAΛ))
  let π := (LinearMap.proj (0 : Fin 4) :
    (Fin 4 → D.CoefficientFreeLieAlgebra) →ₗ[ℚ] D.CoefficientFreeLieAlgebra).baseChange ℝ
  have hcommon (d : Fin s) : ∃ γ e q : ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra,
      γ ∈ ((fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
        (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)).map (LinearMap.proj 0)).baseChange ℝ ∧
      coefficients ξ.log (Finsupp.single () (d.val + 1)) = γ + e + q ∧
      ‖(E.basis.baseChange ℝ).equivFun e‖ ≤ Real.exp Λ / (N : ℝ) ^ (d.val + 1) ∧
      (E.basis.baseChange ℝ).equivFun q ∈ realDenominatorGrid (m d) := by
    obtain ⟨A, S, hA, hS, hmem⟩ := hcorr d t ht
    let K := fourRefinedRelation (D.coefficientFreeSpan d) (D.dependentFreeSpan d)
      (D'.coefficientFourSpace ⟨d.val + 1, by omega⟩)
    let u := coefficients (v (rankQuadrupleParameters t 1)).log (Finsupp.single () (d.val + 1))
    let γ := coefficients ξ.log (Finsupp.single () (d.val + 1)) - π A - π S
    have hhead : π ((TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra)).symm
        (sharedLogCoefficientTuple E.filtration ξ v (Finsupp.single () (d.val + 1)) t)) =
          coefficients ξ.log (Finsupp.single () (d.val + 1)) + u := by
      dsimp only [π]
      rw [real_four_projection, LinearEquiv.apply_symm_apply]
      rfl
    have hproj : π ((TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => D.CoefficientFreeLieAlgebra)).symm
        (sharedLogCoefficientTuple E.filtration ξ v (Finsupp.single () (d.val + 1)) t) - A - S) ∈
          (K.map (LinearMap.proj 0)).baseChange ℝ := by
      rw [realification_map]
      exact ⟨_, hmem, rfl⟩
    rw [map_sub, map_sub, hhead] at hproj
    have hu : u ∈ (K.map (LinearMap.proj 0)).baseChange ℝ :=
      Submodule.baseChange_mono ℝ (dependent_le_refined_firstProjection _ _ _) (hv _ d)
    refine ⟨γ, π A, π S, ?_, ?_, ?_, ?_⟩
    · have h := ((K.map (LinearMap.proj 0)).baseChange ℝ).sub_mem hproj hu
      convert h using 1
      dsimp [γ]
      abel
    · dsimp [γ]
      abel
    · have hA' : ‖((Pi.basis (fun _ : Fin 4 => E.basis)).baseChange ℝ).equivFun A‖ ≤
          (Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z)) / (N : ℝ) ^ (d.val + 1) := by
        simpa only [monomialScale, Finsupp.prod_single_index, pow_zero] using hA
      exact (real_four_projection_norm_le E.basis A 0).trans
        (hA'.trans (div_le_div_of_nonneg_right hnum (by positivity)))
    · exact real_four_projection_grid E.basis S 0 (m d) hS
  choose γ e q hγ heq he hq using hcommon
  exact ⟨m, γ, e, q, fun d => ⟨hm d, hdenom d, hγ d, heq d, he d, hq d⟩⟩

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineRefinedCoefficients
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct BigOperators

theorem affine_refined_coefficient_mem {L ι : Type*} [AddCommGroup L] [Module ℚ L]
    [Fintype ι] {s : ℕ} (C D : Fin s → Submodule ℚ L)
    (K : Fin s → Submodule ℚ (Fin 4 → L))
    (G : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))
    (α : Fin s → ℝ ⊗[ℚ] L) (β : ι → Fin s → ℝ ⊗[ℚ] L) (x : ι → ℝ)
    (hG : ∀ d : Fin s, coefficients G (Finsupp.single () (d.val + 1)) ∈
      ((fourRefinedRelation (C d) (D d) (K d)).map (LinearMap.proj 0)).baseChange ℝ)
    (hα : ∀ d, α d ∈ (D d).baseChange ℝ)
    (hβ : ∀ j d, β j d ∈ (D d).baseChange ℝ) (d : Fin s) :
    coefficients (G + positiveUnivariate (fun d => α d + ∑ j, x j • β j d))
        (Finsupp.single () (d.val + 1)) ∈
      ((fourRefinedRelation (C d) (D d) (K d)).map (LinearMap.proj 0)).baseChange ℝ := by
  rw [map_add, Finsupp.add_apply, positiveUnivariate_coefficient]
  apply Submodule.add_mem _ (hG d)
  apply Submodule.baseChange_mono ℝ (dependent_le_refined_firstProjection (C d) (D d) (K d))
  exact Submodule.add_mem _ (hα d)
    (Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hβ j d)))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ContainedSupportedProgressionReference
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped Classical BigOperators

private theorem fiberLaw_weight_pos_of_pos {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FiniteProbabilityWeights X) (f : X → Y) (x : X) (hx : 0 < p.weight x) :
    0 < (p.fiberLaw f).weight (f x) := by
  change 0 < ∑ y, p.weight y * (if f y = f x then (1 : ℝ) else 0)
  apply Finset.sum_pos'
  · intro y _
    exact mul_nonneg (p.nonneg y) (by split_ifs <;> norm_num)
  · exact ⟨x, Finset.mem_univ _, by simpa using hx⟩

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)] (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
variable (hL : ∀ j, 0 < L j) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
variable (q : ℕ) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B h H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
local notation "law" => containedSupportedProgressionLaw B h L H step c hL hH hsubset q r hcell

theorem containedSupportedProgressionLaw_restrict_weight_pos
    (y : PrincipalIntegerTuples B h α L) (hy : 0 < (law).weight y) (P : D → Prop) :
    0 < (containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell P).weight
      (principalAxisRestrict P y) := by
  rw [← containedSupportedProgressionAxisLaw_fiberLaw B h L H step c hL hH hsubset q r hcell P]
  exact fiberLaw_weight_pos_of_pos (law) (principalAxisRestrict P) y hy

theorem containedSupportedProgressionLaw_cube_support
    (y : PrincipalIntegerTuples B h α L) (hy : (law).weight y ≠ 0)
    (j : PrincipalTupleIndex B h) : IntegerScalarCube (L j) (fun a => (y j a : ℤ)) := by
  apply FiniteProbabilityWeights.fiberLaw_support _
    (containedProgressionTupleMap B h L H step c hL hsubset)
    (fun y => IntegerScalarCube (L j) (fun a => (y j a : ℤ))) _ y hy
  intro z _
  exact containedProgressionCubeMap_cube α _ _ _ _ _ _ (z j)

theorem exists_containedSupportedProgressionReference :
    ∃ y₀ : PrincipalIntegerTuples B h α L,
      0 < (law).weight y₀ ∧
      (∀ j, IntegerScalarCube (L j) (fun a => (y₀ j a : ℤ))) ∧
      (∀ P : D → Prop,
        0 < (containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell P).weight
          (principalAxisRestrict P y₀)) ∧
      (∀ y, (law).weight y ≠ 0 → principalResidueLabel q y = principalResidueLabel q y₀) := by
  obtain ⟨y₀, hy₀⟩ := (law).exists_weight_pos
  refine ⟨y₀, hy₀, ?_, ?_, ?_⟩
  · exact containedSupportedProgressionLaw_cube_support B h L H step c hL hH hsubset q r hcell y₀ hy₀.ne'
  · exact containedSupportedProgressionLaw_restrict_weight_pos B h L H step c hL hH hsubset q r hcell y₀ hy₀
  · intro y hy
    exact containedSupportedProgressionLaw_residue_eq B h L H step c hL hH hsubset q r hcell y y₀ hy hy₀.ne'

end Erdos3

end

end OAI
end

