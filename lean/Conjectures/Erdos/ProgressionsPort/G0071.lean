import Conjectures.Erdos.ProgressionsPort.G0062
import Conjectures.Erdos.ProgressionsPort.G0065
import Conjectures.Erdos.ProgressionsPort.G0068

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.RealPolarizedPolynomialOrbit
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℚ V]

noncomputable def squarefreePolynomialLift (f : SquarefreeIndex ι → V) : VectorPolynomial ι ℚ V :=
  ∑ a, monomial a.val (f a)

theorem squarefreePolynomialLift_coefficient (f : SquarefreeIndex ι → V) (a : SquarefreeIndex ι) :
    coefficients (squarefreePolynomialLift f) a.val = f a := by
  classical
  simp only [squarefreePolynomialLift, map_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single a]
  · simp only [coefficients_monomial, Finsupp.single_eq_same]
  · intro b _ hb
    rw [coefficients_monomial]
    exact Finsupp.single_eq_of_ne (fun h => hb (Subtype.ext h.symm))
  · simp

theorem squarefreePolynomialLift_coefficient_nonsquarefree (f : SquarefreeIndex ι → V)
    (a : ι →₀ ℕ) (ha : ¬SquarefreeExponent a) : coefficients (squarefreePolynomialLift f) a = 0 := by
  classical
  simp only [squarefreePolynomialLift, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro b _
  rw [coefficients_monomial]
  apply Finsupp.single_eq_of_ne
  intro h
  apply ha
  rw [h]
  exact b.property

theorem squarefreePolynomialLift_eval (f : SquarefreeIndex ι → V) (x : ι → ℚ) :
    eval x (squarefreePolynomialLift f) = ∑ a, (a.val.prod fun i n => x i ^ n) • f a := by
  simp only [squarefreePolynomialLift, map_sum, eval_monomial]

end Erdos3

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def polarizedLog (p : F.adaptedLieSubalgebra) :
    VectorPolynomial ι ℚ (F.SquarefreeAlgebra π) :=
  squarefreePolynomialLift (F.polarizedCoefficient π p)

theorem polarizedLog_coefficient (p : F.adaptedLieSubalgebra) (a : SquarefreeIndex ι) :
    coefficients (F.polarizedLog π p) a.val = F.polarizedCoefficient π p a :=
  squarefreePolynomialLift_coefficient _ a

theorem polarizedLog_coefficient_nonsquarefree (p : F.adaptedLieSubalgebra)
    (a : ι →₀ ℕ) (ha : ¬SquarefreeExponent a) :
    coefficients (F.polarizedLog π p) a = 0 :=
  squarefreePolynomialLift_coefficient_nonsquarefree _ a ha

theorem polarizedLog_adapted (p : F.adaptedLieSubalgebra) :
    (F.squarefreeMultidegreeFiltration π).Adapted (F.polarizedLog π p) := by
  intro a
  by_cases ha : SquarefreeExponent a
  · rw [F.polarizedLog_coefficient π p ⟨a, ha⟩]
    exact F.polarizedCoefficient_mem π p ⟨a, ha⟩
  · rw [F.polarizedLog_coefficient_nonsquarefree π p a ha]
    exact Submodule.zero_mem _

theorem polarizedLog_eval (p : F.adaptedLieSubalgebra) (x : ι → ℚ) :
    eval x (F.polarizedLog π p) =
      ∑ a, (a.val.prod fun i n => x i ^ n) • F.polarizedCoefficient π p a :=
  squarefreePolynomialLift_eval _ x

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem polarizedLog_constant (p : F.adaptedLieSubalgebra) :
    coefficients (F.polarizedLog π p) 0 = 0 := by
  let a : SquarefreeIndex ι := ⟨0, fun _ => Nat.zero_le 1⟩
  exact (F.polarizedLog_coefficient π p a).trans (F.polarizedCoefficient_zero π p a rfl)

theorem polarizedLog_eval_zero (p : F.adaptedLieSubalgebra) :
    eval (fun _ => 0) (F.polarizedLog π p) = 0 := by
  rw [eval_zero_eq_coefficient, F.polarizedLog_constant]

noncomputable def polarizedOrbit (p : F.adaptedLieSubalgebra) :
    (F.squarefreeMultidegreeFiltration π).PolynomialOrbit :=
  (F.squarefreeMultidegreeFiltration π).polynomialOrbitOfLog
    (F.polarizedLog π p) (F.polarizedLog_adapted π p)

theorem polarizedOrbit_eval_coord (p : F.adaptedLieSubalgebra) (x : ι → ℤ) :
    ((F.squarefreeMultidegreeFiltration π).polynomialOrbitEval x
      (F.polarizedOrbit π p)).coord = eval (fun i => (x i : ℚ)) (F.polarizedLog π p) := rfl

theorem polarizedOrbit_eval_zero (p : F.adaptedLieSubalgebra) :
    (F.squarefreeMultidegreeFiltration π).polynomialOrbitEval 0
      (F.polarizedOrbit π p) = 1 := by
  apply NilpotentLieBCHGroup.ext
  exact F.polarizedLog_eval_zero π p

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped TensorProduct BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def realPolarizedLog (p : F.realification.adaptedLieSubalgebra) :
    VectorPolynomial ι ℚ (ℝ ⊗[ℚ] F.SquarefreeAlgebra π) :=
  squarefreePolynomialLift (F.realPolarizedCoefficient π p)

theorem realPolarizedLog_coefficient (p : F.realification.adaptedLieSubalgebra)
    (a : SquarefreeIndex ι) :
    coefficients (F.realPolarizedLog π p) a.val = F.realPolarizedCoefficient π p a :=
  squarefreePolynomialLift_coefficient _ a

theorem realPolarizedLog_coefficient_nonsquarefree (p : F.realification.adaptedLieSubalgebra)
    (a : ι →₀ ℕ) (ha : ¬SquarefreeExponent a) :
    coefficients (F.realPolarizedLog π p) a = 0 :=
  squarefreePolynomialLift_coefficient_nonsquarefree _ a ha

theorem realPolarizedLog_adapted (p : F.realification.adaptedLieSubalgebra) :
    (F.squarefreeMultidegreeFiltration π).realification.Adapted (F.realPolarizedLog π p) := by
  intro a
  by_cases ha : SquarefreeExponent a
  · rw [F.realPolarizedLog_coefficient π p ⟨a, ha⟩]
    exact F.realPolarizedCoefficient_mem π p ⟨a, ha⟩
  · rw [F.realPolarizedLog_coefficient_nonsquarefree π p a ha]
    exact Submodule.zero_mem _

theorem realPolarizedLog_eval (p : F.realification.adaptedLieSubalgebra) (x : ι → ℚ) :
    eval x (F.realPolarizedLog π p) =
      ∑ a, (a.val.prod fun i n => x i ^ n) • F.realPolarizedCoefficient π p a :=
  squarefreePolynomialLift_eval _ x

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem realPolarizedLog_constant (p : F.realification.adaptedLieSubalgebra) :
    coefficients (F.realPolarizedLog π p) 0 = 0 := by
  let a : SquarefreeIndex ι := ⟨0, fun _ => Nat.zero_le 1⟩
  exact (F.realPolarizedLog_coefficient π p a).trans (F.realPolarizedCoefficient_zero π p a rfl)

theorem realPolarizedLog_eval_zero (p : F.realification.adaptedLieSubalgebra) :
    eval (fun _ => 0) (F.realPolarizedLog π p) = 0 := by
  rw [eval_zero_eq_coefficient, F.realPolarizedLog_constant]

noncomputable def realPolarizedOrbit (p : F.realification.adaptedLieSubalgebra) :
    (F.squarefreeMultidegreeFiltration π).realification.PolynomialOrbit :=
  (F.squarefreeMultidegreeFiltration π).realification.polynomialOrbitOfLog
    (F.realPolarizedLog π p) (F.realPolarizedLog_adapted π p)

theorem realPolarizedOrbit_eval_coord (p : F.realification.adaptedLieSubalgebra) (x : ι → ℤ) :
    ((F.squarefreeMultidegreeFiltration π).realification.polynomialOrbitEval x
      (F.realPolarizedOrbit π p)).coord = eval (fun i => (x i : ℚ)) (F.realPolarizedLog π p) := rfl

theorem realPolarizedOrbit_eval_zero (p : F.realification.adaptedLieSubalgebra) :
    (F.squarefreeMultidegreeFiltration π).realification.polynomialOrbitEval 0
      (F.realPolarizedOrbit π p) = 1 := by
  apply NilpotentLieBCHGroup.ext
  exact F.realPolarizedLog_eval_zero π p

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RealPolarizedCoefficientCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem realPolarizedCoefficient_self (p : F.realification.adaptedLieSubalgebra)
    (a : SquarefreeIndex ι) (ha : a.val ≠ 0) :
    realSquarefreePolynomialEquiv (F.realSquarefreeInclusion π (F.realPolarizedCoefficient π p a)) a =
      (multidegreeFactorial (blockDegree π a.val) : ℚ) •
        coefficients p.val (blockExponent π a.val) := by
  rw [F.realPolarizedCoefficient_inclusion π p a ha, map_rat_smul, Pi.smul_apply,
    realSquarefreeMonomial_self]

theorem realPolarizedCoefficient_ne (p : F.realification.adaptedLieSubalgebra)
    (a c : SquarefreeIndex ι) (hac : a ≠ c) :
    realSquarefreePolynomialEquiv (F.realSquarefreeInclusion π (F.realPolarizedCoefficient π p a)) c = 0 := by
  by_cases ha : a.val = 0
  · rw [F.realPolarizedCoefficient_zero π p a ha, map_zero, map_zero, Pi.zero_apply]
  · rw [F.realPolarizedCoefficient_inclusion π p a ha, map_rat_smul, Pi.smul_apply,
      realSquarefreeMonomial_ne a c hac, smul_zero]

theorem realPolarizedLog_eval_coefficient (p : F.realification.adaptedLieSubalgebra)
    (x : ι → ℚ) (c : SquarefreeIndex ι) :
    realSquarefreePolynomialEquiv (F.realSquarefreeInclusion π (eval x (F.realPolarizedLog π p))) c =
      (c.val.prod fun i n => x i ^ n) •
        realSquarefreePolynomialEquiv (F.realSquarefreeInclusion π (F.realPolarizedCoefficient π p c)) c := by
  classical
  let C : (ℝ ⊗[ℚ] F.SquarefreeAlgebra π) →ₗ[ℝ] (ℝ ⊗[ℚ] L) := (LinearMap.proj c).comp
    (realSquarefreePolynomialEquiv.toLinearMap.comp (F.realSquarefreeInclusion π))
  change C (eval x (F.realPolarizedLog π p)) = _
  rw [F.realPolarizedLog_eval, map_sum]
  simp only [LinearMap.map_smul_of_tower]
  rw [Finset.sum_eq_single c]
  · rfl
  · intro a _ hac
    have hz : C (F.realPolarizedCoefficient π p a) = 0 := F.realPolarizedCoefficient_ne π p a c hac
    rw [hz, smul_zero]
  · simp

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealPolarizedLogDiagonal
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem realPolarizedLog_diagonal (p : F.realification.adaptedLieSubalgebra)
    (hp : coefficients p.val 0 = 0) (x : σ → ℚ) :
    F.realSquarefreeInclusion π (eval (fun j => x (π j)) (F.realPolarizedLog π p)) =
      realBlockPolynomialEval π p.val x := by
  apply realSquarefreePolynomialEquiv.injective
  ext c
  rw [F.realPolarizedLog_eval_coefficient, realBlockPolynomialEval_coefficient,
    blockExponent_weight π c.val x]
  by_cases hc : c.val = 0
  · rw [F.realPolarizedCoefficient_zero π p c hc, map_zero, map_zero, Pi.zero_apply]
    simp only [smul_zero, hc, blockExponent_zero, hp]
  · rw [F.realPolarizedCoefficient_self π p c hc]

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativeComparisonProjections
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ : Type} {L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d r : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound) (p : ℝ) (B : ℕ) (hB : 0 < B)
  (hstable : M.SquarefreeGridStable p B)
  (E : RationalFilteredNilmanifold
    (M.filtration.comparisonSubalgebra (fun i : ReplicatedIndex bound => i.1))
    (max s (Fintype.card (ReplicatedIndex bound))) r)
  (hEL : E.lattice = M.comparisonLattice p B hB hstable)

noncomputable def comparisonFirstSpace : E.Space → D.Space :=
  cosetMap E.realLattice D.realLattice
    (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot)
      (M.filtration.comparisonFirst (fun i : ReplicatedIndex bound => i.1)))
    (realificationMap_subgroup _ _ _ (by rw [hEL]; exact M.comparisonLattice_first p B hB hstable))

noncomputable def comparisonSecondSpace : E.Space → (M.squarefreeModel p B hB hstable).Space :=
  cosetMap E.realLattice (M.squarefreeModel p B hB hstable).realLattice
    (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
      (hM := (M.squarefreeModel p B hB hstable).filtration.lowerCentralSeries_eq_bot)
      (M.filtration.comparisonSecond (fun i : ReplicatedIndex bound => i.1)))
    (realificationMap_subgroup _ _ _ (by rw [hEL]; exact M.comparisonLattice_second p B hB hstable))

theorem comparisonFirstSpace_mk (g : E.RealGroup) :
    M.comparisonFirstSpace p B hB hstable E hEL (QuotientGroup.mk g) =
      QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (M.filtration.comparisonFirst (fun i : ReplicatedIndex bound => i.1)) g) := rfl

theorem comparisonSecondSpace_mk (g : E.RealGroup) :
    M.comparisonSecondSpace p B hB hstable E hEL (QuotientGroup.mk g) =
      QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := (M.squarefreeModel p B hB hstable).filtration.lowerCentralSeries_eq_bot)
        (M.filtration.comparisonSecond (fun i : ReplicatedIndex bound => i.1)) g) := rfl

theorem comparisonFirstSpace_smul (g : E.RealGroup) (x : E.Space) :
    M.comparisonFirstSpace p B hB hstable E hEL (g • x) =
      realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (M.filtration.comparisonFirst (fun i : ReplicatedIndex bound => i.1)) g •
        M.comparisonFirstSpace p B hB hstable E hEL x := cosetMap_smul _ _ _ _ _ _

theorem comparisonSecondSpace_smul (g : E.RealGroup) (x : E.Space) :
    M.comparisonSecondSpace p B hB hstable E hEL (g • x) =
      realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := (M.squarefreeModel p B hB hstable).filtration.lowerCentralSeries_eq_bot)
        (M.filtration.comparisonSecond (fun i : ReplicatedIndex bound => i.1)) g •
        M.comparisonSecondSpace p B hB hstable E hEL x := cosetMap_smul _ _ _ _ _ _

variable
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.comparisonSubalgebra (fun i : ReplicatedIndex bound => i.1))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.comparisonSubalgebra (fun i : ReplicatedIndex bound => i.1))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.comparisonSubalgebra (fun i : ReplicatedIndex bound => i.1))]
  [T2Space (ℝ ⊗[ℚ] M.filtration.comparisonSubalgebra (fun i : ReplicatedIndex bound => i.1))]

theorem comparisonFirstSpace_lipschitz
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {q : ℝ} (hq : 0 ≤ q) (hD : D.GeometryComplexityLE q) (hE : E.GeometryComplexityLE q)
    (hheight : ∀ j k, rationalLogHeight (D.basis.repr (E.basis j).val.1 k) ≤ q) :
    letI := E.metricSpace
    letI := D.metricSpace
    LipschitzWith ⟨Real.exp ((q + 3) ^ 2), (Real.exp_pos _).le⟩
      (M.comparisonFirstSpace p B hB hstable E hEL) := by
  let := E.metricSpace
  let := D.metricSpace
  apply LipschitzWith.of_dist_le_mul
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      exact nativeMap_dist_le E D
        (M.filtration.comparisonFirst (fun i : ReplicatedIndex bound => i.1))
        (by rw [hEL]; exact M.comparisonLattice_first p B hB hstable)
        hq hE hD (fun k j => hheight j k) x y

theorem comparisonSecondSpace_lipschitz
    [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun i : ReplicatedIndex bound => i.1))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun i : ReplicatedIndex bound => i.1))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun i : ReplicatedIndex bound => i.1))]
    [T2Space (ℝ ⊗[ℚ] M.filtration.SquarefreeAlgebra (fun i : ReplicatedIndex bound => i.1))]
    {q : ℝ} (hq : 0 ≤ q)
    (hA : (M.squarefreeModel p B hB hstable).GeometryComplexityLE q)
    (hE : E.GeometryComplexityLE q)
    (hheight : ∀ j k, rationalLogHeight ((M.squarefreeFinBasis p).repr (E.basis j).val.2 k) ≤ q) :
    letI := E.metricSpace
    letI := (M.squarefreeModel p B hB hstable).metricSpace
    LipschitzWith ⟨Real.exp ((q + 3) ^ 2), (Real.exp_pos _).le⟩
      (M.comparisonSecondSpace p B hB hstable E hEL) := by
  let := E.metricSpace
  let := (M.squarefreeModel p B hB hstable).metricSpace
  apply LipschitzWith.of_dist_le_mul
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      exact nativeMap_dist_le E (M.squarefreeModel p B hB hstable)
        (M.filtration.comparisonSecond (fun i : ReplicatedIndex bound => i.1))
        (by rw [hEL]; exact M.comparisonLattice_second p B hB hstable)
        hq hE hA (fun k j => hheight j k) x y

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativeDilationPairProjections
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

def dilationPairProjection (q : ℚ) (j : Fin 2) : F.dilationPairSubalgebra q →ₗ⁅ℚ⁆ L :=
  (liePiEval j).comp (F.dilationPairToPi q)

@[simp] theorem dilationPairProjection_zero (q : ℚ) :
    F.dilationPairProjection q 0 = F.dilationPairFirst q := rfl

@[simp] theorem dilationPairProjection_one (q : ℚ) :
    F.dilationPairProjection q 1 = F.dilationPairSecond q := rfl

noncomputable def realDilationPairProjection (q : ℚ) (j : Fin 2) :
    (F.dilationPairFiltration q).realification.Group →* F.realification.Group :=
  NilpotentLieBCHGroup.realificationMap
    (hnil := (F.dilationPairFiltration q).lowerCentralSeries_eq_bot)
    (hM := F.lowerCentralSeries_eq_bot) (F.dilationPairProjection q j)

theorem realifiedDilationPairEquiv_projection (q : ℚ) (j : Fin 2)
    (x : ℝ ⊗[ℚ] F.dilationPairSubalgebra q) :
    pairToPi (F.realifiedDilationPairEquiv q x).val j =
      realificationLieHom (F.dilationPairProjection q j) x := by
  rw [F.realifiedDilationPairEquiv_coe]
  induction x using TensorProduct.inductionOn with
  | tmul scalar vector =>
    rw [realificationLieHom_tmul, realPairEquiv_tmul, realificationLieHom_tmul]
    fin_cases j <;> rfl
  | add first second hfirst hsecond =>
    simp only [map_add, Pi.add_apply, hfirst, hsecond]

theorem realDilationPairProjection_coord (q : ℚ) (j : Fin 2)
    (g : (F.dilationPairFiltration q).realification.Group) :
    (F.realDilationPairProjection q j g).coord =
      pairToPi (F.realifiedDilationPairEquiv q g.coord).val j :=
  (F.realifiedDilationPairEquiv_projection q j g.coord).symm

theorem realDilationPairProjection_jointly_injective (q : ℚ)
    {g h : (F.dilationPairFiltration q).realification.Group}
    (heq : ∀ j, F.realDilationPairProjection q j g = F.realDilationPairProjection q j h) :
    g = h := by
  apply NilpotentLieBCHGroup.ext
  apply (F.realifiedDilationPairEquiv q).injective
  apply Subtype.ext
  apply pairToPi_injective
  funext j
  simpa only [F.realDilationPairProjection_coord] using
    congrArg NilpotentLieBCHGroup.coord (heq j)

theorem realDilationPairProjection_mem (q : ℚ) (j : Fin 2) {n : ℕ}
    {g : (F.dilationPairFiltration q).realification.Group}
    (hg : g ∈ (F.dilationPairFiltration q).realification.subgroup n) :
    F.realDilationPairProjection q j g ∈ F.realification.subgroup n := by
  have hm := (F.realifiedDilationPairEquiv_mem_layer q n g.coord).mp hg
  change (F.realDilationPairProjection q j g).coord ∈ F.realification.layer n
  rw [F.realDilationPairProjection_coord]
  fin_cases j
  · exact hm.1
  · exact hm.2.1

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d r : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem dilationPairProjection_lattice (q : ℚ) (j : Fin 2) :
    M.dilationPairLattice q ≤ D.lattice.comap
      (mapOfSteps (M.filtration.ordinary.dilationPairProjection q j)) := by
  intro x hx
  have h := (M.dilationPairLattice_mem q x).mp hx
  fin_cases j
  · exact h.1
  · exact h.2

noncomputable def dilationSpaceProjection (q : ℚ)
    (E : RationalFilteredNilmanifold (M.filtration.ordinary.dilationPairSubalgebra q) s r)
    (hE : E.lattice = M.dilationPairLattice q) (j : Fin 2) : E.Space → D.Space :=
  cosetMap E.realLattice D.realLattice (M.filtration.ordinary.realDilationPairProjection q j)
    (realificationMap_subgroup (M.filtration.ordinary.dilationPairProjection q j) _ _
      (by rw [hE]; exact M.dilationPairProjection_lattice q j))

theorem dilationSpaceProjection_mk (q : ℚ)
    (E : RationalFilteredNilmanifold (M.filtration.ordinary.dilationPairSubalgebra q) s r)
    (hE : E.lattice = M.dilationPairLattice q) (j : Fin 2) (g : E.RealGroup) :
    M.dilationSpaceProjection q E hE j (QuotientGroup.mk g) =
      QuotientGroup.mk (M.filtration.ordinary.realDilationPairProjection q j g) := rfl

theorem dilationSpaceProjection_smul (q : ℚ)
    (E : RationalFilteredNilmanifold (M.filtration.ordinary.dilationPairSubalgebra q) s r)
    (hE : E.lattice = M.dilationPairLattice q) (j : Fin 2) (g : E.RealGroup) (x : E.Space) :
    M.dilationSpaceProjection q E hE j (g • x) =
      M.filtration.ordinary.realDilationPairProjection q j g •
        M.dilationSpaceProjection q E hE j x := cosetMap_smul _ _ _ _ _ _

theorem dilationSpaceProjection_lipschitz (q : ℚ)
    (E : RationalFilteredNilmanifold (M.filtration.ordinary.dilationPairSubalgebra q) s r)
    (hEL : E.lattice = M.dilationPairLattice q) (j : Fin 2)
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.ordinary.dilationPairSubalgebra q)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.ordinary.dilationPairSubalgebra q)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.ordinary.dilationPairSubalgebra q)]
    [T2Space (ℝ ⊗[ℚ] M.filtration.ordinary.dilationPairSubalgebra q)]
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hheight : ∀ a k, rationalLogHeight
      (D.basis.repr (M.filtration.ordinary.dilationPairProjection q j (E.basis a)) k) ≤ p) :
    letI := E.metricSpace
    letI := D.metricSpace
    LipschitzWith ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩
      (M.dilationSpaceProjection q E hEL j) := by
  let := E.metricSpace
  let := D.metricSpace
  apply LipschitzWith.of_dist_le_mul
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      exact nativeMap_dist_le E D (M.filtration.ordinary.dilationPairProjection q j)
        (by rw [hEL]; exact M.dilationPairProjection_lattice q j)
        hp hE hD (fun k a => hheight a k) x y

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.UniformInvariantBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_uniform_invariantVertical_cost (M : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (m : ℕ), m ≤ M → ∀ p : ℝ, 0 ≤ p →
      invariantVerticalBudget m p ≤ (p + C) ^ C := by
  let B := (Finset.range (M + 1)).sup symmetricUnitConstant
  let X : Polynomial ℕ := Polynomial.X
  let P := Polynomial.C (2 * M + 2) * (2 * X + 1) + Polynomial.C B + X + Polynomial.C M + 1
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro m hm p hp
  have hb : symmetricUnitConstant m ≤ B := Finset.le_sup (f := symmetricUnitConstant)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have hmr : (m : ℝ) ≤ M := by exact_mod_cast hm
  have hbr : (symmetricUnitConstant m : ℝ) ≤ B := by exact_mod_cast hb
  have hle : invariantVerticalBudget m p ≤
      (2 * M + 2 : ℝ) * (2 * p + 1) + B + p + M + 1 := by
    dsimp [invariantVerticalBudget, symmetricUnitBudget]
    nlinarith
  apply hle.trans
  simpa [P, X] using hbound p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeDilationObservable
noncomputable section
namespace OAI

section

namespace Erdos3

open CircleFourier
open scoped BigOperators NNReal

noncomputable def signedTensorProduct (m : ℤ) (v : Fin m.natAbs → ℂ) : ℂ :=
  if m < 0 then star (∏ i, v i) else ∏ i, v i

theorem signedTensorProduct_norm (m : ℤ) (v : Fin m.natAbs → ℂ) :
    ‖signedTensorProduct m v‖ = ∏ i, ‖v i‖ := by
  unfold signedTensorProduct
  split_ifs <;> simp only [norm_star, norm_prod]

theorem signedTensorProduct_norm_le (m : ℤ) (v : Fin m.natAbs → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ 1) : ‖signedTensorProduct m v‖ ≤ 1 := by
  rw [signedTensorProduct_norm]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hv i)

theorem signedTensorProduct_phase (m : ℤ) (v : Fin m.natAbs → ℂ)
    (θ : CircleFourier.Circle) :
    signedTensorProduct m (fun i => character θ * v i) =
      character (m • θ) * signedTensorProduct m v := by
  cases m with
  | ofNat n =>
    have hn : ¬Int.ofNat n < 0 := not_lt.mpr (Int.natCast_nonneg n)
    simp only [signedTensorProduct, ite_eq_right hn, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change character θ ^ n * (∏ i, v i) = character ((n : ℤ) • θ) * (∏ i, v i)
    rw [natCast_zsmul, character_nsmul]
  | negSucc n =>
    have hn : Int.negSucc n < 0 := by omega
    simp only [signedTensorProduct, ite_eq_left hn, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change star (character θ ^ (n + 1) * (∏ i, v i)) =
      character (-((n + 1 : ℕ) : ℤ) • θ) * star (∏ i, v i)
    rw [neg_smul, character_neg, natCast_zsmul, character_nsmul, star_mul]
    exact mul_comm _ _

theorem signed_power_phase_cancellation (m : ℤ) (v : ℂ) (w : Fin m.natAbs → ℂ)
    (θ₀ θ₁ : CircleFourier.Circle) (hθ : θ₀ = m • θ₁) :
    (character θ₀ * v) * star (signedTensorProduct m (fun i => character θ₁ * w i)) =
      v * star (signedTensorProduct m w) := by
  rw [signedTensorProduct_phase, hθ, star_mul]
  calc
    _ = (character (m • θ₁) * star (character (m • θ₁))) *
        (v * star (signedTensorProduct m w)) := by ring
    _ = _ := by rw [circle_character_mul_star, one_mul]

theorem signedTensorProduct_lipschitz {X : Type*} [PseudoMetricSpace X]
    (m : ℤ) (f : Fin m.natAbs → X → ℂ) {K : ℝ≥0}
    (hf : ∀ i, LipschitzWith K (f i)) (hn : ∀ i x, ‖f i x‖ ≤ 1) :
    LipschitzWith (m.natAbs * K) (fun x => signedTensorProduct m (fun i => f i x)) := by
  have h := bounded_lipschitz_fintype_prod f (B := 1) le_rfl hf hn
  have hp : LipschitzWith (m.natAbs * K) (fun x => ∏ i, f i x) := by
    simpa only [Fintype.card_fin, one_pow, mul_one] using h.2
  unfold signedTensorProduct
  split_ifs
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, ← star_sub, norm_star] using hp.dist_le_mul x y
  · exact hp

end Erdos3

end

section

namespace Erdos3

variable {σ I : Type*}

noncomputable def integerDilationVector (f : I → (σ → ℤ) → ℂ)
    (q : ℤ) (a : I) (x : σ → ℤ) : ℂ := f a (fun i => q * x i)

noncomputable def signedTensorVector (f : I → (σ → ℤ) → ℂ)
    (m : ℤ) (a : Fin m.natAbs → I) (x : σ → ℤ) : ℂ :=
  signedTensorProduct m (fun j => f (a j) x)

noncomputable def dilationTensorCrossProduct (f : I → (σ → ℤ) → ℂ)
    (q : ℤ) (t : ℕ) (a : I × (Fin (q ^ t).natAbs → I)) (x : σ → ℤ) : ℂ :=
  integerDilationVector f q a.1 x * star (signedTensorVector f (q ^ t) a.2 x)

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

namespace NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem realDilationPair_top_group_relation (q : ℤ)
    (g : (F.dilationPairFiltration (q : ℚ)).realification.Group)
    (hg : g ∈ (F.dilationPairFiltration (q : ℚ)).realification.subgroup s) :
    F.realDilationPairProjection (q : ℚ) 0 g =
      (F.realDilationPairProjection (q : ℚ) 1 g) ^ (q ^ s) := by
  let h : (F.realification.dilationPairFiltration (q : ℚ)).Group :=
    ⟨F.realifiedDilationPairEquiv (q : ℚ) g.coord⟩
  have hh : h ∈ (F.realification.dilationPairFiltration (q : ℚ)).subgroup s :=
    (F.realifiedDilationPairEquiv_mem_layer (q : ℚ) s g.coord).mp hg
  have he (j : Fin 2) : F.realDilationPairProjection (q : ℚ) j g =
      (NilpotentLieBCHGroup.map (F.realification.dilationPairProjection (q : ℚ) j) h :
        F.realification.Group) := by
    apply NilpotentLieBCHGroup.ext
    exact F.realDilationPairProjection_coord (q : ℚ) j g
  rw [he 0, he 1]
  exact F.realification.dilationPair_top_group_relation q h hh

end NilpotentLieFiltration

namespace MultidegreeLieFiltration

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem realDilationPairProjection_mem (q : ℚ) (j : Fin 2) (a : σ → ℕ)
    {g : (F.dilationPairMultidegree q).realification.Group}
    (hg : g ∈ (F.dilationPairMultidegree q).realification.subgroup a) :
    F.ordinary.realDilationPairProjection q j g ∈ F.realification.subgroup a := by
  have hm := (F.realifiedDilationPairEquiv_mem_multidegree q a g.coord).mp hg
  change (F.ordinary.realDilationPairProjection q j g).coord ∈ F.realification.layer a
  rw [F.ordinary.realDilationPairProjection_coord]
  fin_cases j
  · exact hm.1
  · exact hm.2.1

theorem realDilationPair_top_group_relation (q : ℤ)
    (g : (F.dilationPairMultidegree (q : ℚ)).realification.Group)
    (hg : g ∈ (F.dilationPairMultidegree (q : ℚ)).realification.subgroup bound) :
    F.ordinary.realDilationPairProjection (q : ℚ) 0 g =
      (F.ordinary.realDilationPairProjection (q : ℚ) 1 g) ^ (q ^ ∑ i, bound i) := by
  let h : (F.realification.dilationPairMultidegree (q : ℚ)).Group :=
    ⟨F.ordinary.realifiedDilationPairEquiv (q : ℚ) g.coord⟩
  have hh : h ∈ (F.realification.dilationPairMultidegree (q : ℚ)).subgroup bound :=
    (F.realifiedDilationPairEquiv_mem_multidegree (q : ℚ) bound g.coord).mp hg
  have he (j : Fin 2) : F.ordinary.realDilationPairProjection (q : ℚ) j g =
      (NilpotentLieBCHGroup.map (F.ordinary.realification.dilationPairProjection (q : ℚ) j) h :
        F.realification.Group) := by
    apply NilpotentLieBCHGroup.ext
    exact F.ordinary.realDilationPairProjection_coord (q : ℚ) j g
  rw [he 0, he 1]
  exact F.realification.dilationPair_top_group_relation q h hh

end MultidegreeLieFiltration

end Erdos3

end

section

namespace Erdos3.NativeIntegerVectorEquivalence

theorem of_dilation_family {σ I : Type*} [Fintype I]
    {s : ℕ} {p b r : ℝ} (f : I → (σ → ℤ) → ℂ) (q : ℤ) (t : ℕ)
    (R : NativeIntegerModelFamily (fun _ : σ => 1) s b (dilationTensorCrossProduct f q t))
    (hcard : (Fintype.card I : ℝ) ≤ Real.exp p)
    (hpr : p ≤ r) (htr : ((q ^ t).natAbs : ℝ) * p ≤ r) (hbr : b ≤ r) :
    NativeIntegerVectorEquivalence s r (integerDilationVector f q) (signedTensorVector f (q ^ t)) := by
  refine {
    left_dimension := hcard.trans (Real.exp_le_exp.mpr hpr)
    right_dimension := ?_
    expansion := ?_ }
  · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ Real.exp p ^ (q ^ t).natAbs := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _
      _ = Real.exp (((q ^ t).natAbs : ℝ) * p) := (Real.exp_nat_mul p _).symm
      _ ≤ Real.exp r := Real.exp_le_exp.mpr htr
  · intro a b
    exact ⟨(NativeIntegerExpansion.ofModelFamily R (a, b)).mono hbr⟩

end Erdos3.NativeIntegerVectorEquivalence

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open CircleFourier
open scoped TensorProduct BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d r : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound) (q : ℚ)
  (E : RationalFilteredNilmanifold (M.filtration.ordinary.dilationPairSubalgebra q) s r)
  (hEL : E.lattice = M.dilationPairLattice q)

noncomputable def dilationObservable (m : ℤ) (ε : D.RealGroup)
    (u₀ : D.Space → ℂ) (u : Fin m.natAbs → D.Space → ℂ) (x : E.Space) : ℂ :=
  u₀ (ε • M.dilationSpaceProjection q E hEL 0 x) *
    star (signedTensorProduct m (fun a => u a (ε • M.dilationSpaceProjection q E hEL 1 x)))

theorem dilationObservable_mk (m : ℤ) (ε : D.RealGroup)
    (u₀ : D.Space → ℂ) (u : Fin m.natAbs → D.Space → ℂ) (g : E.RealGroup) :
    M.dilationObservable q E hEL m ε u₀ u (QuotientGroup.mk g) =
      u₀ (QuotientGroup.mk (ε * M.filtration.ordinary.realDilationPairProjection q 0 g)) *
        star (signedTensorProduct m (fun a => u a
          (QuotientGroup.mk (ε * M.filtration.ordinary.realDilationPairProjection q 1 g)))) := rfl

theorem dilationObservable_norm_le (m : ℤ) (ε : D.RealGroup)
    (u₀ : D.Space → ℂ) (u : Fin m.natAbs → D.Space → ℂ)
    (h₀ : ∀ x, ‖u₀ x‖ ≤ 1) (hu : ∀ a x, ‖u a x‖ ≤ 1) (x : E.Space) :
    ‖M.dilationObservable q E hEL m ε u₀ u x‖ ≤ 1 := by
  simp only [dilationObservable, norm_mul, norm_star]
  simpa only [mul_one] using mul_le_mul (h₀ _)
    (signedTensorProduct_norm_le m _ (fun a => hu a _))
    (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem dilationSpaceProjection_top_smul (ε : D.RealGroup) (j : Fin 2) (k : E.RealGroup)
    (hk : k ∈ (M.filtration.ordinary.dilationPairFiltration q).realification.subgroup s)
    (x : E.Space) :
    ε • M.dilationSpaceProjection q E hEL j (k • x) =
      M.filtration.ordinary.realDilationPairProjection q j k •
        (ε • M.dilationSpaceProjection q E hEL j x) := by
  have hz := M.filtration.ordinary.realDilationPairProjection_mem q j hk
  rw [M.dilationSpaceProjection_smul, ← mul_smul, ← mul_smul,
    (M.filtration.realification.ordinary.top_commutes _ hz ε).eq]

theorem dilationObservable_component_top (ε : D.RealGroup) (u : D.Space → ℂ)
    (χ : D.RealGroup → CircleFourier.Circle)
    (hu : ∀ z, z ∈ M.filtration.realification.ordinary.subgroup s →
      ∀ x, u (z • x) = character (χ z) * u x)
    (j : Fin 2) (k : E.RealGroup)
    (hk : k ∈ (M.filtration.ordinary.dilationPairFiltration q).realification.subgroup s)
    (x : E.Space) :
    u (ε • M.dilationSpaceProjection q E hEL j (k • x)) =
      character (χ (M.filtration.ordinary.realDilationPairProjection q j k)) *
        u (ε • M.dilationSpaceProjection q E hEL j x) := by
  rw [M.dilationSpaceProjection_top_smul q E hEL ε j k hk x]
  exact hu _ (M.filtration.ordinary.realDilationPairProjection_mem q j hk) _

theorem dilationObservable_top_invariant (m : ℤ) (ε : D.RealGroup)
    (u₀ : D.Space → ℂ) (u : Fin m.natAbs → D.Space → ℂ)
    (χ : D.RealGroup → CircleFourier.Circle)
    (h₀ : ∀ z, z ∈ M.filtration.realification.ordinary.subgroup s →
      ∀ x, u₀ (z • x) = character (χ z) * u₀ x)
    (hu : ∀ a z, z ∈ M.filtration.realification.ordinary.subgroup s →
      ∀ x, u a (z • x) = character (χ z) * u a x)
    (k : E.RealGroup)
    (hk : k ∈ (M.filtration.ordinary.dilationPairFiltration q).realification.subgroup s)
    (hphase : χ (M.filtration.ordinary.realDilationPairProjection q 0 k) =
      m • χ (M.filtration.ordinary.realDilationPairProjection q 1 k))
    (x : E.Space) :
    M.dilationObservable q E hEL m ε u₀ u (k • x) =
      M.dilationObservable q E hEL m ε u₀ u x := by
  have hvalue₀ := M.dilationObservable_component_top q E hEL ε u₀ χ h₀ 0 k hk x
  have hvalue (a) := M.dilationObservable_component_top q E hEL ε (u a) χ (hu a) 1 k hk x
  unfold dilationObservable
  rw [hvalue₀]
  simp_rw [hvalue]
  exact signed_power_phase_cancellation m _ _ _ _ hphase

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.GradedUnitEvaluation
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1))

noncomputable def reducedSquareGradedSndMap :
    F.squareFiltration.quotientTop.AssociatedGraded →ₗ⁅ℚ⁆ F.quotientTop.AssociatedGraded :=
  F.squareFiltration.quotientTop.associatedGradedMap F.quotientTop
    F.reducedSquareSnd F.reducedSquareSnd_mem

noncomputable def fastGradedDiagonal
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded) :
    LieSubalgebra ℚ F.quotientTop.AssociatedGraded :=
  W.map F.reducedSquareGradedSndMap

noncomputable def fullFastGradedDiagonal
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded) :
    LieSubalgebra ℚ F.AssociatedGraded :=
  (F.fastGradedDiagonal W).comap F.quotientTopGradedMap

theorem fullFastGradedDiagonal_top
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded) (x : F.layer (s + 1)) :
    F.associatedGradedPieceMap (s + 1) x ∈ F.fullFastGradedDiagonal W := by
  change F.quotientTopGradedMap (F.associatedGradedPieceMap (s + 1) x) ∈ F.fastGradedDiagonal W
  rw [F.quotientTopGradedMap_top]
  exact (F.fastGradedDiagonal W).zero_mem

variable (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

local notation "ωW" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "ωQ" => (fun i : QuotientTopBasisIndex s ω => ω (Subtype.val i))
local notation "bQ" => F.quotientTop.associatedGradedBasis
  (F.quotientTopBasis e ω hF) ωQ (F.quotientTopBasis_layers e ω hF)

noncomputable def fastPointwiseSquare (w : σ → ℕ)
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded) :
    LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w) :=
  F.squareFiltration.quotientTop.symbolPointwiseSubalgebra
    (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) w W

theorem fastGradedDiagonal_graded
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule) :
    BasisGradedSubmodule bQ ωQ (F.fastGradedDiagonal W).toSubmodule :=
  F.squareFiltration.quotientTop.associatedGradedMap_image_graded F.quotientTop
    (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
    (F.quotientTopBasis e ω hF) ωQ (F.quotientTopBasis_layers e ω hF)
    F.reducedSquareSnd F.reducedSquareSnd_mem W hW

theorem fullFastGradedDiagonal_graded
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule) :
    BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω (F.fullFastGradedDiagonal W).toSubmodule :=
  F.associatedGradedMap_comap_graded F.quotientTop e ω hF
    (F.quotientTopBasis e ω hF) ωQ (F.quotientTopBasis_layers e ω hF)
    (lieQuotientMap (F.layerIdeal (s + 1))) (fun _ _ hx => F.quotientLie_mem _ le_rfl hx)
    (F.fastGradedDiagonal W) (F.fastGradedDiagonal_graded e ω hF W hW)

theorem fastPointwiseDiagonal_eq [Fintype σ] [Fintype ι] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule) :
    F.reducedSquareFastDiagonalSubalgebra w (F.fastPointwiseSquare e ω hF w W) =
      F.quotientTop.symbolPointwiseSubalgebra (F.quotientTopBasis e ω hF) ωQ
        (F.quotientTopBasis_layers e ω hF) w (F.fastGradedDiagonal W) := by
  let : Fintype (SymbolBasisIndex w ωQ) := symbolBasisIndexFintype w ωQ s hw
    (F.quotientTop.adaptedBasis_weight_le_step (F.quotientTopBasis e ω hF) ωQ
      (F.quotientTopBasis_layers e ω hF))
  exact F.squareFiltration.quotientTop.symbolPointwiseSubalgebra_map F.quotientTop
    (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
    (F.quotientTopBasis e ω hF) ωQ (F.quotientTopBasis_layers e ω hF)
    F.reducedSquareSnd F.reducedSquareSnd_mem w W hW

theorem fullFastPointwise_image_le [Fintype σ] [Fintype ι] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule) :
    (F.symbolPointwiseSubalgebra e ω hF w (F.fullFastGradedDiagonal W)).map (F.quotientTopSymbolMap w) ≤
      F.reducedSquareFastDiagonalSubalgebra w (F.fastPointwiseSquare e ω hF w W) := by
  rw [F.fastPointwiseDiagonal_eq e ω hF w hw W hW]
  have hm := F.symbolPointwiseSubalgebra_map_le F.quotientTop e ω hF
    (F.quotientTopBasis e ω hF) ωQ (F.quotientTopBasis_layers e ω hF)
    (lieQuotientMap (F.layerIdeal (s + 1))) (fun _ _ hx => F.quotientLie_mem _ le_rfl hx)
    w (F.fullFastGradedDiagonal W)
  have hle : (F.fullFastGradedDiagonal W).map F.quotientTopGradedMap ≤ F.fastGradedDiagonal W := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  exact hm.trans (F.quotientTop.symbolPointwiseSubalgebra_mono
    (F.quotientTopBasis e ω hF) ωQ (F.quotientTopBasis_layers e ω hF) w hle)

theorem fullFastPointwise_subgroup_le [Fintype σ] [Fintype ι] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule) :
    F.realPointwisePolynomialSubgroup e ω hF w (F.fullFastGradedDiagonal W) ≤
      F.realFastDiagonalSubgroup w (F.fastPointwiseSquare e ω hF w W) :=
  F.realPointwisePolynomialSubgroup_le_fast e ω hF w (F.fullFastGradedDiagonal W)
    (F.fastPointwiseSquare e ω hF w W) (F.fullFastPointwise_image_le e ω hF w hw W hW)

theorem fullFastPointwise_eq_comap [Fintype σ] [Fintype ι] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule) :
    F.symbolPointwiseSubalgebra e ω hF w (F.fullFastGradedDiagonal W) =
      (F.reducedSquareFastDiagonalSubalgebra w (F.fastPointwiseSquare e ω hF w W)).comap
        (F.quotientTopSymbolMap w) := by
  rw [F.fastPointwiseDiagonal_eq e ω hF w hw W hW]
  exact (F.symbolPointwiseSubalgebra_comap F.quotientTop e ω hF
    (F.quotientTopBasis e ω hF) ωQ (F.quotientTopBasis_layers e ω hF)
    (lieQuotientMap (F.layerIdeal (s + 1))) (fun _ _ hx => F.quotientLie_mem _ le_rfl hx)
    w (F.fastGradedDiagonal W)).symm

theorem fullFastPointwise_subgroup_eq [Fintype σ] [Fintype ι] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule) :
    F.realPointwisePolynomialSubgroup e ω hF w (F.fullFastGradedDiagonal W) =
      F.realFastDiagonalSubgroup w (F.fastPointwiseSquare e ω hF w W) := by
  ext g
  rw [F.mem_realPointwisePolynomialSubgroup, F.mem_realFastDiagonalSubgroup,
    F.adaptedReducedRealSymbolHom_coord]
  change F.realExtendedSymbolMap w g.coord ∈
      (F.symbolPointwiseSubalgebra e ω hF w (F.fullFastGradedDiagonal W)).toSubmodule.baseChange ℝ ↔
    (F.quotientTopSymbolMap w).toLinearMap.baseChange ℝ (F.realExtendedSymbolMap w g.coord) ∈
      (F.reducedSquareFastDiagonalSubalgebra w (F.fastPointwiseSquare e ω hF w W)).toSubmodule.baseChange ℝ
  have he : (F.symbolPointwiseSubalgebra e ω hF w (F.fullFastGradedDiagonal W)).toSubmodule =
      (F.reducedSquareFastDiagonalSubalgebra w (F.fastPointwiseSquare e ω hF w W)).toSubmodule.comap
        (F.quotientTopSymbolMap w).toLinearMap :=
    congrArg LieSubalgebra.toSubmodule (F.fullFastPointwise_eq_comap e ω hF w hw W hW)
  rw [he, realification_comap]
  rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
  (hW : BasisGradedSubmodule
    (F.squareFiltration.quotientTop.associatedGradedBasis (F.reducedSquareBasis e ω hF)
      (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF))
    (fun i => squareBasisWeight ω i.val) W.toSubmodule)

include hW

theorem fullFast_horizontal_derivative_mem [DecidableEq σ]
    (B : F.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (hB : B ∈ F.realFastDiagonalSubgroup (fun _ => 1) (F.fastPointwiseSquare e ω hF (fun _ => 1) W))
    (hzero : coefficients (F.realAdaptedPolynomialMap (fun _ => 1) B.coord) 0 = 0) (i : σ) :
    F.realFastCoefficientHorizontal (fun _ => 1) (fun _ => Nat.zero_lt_one)
      (F.reducedSquareFastRelativeSubmodule (fun _ => 1) (F.fastPointwiseSquare e ω hF (fun _ => 1) W))
      (F.realFastCoefficientDirectionMap (F.fastPointwiseSquare e ω hF (fun _ => 1) W) B (Pi.single i 1)) ∈
      (F.layerOneGradedSubmodule e ω hF (F.fullFastGradedDiagonal W)).baseChange ℝ := by
  have hb : B ∈ F.realPointwisePolynomialSubgroup e ω hF (fun _ => 1) (F.fullFastGradedDiagonal W) := by
    rw [F.fullFastPointwise_subgroup_eq e ω hF (fun _ => 1) (fun _ => Nat.zero_lt_one) W hW]
    exact hB
  have hs := (F.mem_realPointwisePolynomialSubgroup e ω hF (fun _ => 1) (F.fullFastGradedDiagonal W) B).mp hb
  exact F.pointwise_horizontal_derivative_mem e ω hF (F.fullFastGradedDiagonal W) B.coord hs hzero i

theorem fullFast_horizontal_correction_mem
    (a : σ → ℝ ⊗[ℚ] (L ⧸ F.layer 2))
    (ha : ∀ i, a i ∈ (F.layerOneGradedSubmodule e ω hF (F.fullFastGradedDiagonal W)).baseChange ℝ) :
    F.realLayerOneCorrection e ω hF a ∈ F.realFastDiagonalSubgroup (fun _ => 1)
      (F.fastPointwiseSquare e ω hF (fun _ => 1) W) :=
  F.fullFastPointwise_subgroup_le e ω hF (fun _ => 1) (fun _ => Nat.zero_lt_one) W hW
    (F.realLayerOneCorrection_mem_pointwiseSubgroup e ω hF (F.fullFastGradedDiagonal W) a ha)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

section Projection

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

theorem gradedPieceProjection_basis (j : ℕ) (i : ι) :
    F.gradedPieceProjection e ω hF j (e i) =
      if ω i = j then F.associatedGradedBasis e ω hF i else 0 := by
  classical
  apply (F.associatedGradedBasis e ω hF).repr.injective
  ext k
  rw [F.gradedPieceProjection_coordinate]
  by_cases hi : i = k <;> by_cases hj : ω i = j <;>
    simp_all only [Basis.repr_self, Finsupp.single_apply, ite_true, ite_false,
      map_zero, Finsupp.zero_apply, ite_self]

end Projection

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

local notation "ωW" => (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val a))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)

theorem reducedSquareDifference_basis (a : ReducedSquareBasisIndex s ω) :
    F.reducedSquareDifference (F.reducedSquareBasis e ω hF a) =
      Sum.elim (fun _ : ι => (0 : L)) (fun i : {i // 2 ≤ ω i} => e i.val) a.val := by
  dsimp only [reducedSquareBasis]
  rw [F.squareFiltration.quotientTopBasis_apply, F.reducedSquareDifference_mk]
  rcases a with ⟨a, ha⟩
  cases a with
  | inl i => rw [F.adaptedSquareBasis_inl, sub_self]; rfl
  | inr i => rw [F.adaptedSquareBasis_inr, sub_zero]; rfl

noncomputable def reducedSquareGradedDifference :
    F.squareFiltration.quotientTop.AssociatedGraded →ₗ[ℚ] F.AssociatedGraded :=
  (bW).constr ℚ (fun a => Sum.elim (fun _ : ι => (0 : F.AssociatedGraded))
    (fun i : {i // 2 ≤ ω i} => F.associatedGradedBasis e ω hF i.val) a.val)

theorem reducedSquareGradedDifference_basis (a : ReducedSquareBasisIndex s ω) :
    F.reducedSquareGradedDifference e ω hF (bW a) =
      Sum.elim (fun _ : ι => (0 : F.AssociatedGraded))
        (fun i : {i // 2 ≤ ω i} => F.associatedGradedBasis e ω hF i.val) a.val := by
  exact Basis.constr_basis _ _ _ a

theorem reducedSquareGradedDifference_projection (j : ℕ)
    (x : F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)) :
    F.reducedSquareGradedDifference e ω hF
        (F.squareFiltration.quotientTop.gradedPieceProjection
          (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) j x) =
      F.gradedPieceProjection e ω hF (j + 1) (F.reducedSquareDifference x) := by
  have he : (F.reducedSquareGradedDifference e ω hF).comp
      (F.squareFiltration.quotientTop.gradedPieceProjection
        (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) j) =
      (F.gradedPieceProjection e ω hF (j + 1)).comp F.reducedSquareDifference := by
    apply (F.reducedSquareBasis e ω hF).ext
    intro a
    simp only [LinearMap.comp_apply, F.squareFiltration.quotientTop.gradedPieceProjection_basis,
      F.reducedSquareDifference_basis]
    simp only [apply_ite, map_zero, F.reducedSquareGradedDifference_basis]
    rcases a with ⟨a, ha⟩
    cases a with
    | inl i => simp only [Sum.elim_inl, map_zero, ite_self]
    | inr i =>
      simp only [Sum.elim_inr, squareBasisWeight, F.gradedPieceProjection_basis]
      have hi : (ω i.val - 1 = j) ↔ ω i.val = j + 1 := by have h := i.property; omega
      simp only [hi]
  exact LinearMap.congr_fun he x

theorem reducedSquareGradedDifference_gradeProjection (j : ℕ)
    (x : F.squareFiltration.quotientTop.AssociatedGraded) :
    F.reducedSquareGradedDifference e ω hF (basisGradeProjection bW ωW j x) =
      basisGradeProjection (F.associatedGradedBasis e ω hF) ω (j + 1)
        (F.reducedSquareGradedDifference e ω hF x) := by
  have he : (F.reducedSquareGradedDifference e ω hF).comp (basisGradeProjection bW ωW j) =
      (basisGradeProjection (F.associatedGradedBasis e ω hF) ω (j + 1)).comp
        (F.reducedSquareGradedDifference e ω hF) := by
    apply (bW).ext
    intro a
    simp only [LinearMap.comp_apply, basisGradeProjection, basisCoordinateProjection_basis,
      Set.mem_ofPred_eq]
    simp only [apply_ite, map_zero, F.reducedSquareGradedDifference_basis]
    rcases a with ⟨a, ha⟩
    cases a with
    | inl i => simp only [Sum.elim_inl, map_zero, ite_self]
    | inr i =>
      simp only [Sum.elim_inr, squareBasisWeight, basisCoordinateProjection_basis, Set.mem_ofPred_eq]
      have hi : (ω i.val - 1 = j) ↔ ω i.val = j + 1 := by have h := i.property; omega
      simp only [hi]
  exact LinearMap.congr_fun he x

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)

local notation "ωW" => (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val a))

theorem firstCoefficientGradedPolynomial_normalized (p : F.normalizedRelativeSubmodule w) :
    F.firstCoefficientGradedPolynomial e ω hF w (F.normalizedFirstCoefficientMap w p) =
      F.shiftedGradedPolynomial e ω hF w 1 p.val.val := by
  change F.firstCoefficientGradedPolynomial e ω hF w
    (F.firstCoefficientMap w ⟨p.val, p.property.1⟩) = _
  rw [F.firstCoefficientGradedPolynomial_map, F.adaptedShiftedGradedPolynomial_apply]

theorem firstCoefficientGradedPolynomial_reducedSquare_symbol
    (p : F.squareFiltration.quotientTop.adaptedLieSubalgebra w) (α : σ →₀ ℕ) :
    coefficients (F.firstCoefficientGradedPolynomial e ω hF w (F.reducedSquareCoefficientMap w
      (F.squareFiltration.quotientTop.polynomialSymbolMap w p))) α =
      F.reducedSquareGradedDifference e ω hF
        (coefficients (F.squareFiltration.quotientTop.gradedSymbolPolynomial
          (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) w
            (F.squareFiltration.quotientTop.polynomialSymbolMap w p)) α) := by
  have hl : coefficients (F.firstCoefficientGradedPolynomial e ω hF w (F.reducedSquareCoefficientMap w
      (F.squareFiltration.quotientTop.polynomialSymbolMap w p))) α =
      F.gradedPieceProjection e ω hF (Finsupp.weight w α + 1)
        (F.reducedSquareDifference (coefficients p.val α)) := by
    rw [F.reducedSquareCoefficientMap_symbol, F.firstCoefficientGradedPolynomial_normalized,
      F.shiftedGradedPolynomial_coefficient, F.reducedSquareDifferenceRelative_coefficient]
  have hr : coefficients (F.squareFiltration.quotientTop.gradedSymbolPolynomial
      (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) w
        (F.squareFiltration.quotientTop.polynomialSymbolMap w p)) α =
      F.squareFiltration.quotientTop.gradedPieceProjection
        (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
        (Finsupp.weight w α) (coefficients p.val α) := by
    rw [← F.squareFiltration.quotientTop.shiftedGradedPolynomial_zero
      (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) w p,
      F.squareFiltration.quotientTop.shiftedGradedPolynomial_coefficient]
    simp only [Nat.add_zero]
  calc
    _ = F.gradedPieceProjection e ω hF (Finsupp.weight w α + 1)
        (F.reducedSquareDifference (coefficients p.val α)) := hl
    _ = F.reducedSquareGradedDifference e ω hF
        (F.squareFiltration.quotientTop.gradedPieceProjection
          (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
          (Finsupp.weight w α) (coefficients p.val α)) :=
      (F.reducedSquareGradedDifference_projection e ω hF (Finsupp.weight w α) (coefficients p.val α)).symm
    _ = _ := congrArg (F.reducedSquareGradedDifference e ω hF) hr.symm

theorem firstCoefficientGradedPolynomial_reducedSquare_coefficient
    (x : F.squareFiltration.quotientTop.PolynomialSymbol w) (α : σ →₀ ℕ) :
    coefficients (F.firstCoefficientGradedPolynomial e ω hF w (F.reducedSquareCoefficientMap w x)) α =
      F.reducedSquareGradedDifference e ω hF
        (coefficients (F.squareFiltration.quotientTop.gradedSymbolPolynomial
          (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) w x) α) := by
  obtain ⟨p, rfl⟩ := F.squareFiltration.quotientTop.polynomialSymbolMap_surjective w x
  exact F.firstCoefficientGradedPolynomial_reducedSquare_symbol e ω hF w p α

theorem firstCoefficientGradedPolynomial_reducedSquare
    (x : F.squareFiltration.quotientTop.PolynomialSymbol w) :
    F.firstCoefficientGradedPolynomial e ω hF w (F.reducedSquareCoefficientMap w x) =
      VectorPolynomial.map (F.reducedSquareGradedDifference e ω hF)
        (F.squareFiltration.quotientTop.gradedSymbolPolynomial
          (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) w x) := by
  apply coefficients.injective
  ext α
  rw [coefficients_map, F.firstCoefficientGradedPolynomial_reducedSquare_coefficient]

theorem firstCoefficientGradedPolynomial_reducedSquare_homogeneous (α : σ →₀ ℕ)
    (x : F.squareFiltration.quotientTop.AssociatedGraded) :
    F.firstCoefficientGradedPolynomial e ω hF w
        (F.reducedSquareCoefficientMap w
          (F.squareFiltration.quotientTop.homogeneousSymbolLift
            (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) w α x)) =
      monomial α (basisGradeProjection (F.associatedGradedBasis e ω hF) ω (Finsupp.weight w α + 1)
        (F.reducedSquareGradedDifference e ω hF x)) := by
  rw [F.firstCoefficientGradedPolynomial_reducedSquare,
    F.squareFiltration.quotientTop.gradedSymbolPolynomial_homogeneousSymbolLift,
    VectorPolynomial.map_monomial, F.reducedSquareGradedDifference_gradeProjection]

theorem reducedSquareGradedSnd_coefficient
    (x : F.squareFiltration.quotientTop.PolynomialSymbol w) (α : σ →₀ ℕ) :
    F.reducedSquareGradedSndMap
        (coefficients (F.squareFiltration.quotientTop.gradedSymbolPolynomial
          (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) w x) α) =
      coefficients (F.quotientTop.gradedSymbolPolynomial (F.quotientTopBasis e ω hF)
        (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w (F.reducedSquareSndSymbolMap w x)) α := by
  unfold reducedSquareGradedSndMap reducedSquareSndSymbolMap
  rw [F.squareFiltration.quotientTop.gradedSymbolPolynomial_filteredMap_coefficient
    F.quotientTop (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
    (F.quotientTopBasis e ω hF) (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF)
    F.reducedSquareSnd F.reducedSquareSnd_mem w x α]

theorem reducedSquareSnd_homogeneousSymbolLift (α : σ →₀ ℕ)
    (x : F.squareFiltration.quotientTop.AssociatedGraded) :
    F.reducedSquareSndSymbolMap w
        (F.squareFiltration.quotientTop.homogeneousSymbolLift
          (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) w α x) =
      F.quotientTop.homogeneousSymbolLift (F.quotientTopBasis e ω hF)
        (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF) w α (F.reducedSquareGradedSndMap x) := by
  exact F.squareFiltration.quotientTop.homogeneousSymbolLift_filteredMap
    F.quotientTop (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
    (F.quotientTopBasis e ω hF) (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF)
    F.reducedSquareSnd F.reducedSquareSnd_mem w α x

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

section General

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

theorem gradedSymbolPolynomial_unit_eval (x : F.AssociatedGraded) :
    eval (fun _ : Unit => (1 : ℚ)) (F.gradedSymbolPolynomial e ω hF (fun _ : Unit => 1) x) = x := by
  have he : (eval (fun _ : Unit => (1 : ℚ))).comp
      (F.gradedSymbolPolynomial e ω hF (fun _ : Unit => 1)) = LinearMap.id := by
    apply (F.associatedGradedBasis e ω hF).ext
    intro i
    rw [LinearMap.comp_apply, F.associatedGradedBasis_apply, F.gradedSymbolPolynomial_basis,
      eval_monomial]
    simp
  exact LinearMap.congr_fun he x

theorem adaptedGradedPolynomialLie_unit_eval (p : F.adaptedLieSubalgebra (fun _ : Unit => 1)) :
    eval (fun _ : Unit => (1 : ℚ)) (F.adaptedGradedPolynomialLie e ω hF (fun _ : Unit => 1) p) =
      F.polynomialSymbolMap (fun _ : Unit => 1) p := by
  rw [F.adaptedGradedPolynomialLie_apply, F.adaptedShiftedGradedPolynomial_apply,
    F.shiftedGradedPolynomial_zero, F.gradedSymbolPolynomial_unit_eval]

end General

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

theorem firstCoefficientGradedPolynomial_normalized_lie (w : σ → ℕ)
    (a : F.adaptedLieSubalgebra w) (p : F.normalizedRelativeSubmodule w) :
    F.firstCoefficientGradedPolynomial e ω hF w
      (F.normalizedFirstCoefficientMap w
        ⟨⁅a, p.val⁆, F.normalizedRelativeSubmodule_lie_mem w a p.val p.property⟩) =
      ⁅F.adaptedGradedPolynomialLie e ω hF w a,
        F.firstCoefficientGradedPolynomial e ω hF w (F.normalizedFirstCoefficientMap w p)⁆ := by
  rw [F.firstCoefficientGradedPolynomial_normalized, F.firstCoefficientGradedPolynomial_normalized]
  have he := F.adaptedShiftedGradedPolynomial_lie e ω hF w a p.val p.property.1
  simp only [F.adaptedShiftedGradedPolynomial_apply] at he
  rw [he]

theorem reducedSquareGradedDifference_unit (x : F.squareFiltration.quotientTop.AssociatedGraded) :
    eval (fun _ : Unit => (1 : ℚ))
      (F.firstCoefficientGradedPolynomial e ω hF (fun _ : Unit => 1)
        (F.reducedSquareCoefficientMap (fun _ : Unit => 1) x)) =
      F.reducedSquareGradedDifference e ω hF x := by
  rw [F.firstCoefficientGradedPolynomial_reducedSquare, eval_map,
    F.squareFiltration.quotientTop.gradedSymbolPolynomial_unit_eval]

theorem reducedSquareGradedDifference_relative_lie
    (a : F.adaptedLieSubalgebra (fun _ : Unit => 1))
    (p : F.normalizedRelativeSubmodule (fun _ : Unit => 1)) :
    F.reducedSquareGradedDifference e ω hF
      ⁅F.reducedSquareDiagonalSymbolMap (fun _ : Unit => 1)
          (F.adaptedReducedSymbolMap (fun _ : Unit => 1) a),
        F.reducedRelativeSquareSymbolMap (fun _ : Unit => 1) (fun _ => Nat.zero_lt_one) p⁆ =
      ⁅F.polynomialSymbolMap (fun _ : Unit => 1) a,
        F.reducedSquareGradedDifference e ω hF
          (F.reducedRelativeSquareSymbolMap (fun _ : Unit => 1) (fun _ => Nat.zero_lt_one) p)⁆ := by
  rw [← F.reducedRelativeSquareSymbolMap_lie,
    ← F.reducedSquareGradedDifference_unit, F.reducedSquareCoefficientMap_relative,
    F.firstCoefficientGradedPolynomial_normalized_lie]
  change (evalLie (fun _ : Unit => (1 : ℚ))) ⁅_, _⁆ = _
  rw [LieHom.map_lie]
  simp only [evalLie_apply]
  rw [F.adaptedGradedPolynomialLie_unit_eval,
    ← F.reducedSquareCoefficientMap_relative (fun _ : Unit => 1) (fun _ => Nat.zero_lt_one) p,
    F.reducedSquareGradedDifference_unit]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.GradedTopCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

local notation "ωQ" => (fun i : QuotientTopBasisIndex s ω => ω (Subtype.val i))
local notation "bQ" => F.quotientTop.associatedGradedBasis
  (F.quotientTopBasis e ω hF) ωQ (F.quotientTopBasis_layers e ω hF)
local notation "ωW" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)

theorem quotientTopGradedMap_coordinate (x : F.AssociatedGraded) (i : QuotientTopBasisIndex s ω) :
    (bQ).repr (F.quotientTopGradedMap x) i = (F.associatedGradedBasis e ω hF).repr x i.val := by
  classical
  have he : ((bQ).coord i).comp F.quotientTopGradedMap.toLinearMap =
      (F.associatedGradedBasis e ω hF).coord i.val := by
    apply (F.associatedGradedBasis e ω hF).ext
    intro j
    change (bQ).repr (F.associatedGradedMap F.quotientTop (lieQuotientMap (F.layerIdeal (s + 1)))
      (fun _ _ hx => F.quotientLie_mem _ le_rfl hx) (F.associatedGradedBasis e ω hF j)) i =
      (F.associatedGradedBasis e ω hF).repr (F.associatedGradedBasis e ω hF j) i.val
    rw [F.associatedGradedMap_basis_repr F.quotientTop e ω hF
      (F.quotientTopBasis e ω hF) ωQ (F.quotientTopBasis_layers e ω hF)
      (lieQuotientMap (F.layerIdeal (s + 1))) (fun _ _ hx => F.quotientLie_mem _ le_rfl hx),
      F.quotientTopBasis_repr_mk, Basis.repr_self, Basis.repr_self]
    by_cases hj : j = i.val <;> simp [hj]
  exact DFunLike.congr_fun he x

noncomputable def quotientTopGradedSection : F.quotientTop.AssociatedGraded →ₗ[ℚ] F.AssociatedGraded :=
  (bQ).constr ℚ (fun i => F.associatedGradedBasis e ω hF i.val)

@[simp] theorem quotientTopGradedSection_basis (i : QuotientTopBasisIndex s ω) :
    F.quotientTopGradedSection e ω hF ((bQ) i) = F.associatedGradedBasis e ω hF i.val :=
  Basis.constr_basis _ _ _ i

theorem quotientTopGradedSection_coordinate (x : F.quotientTop.AssociatedGraded)
    (i : QuotientTopBasisIndex s ω) :
    (F.associatedGradedBasis e ω hF).repr (F.quotientTopGradedSection e ω hF x) i.val = (bQ).repr x i := by
  classical
  have he : ((F.associatedGradedBasis e ω hF).coord i.val).comp (F.quotientTopGradedSection e ω hF) =
      (bQ).coord i := by
    apply (bQ).ext
    intro j
    change (F.associatedGradedBasis e ω hF).repr (F.quotientTopGradedSection e ω hF ((bQ) j)) i.val =
      (bQ).repr ((bQ) j) i
    rw [F.quotientTopGradedSection_basis, Basis.repr_self, Basis.repr_self]
    simp [Finsupp.single_apply, Subtype.ext_iff]
  exact DFunLike.congr_fun he x

theorem quotientTopGradedSection_coordinate_zero (x : F.quotientTop.AssociatedGraded)
    (i : ι) (hi : s + 1 ≤ ω i) :
    (F.associatedGradedBasis e ω hF).repr (F.quotientTopGradedSection e ω hF x) i = 0 := by
  classical
  have he : ((F.associatedGradedBasis e ω hF).coord i).comp (F.quotientTopGradedSection e ω hF) = 0 := by
    apply (bQ).ext
    intro j
    change (F.associatedGradedBasis e ω hF).repr (F.quotientTopGradedSection e ω hF ((bQ) j)) i = 0
    rw [F.quotientTopGradedSection_basis, Basis.repr_self]
    apply Finsupp.single_eq_of_ne
    exact fun hij => j.property (hij ▸ hi)
  exact DFunLike.congr_fun he x

theorem quotientTopGradedSection_rightInverse (x : F.quotientTop.AssociatedGraded) :
    F.quotientTopGradedMap (F.quotientTopGradedSection e ω hF x) = x := by
  apply (bQ).repr.injective
  ext i
  rw [F.quotientTopGradedMap_coordinate, F.quotientTopGradedSection_coordinate]

theorem quotientTopGradedMap_kernel :
    LinearMap.ker F.quotientTopGradedMap.toLinearMap =
      Submodule.span ℚ (F.associatedGradedBasis e ω hF '' {i | s + 1 ≤ ω i}) := by
  ext x
  rw [basis_mem_span_image_iff]
  constructor
  · intro hx i hi
    have he := congrArg (fun y => (bQ).repr y ⟨i, hi⟩) (show F.quotientTopGradedMap x = 0 from hx)
    simpa only [F.quotientTopGradedMap_coordinate, map_zero, Finsupp.zero_apply] using he
  · intro hx
    change F.quotientTopGradedMap x = 0
    apply (bQ).repr.injective
    ext i
    rw [F.quotientTopGradedMap_coordinate, map_zero, Finsupp.zero_apply]
    exact hx i.val i.property

theorem reducedSquareGradedSndMap_coordinate (x : F.squareFiltration.quotientTop.AssociatedGraded)
    (i : QuotientTopBasisIndex s ω) :
    (bQ).repr (F.reducedSquareGradedSndMap x) i = (bW).repr x (reducedSquareDiagonalIndex s ω i) := by
  rw [F.quotientTop.associatedGradedBasis_repr, F.squareFiltration.quotientTop.associatedGradedBasis_repr]
  exact F.reducedSquareSndSymbolMap_repr e ω hF (fun _ : Unit => 1) x
    ⟨(unitMonomial (ω i.val), i), weight_unitMonomial (ω i.val)⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealGradedFastCoefficientKernel
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

local notation "ωW" => (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val a))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)

noncomputable def fastGradedRelativeKernel
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded) :
    Submodule ℚ F.squareFiltration.quotientTop.AssociatedGraded :=
  W.toSubmodule ⊓ F.reducedSquareGradedSndMap.ker.toSubmodule

noncomputable def fullFastGradedRelative
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded) :
    Submodule ℚ F.AssociatedGraded :=
  (F.fastGradedRelativeKernel W).map (F.reducedSquareGradedDifference e ω hF)

variable (w : σ → ℕ) (hw : ∀ i, 0 < w i)
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

theorem firstCoefficientFastSubmodule_graded_coefficients (x : F.FirstCoefficientModule w)
    (hx : x ∈ F.firstCoefficientFastSubmodule w hw (F.fastPointwiseSquare e ω hF w W).toSubmodule) :
    ∀ α, coefficients (F.firstCoefficientGradedPolynomial e ω hF w x) α ∈
      F.fullFastGradedRelative e ω hF W := by
  rw [F.firstCoefficientFastSubmodule_eq_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  intro α
  rw [F.firstCoefficientGradedPolynomial_reducedSquare_coefficient]
  refine ⟨coefficients (F.squareFiltration.quotientTop.gradedSymbolPolynomial
    (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) w y) α, ?_, rfl⟩
  constructor
  · exact (F.squareFiltration.quotientTop.mem_symbolPointwiseSubalgebra_iff
      (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) w W y).mp hy.1 α
  · change F.reducedSquareGradedSndMap _ = 0
    rw [F.reducedSquareGradedSnd_coefficient]
    have hz : F.reducedSquareSndSymbolMap w y = 0 := hy.2
    simp only [hz, map_zero, Finsupp.zero_apply]

theorem firstCoefficientFastSubmodule_iff_graded
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule) (x : F.FirstCoefficientModule w) :
    x ∈ F.firstCoefficientFastSubmodule w hw (F.fastPointwiseSquare e ω hF w W).toSubmodule ↔
      ∀ α, coefficients (F.firstCoefficientGradedPolynomial e ω hF w x) α ∈
        F.fullFastGradedRelative e ω hF W := by
  classical
  constructor
  · exact F.firstCoefficientFastSubmodule_graded_coefficients e ω hF w hw W x
  · intro hx
    have hex (α : σ →₀ ℕ) : ∃ y, y ∈ F.fastGradedRelativeKernel W ∧
        F.reducedSquareGradedDifference e ω hF y =
          coefficients (F.firstCoefficientGradedPolynomial e ω hF w x) α := hx α
    choose y hy hey using hex
    let q (α : σ →₀ ℕ) : F.FirstCoefficientModule w :=
      F.reducedSquareCoefficientMap w (F.squareFiltration.quotientTop.homogeneousSymbolLift
        (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) w α (y α))
    have hq (α : σ →₀ ℕ) : q α ∈
        F.firstCoefficientFastSubmodule w hw (F.fastPointwiseSquare e ω hF w W).toSubmodule := by
      rw [F.firstCoefficientFastSubmodule_eq_image]
      refine ⟨F.squareFiltration.quotientTop.homogeneousSymbolLift
        (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) w α (y α), ?_, rfl⟩
      constructor
      · exact F.squareFiltration.quotientTop.homogeneousSymbolLift_mem_pointwise
          (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF) w W hW α (y α) (hy α).1
      · change F.reducedSquareSndSymbolMap w _ = 0
        rw [F.reducedSquareSnd_homogeneousSymbolLift]
        have hz : F.reducedSquareGradedSndMap (y α) = 0 := (hy α).2
        rw [hz, map_zero]
    have hp (α : σ →₀ ℕ) : F.firstCoefficientGradedPolynomial e ω hF w (q α) =
        monomial α (coefficients (F.firstCoefficientGradedPolynomial e ω hF w x) α) := by
      dsimp only [q]
      rw [F.firstCoefficientGradedPolynomial_reducedSquare_homogeneous, hey,
        F.firstCoefficientGradedPolynomial_homogeneous]
    have he : (∑ α ∈ (coefficients (F.firstCoefficientGradedPolynomial e ω hF w x)).support, q α) = x := by
      apply F.firstCoefficientGradedPolynomial_injective e ω hF w
      rw [map_sum]
      simp_rw [hp]
      exact sum_monomial_coefficients _
    rw [← he]
    exact Submodule.sum_mem _ (fun α _ => hq α)

noncomputable def firstCoefficientGradedQuotientMap :
    F.FirstCoefficientModule w →ₗ[ℚ] VectorPolynomial σ ℚ
      (F.AssociatedGraded ⧸ F.fullFastGradedRelative e ω hF W) :=
  (VectorPolynomial.map (F.fullFastGradedRelative e ω hF W).mkQ).comp
    (F.firstCoefficientGradedPolynomial e ω hF w)

theorem firstCoefficientFastSubmodule_eq_gradedKernel
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule) :
    F.firstCoefficientFastSubmodule w hw (F.fastPointwiseSquare e ω hF w W).toSubmodule =
      LinearMap.ker (F.firstCoefficientGradedQuotientMap e ω hF w W) := by
  ext x
  rw [F.firstCoefficientFastSubmodule_iff_graded e ω hF w hw W hW]
  change (∀ α, coefficients (F.firstCoefficientGradedPolynomial e ω hF w x) α ∈
    F.fullFastGradedRelative e ω hF W) ↔ F.firstCoefficientGradedQuotientMap e ω hF w W x = 0
  constructor
  · intro hx
    apply coefficients.injective
    ext α
    change coefficients (VectorPolynomial.map (F.fullFastGradedRelative e ω hF W).mkQ
      (F.firstCoefficientGradedPolynomial e ω hF w x)) α = _
    rw [coefficients_map, map_zero, Finsupp.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hx α)
  · intro hx α
    have hc := congrArg (fun p => coefficients p α) hx
    change coefficients (VectorPolynomial.map (F.fullFastGradedRelative e ω hF W).mkQ
      (F.firstCoefficientGradedPolynomial e ω hF w x)) α = _ at hc
    rw [coefficients_map, map_zero, Finsupp.zero_apply] at hc
    exact (Submodule.Quotient.mk_eq_zero _).mp hc

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (w : σ → ℕ) (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val a))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)

theorem realFirstCoefficientGradedQuotient_coefficient (x : ℝ ⊗[ℚ] F.FirstCoefficientModule w)
    (α : σ →₀ ℕ) :
    coefficients (realificationLinearEquiv
      ((F.firstCoefficientGradedQuotientMap e ω hF w W).baseChange ℝ x)) α =
        (F.fullFastGradedRelative e ω hF W).mkQ.baseChange ℝ
          (coefficients (F.realFirstCoefficientGradedPolynomial e ω hF w
            (F.firstCoefficientRealEquiv w x)) α) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, coefficients_realificationLinearEquiv_tmul,
      F.realFirstCoefficientGradedPolynomial_tmul, LinearMap.baseChange_tmul]
    change a ⊗ₜ[ℚ] coefficients (VectorPolynomial.map (F.fullFastGradedRelative e ω hF W).mkQ
      (F.firstCoefficientGradedPolynomial e ω hF w x)) α = _
    rw [coefficients_map]

theorem realFirstCoefficientFastSubmodule_iff_graded (hw : ∀ i, 0 < w i)
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule) (x : F.RealFirstCoefficientModule w) :
    x ∈ F.realFirstCoefficientFastSubmodule w hw (F.fastPointwiseSquare e ω hF w W).toSubmodule ↔
      ∀ α, coefficients (F.realFirstCoefficientGradedPolynomial e ω hF w x) α ∈
        (F.fullFastGradedRelative e ω hF W).baseChange ℝ := by
  obtain ⟨y, rfl⟩ := (F.firstCoefficientRealEquiv w).surjective x
  have hmem : F.firstCoefficientRealEquiv w y ∈
      F.realFirstCoefficientFastSubmodule w hw (F.fastPointwiseSquare e ω hF w W).toSubmodule ↔
      y ∈ (F.firstCoefficientFastSubmodule w hw (F.fastPointwiseSquare e ω hF w W).toSubmodule).baseChange ℝ := by
    constructor
    · rintro ⟨z, hz, he⟩
      have hzy : z = y := (F.firstCoefficientRealEquiv w).injective he
      rwa [hzy] at hz
    · intro hy
      exact ⟨y, hy, rfl⟩
  rw [hmem, F.firstCoefficientFastSubmodule_eq_gradedKernel e ω hF w hw W hW, realification_ker]
  change (F.firstCoefficientGradedQuotientMap e ω hF w W).baseChange ℝ y = 0 ↔ _
  rw [realificationLinearEquiv_eq_zero_iff]
  have hker : (F.fullFastGradedRelative e ω hF W).baseChange ℝ =
      LinearMap.ker ((F.fullFastGradedRelative e ω hF W).mkQ.baseChange ℝ) := by
    simpa only [Submodule.ker_mkQ] using
      realification_ker (F.fullFastGradedRelative e ω hF W).mkQ
  constructor
  · intro hy α
    rw [hker]
    change (F.fullFastGradedRelative e ω hF W).mkQ.baseChange ℝ _ = 0
    exact (F.realFirstCoefficientGradedQuotient_coefficient e ω hF w W y α).symm.trans (hy α)
  · intro hy α
    have h := hy α
    rw [hker] at h
    exact (F.realFirstCoefficientGradedQuotient_coefficient e ω hF w W y α).trans h

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FullFastHorizontalSpanning
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

noncomputable def gradedLayerOneProjection : F.AssociatedGraded →ₗ[ℚ] (L ⧸ F.layer 2) :=
  (F.layer 2).mkQ.comp
    (e.repr.symm.toLinearMap.comp (F.associatedGradedBasis e ω hF).repr.toLinearMap)

theorem gradedLayerOneProjection_coordinate (x : F.AssociatedGraded) (i : LayerOneBasisIndex ω) :
    (F.layerOneBasis e ω hF).repr (F.gradedLayerOneProjection e ω hF x) i =
      (F.associatedGradedBasis e ω hF).repr x i.val := by
  change (F.layerOneBasis e ω hF).repr
    ((F.layer 2).mkQ (e.repr.symm ((F.associatedGradedBasis e ω hF).repr x))) i = _
  rw [F.layerOneBasis_repr_mk, LinearEquiv.apply_symm_apply]

theorem layerOneGradedMap_coordinate (x : L ⧸ F.layer 2) (i : LayerOneBasisIndex ω) :
    (F.associatedGradedBasis e ω hF).repr (F.layerOneGradedMap e ω hF x) i.val =
      (F.layerOneBasis e ω hF).repr x i := by
  obtain ⟨v, rfl⟩ := (F.layer 2).mkQ_surjective x
  rw [F.layerOneGradedMap_mk, F.gradedPieceProjection_coordinate, F.layerOneBasis_repr_mk]
  have hpos := F.adaptedBasis_weight_pos e ω hF i.val
  have hnot := i.property
  rw [ite_eq_left (show ω i.val = 1 by omega)]

theorem gradedLayerOneProjection_rightInverse (x : L ⧸ F.layer 2) :
    F.gradedLayerOneProjection e ω hF (F.layerOneGradedMap e ω hF x) = x := by
  apply (F.layerOneBasis e ω hF).repr.injective
  ext i
  rw [F.gradedLayerOneProjection_coordinate, F.layerOneGradedMap_coordinate]

theorem layerOneGradedMap_projection (x : F.AssociatedGraded) :
    F.layerOneGradedMap e ω hF (F.gradedLayerOneProjection e ω hF x) =
      basisGradeProjection (F.associatedGradedBasis e ω hF) ω 1 x := by
  apply (F.associatedGradedBasis e ω hF).repr.injective
  ext i
  change (F.associatedGradedBasis e ω hF).repr
    (F.gradedPieceProjection e ω hF 1 (supportedQuotientSection e (F.layer 2) {i | 2 ≤ ω i}
      (hF 2) (F.gradedLayerOneProjection e ω hF x))) i = _
  rw [F.gradedPieceProjection_coordinate, basisGradeProjection_repr]
  by_cases hi : ω i = 1
  · rw [ite_eq_left hi, ite_eq_left hi]
    have hni : ¬2 ≤ ω i := by omega
    rw [supportedQuotientSection_coordinate e (F.layer 2) {i | 2 ≤ ω i}
      (hF 2) _ ⟨i, hni⟩]
    exact F.gradedLayerOneProjection_coordinate e ω hF x ⟨i, hni⟩
  · rw [ite_eq_right hi, ite_eq_right hi]

theorem layerOneGradedSubmodule_eq_image (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω U.toSubmodule) :
    F.layerOneGradedSubmodule e ω hF U = U.toSubmodule.map (F.gradedLayerOneProjection e ω hF) := by
  ext x
  constructor
  · intro hx
    exact ⟨F.layerOneGradedMap e ω hF x, hx, F.gradedLayerOneProjection_rightInverse e ω hF x⟩
  · rintro ⟨v, hv, rfl⟩
    change F.layerOneGradedMap e ω hF (F.gradedLayerOneProjection e ω hF v) ∈ U
    rw [F.layerOneGradedMap_projection]
    exact hU 1 v hv

theorem gradedLayerOneProjection_spanning (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis e ω hF) ω U.toSubmodule)
    (v : κ → F.AssociatedGraded) (hv : Submodule.span ℚ (Set.range v) = U.toSubmodule) :
    Submodule.span ℚ (Set.range (fun j => F.gradedLayerOneProjection e ω hF (v j))) =
      F.layerOneGradedSubmodule e ω hF U := by
  rw [F.layerOneGradedSubmodule_eq_image e ω hF U hU, ← hv, Submodule.map_span, ← Set.range_comp]
  rfl

theorem gradedLayerOneProjection_height (x : F.AssociatedGraded) {H : ℕ}
    (hx : ∀ i, RationalHeightLE ((F.associatedGradedBasis e ω hF).repr x i) H) :
    ∀ i, RationalHeightLE ((F.layerOneBasis e ω hF).repr (F.gradedLayerOneProjection e ω hF x) i) H := by
  intro i
  rw [F.gradedLayerOneProjection_coordinate]
  exact hx i.val

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

local notation "bG" => F.associatedGradedBasis e ω hF

theorem layerOneGradedMap_injective : Function.Injective (F.layerOneGradedMap e ω hF) := by
  intro x y hxy
  have h := congrArg (F.gradedLayerOneProjection e ω hF) hxy
  simpa only [F.gradedLayerOneProjection_rightInverse] using h

theorem layerOneGradedMap_pure (x : L ⧸ F.layer 2) :
    basisGradeProjection bG ω 1 (F.layerOneGradedMap e ω hF x) = F.layerOneGradedMap e ω hF x := by
  rw [← F.layerOneGradedMap_projection, F.gradedLayerOneProjection_rightInverse]

theorem layerOneGradedMap_coordinate_zero (x : L ⧸ F.layer 2) (i : ι) (hi : ω i ≠ 1) :
    (bG).repr (F.layerOneGradedMap e ω hF x) i = 0 := by
  have h := congrArg (fun y => (bG).repr y i) (F.layerOneGradedMap_pure e ω hF x)
  rw [basisGradeProjection_repr, ite_eq_right hi] at h
  exact h.symm

theorem layerOneGradedMap_height (x : L ⧸ F.layer 2) {H : ℕ} (hH : 1 ≤ H)
    (hx : ∀ i, RationalHeightLE ((F.layerOneBasis e ω hF).repr x i) H) :
    ∀ i, RationalHeightLE ((bG).repr (F.layerOneGradedMap e ω hF x) i) H := by
  intro i
  by_cases hi : ω i = 1
  · have hni : ¬ 2 ≤ ω i := by omega
    rw [F.layerOneGradedMap_coordinate e ω hF x ⟨i, hni⟩]
    exact hx ⟨i, hni⟩
  · rw [F.layerOneGradedMap_coordinate_zero e ω hF x i hi]
    exact rationalHeightLE_zero hH

theorem realLayerOneGradedMap_pure (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :
    basisGradeProjection ((bG).baseChange ℝ) ω 1 ((F.layerOneGradedMap e ω hF).baseChange ℝ x) =
      (F.layerOneGradedMap e ω hF).baseChange ℝ x := by
  change basisCoordinateProjection ((bG).baseChange ℝ) {i | ω i = 1}
    ((F.layerOneGradedMap e ω hF).baseChange ℝ x) = _
  rw [← basisCoordinateProjection_baseChange]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    exact congrArg (fun y => a ⊗ₜ[ℚ] y) (F.layerOneGradedMap_pure e ω hF x)

noncomputable def gradedHorizontalKernel (K : Submodule ℚ (L ⧸ F.layer 2)) :
    Submodule ℚ F.AssociatedGraded := K.map (F.layerOneGradedMap e ω hF)

noncomputable def gradedHorizontalKernelEquiv (K : Submodule ℚ (L ⧸ F.layer 2)) :
    K ≃ₗ[ℚ] F.gradedHorizontalKernel e ω hF K :=
  Submodule.equivMapOfInjective (F.layerOneGradedMap e ω hF) (F.layerOneGradedMap_injective e ω hF) K

noncomputable def gradedHorizontalKernelBasis (K : Submodule ℚ (L ⧸ F.layer 2)) (b : Basis κ ℚ K) :
    Basis κ ℚ (F.gradedHorizontalKernel e ω hF K) := b.map (F.gradedHorizontalKernelEquiv e ω hF K)

theorem gradedHorizontalKernelBasis_coe (K : Submodule ℚ (L ⧸ F.layer 2)) (b : Basis κ ℚ K) (i : κ) :
    (F.gradedHorizontalKernelBasis e ω hF K b i : F.AssociatedGraded) =
      F.layerOneGradedMap e ω hF (b i : L ⧸ F.layer 2) := by
  rw [gradedHorizontalKernelBasis, Basis.map_apply]
  rfl

theorem gradedHorizontalKernel_real_mem (K : Submodule ℚ (L ⧸ F.layer 2))
    (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2)) (hx : x ∈ K.baseChange ℝ) :
    (F.layerOneGradedMap e ω hF).baseChange ℝ x ∈ (F.gradedHorizontalKernel e ω hF K).baseChange ℝ := by
  rw [gradedHorizontalKernel, realification_map]
  exact ⟨x, hx, rfl⟩

theorem gradedHorizontalKernel_real_pure (K : Submodule ℚ (L ⧸ F.layer 2))
    (x : ℝ ⊗[ℚ] F.AssociatedGraded) (hx : x ∈ (F.gradedHorizontalKernel e ω hF K).baseChange ℝ) :
    basisGradeProjection ((bG).baseChange ℝ) ω 1 x = x := by
  rw [gradedHorizontalKernel, realification_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact F.realLayerOneGradedMap_pure e ω hF y

theorem gradedHorizontalKernelBasis_height (K : Submodule ℚ (L ⧸ F.layer 2)) (b : Basis κ ℚ K)
    {H : ℕ} (hH : 1 ≤ H)
    (hb : ∀ j i, RationalHeightLE ((F.layerOneBasis e ω hF).repr (b j : L ⧸ F.layer 2) i) H) :
    ∀ j i, RationalHeightLE ((bG).repr (F.gradedHorizontalKernelBasis e ω hF K b j : F.AssociatedGraded) i) H := by
  intro j i
  rw [F.gradedHorizontalKernelBasis_coe]
  exact F.layerOneGradedMap_height e ω hF _ hH (hb j) i

theorem gradedHorizontalKernelBasis_span (K : Submodule ℚ (L ⧸ F.layer 2)) (b : Basis κ ℚ K) :
    Submodule.span ℚ (Set.range (fun j =>
      (F.gradedHorizontalKernelBasis e ω hF K b j : F.AssociatedGraded))) =
        F.gradedHorizontalKernel e ω hF K := by
  change Submodule.span ℚ (Set.range ((F.gradedHorizontalKernel e ω hF K).subtype ∘
    F.gradedHorizontalKernelBasis e ω hF K b)) = _
  rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem exists_gradedHorizontalKernel_quotient_basis [Fintype ι] [Fintype κ]
    (K : Submodule ℚ (L ⧸ F.layer 2)) (b : Basis κ ℚ K)
    {H : ℕ} (hH : 1 ≤ H)
    (hb : ∀ j i, RationalHeightLE ((F.layerOneBasis e ω hF).repr (b j : L ⧸ F.layer 2) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hk : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ H' : ℕ, 1 ≤ H' ∧ (H' : ℝ) ≤ Real.exp ((p + 2) ^ 7) ∧
      ∃ d : ℕ, d ≤ Fintype.card ι ∧
      ∃ f : Basis (Fin d) ℚ (F.AssociatedGraded ⧸ F.gradedHorizontalKernel e ω hF K),
        ∀ i j, RationalHeightLE (f.repr ((F.gradedHorizontalKernel e ω hF K).mkQ (bG j)) i) H' := by
  exact exists_submodule_quotient_basis_exp bG (F.gradedHorizontalKernel e ω hF K)
    (fun j => (F.gradedHorizontalKernelBasis e ω hF K b j : F.AssociatedGraded))
    (F.gradedHorizontalKernelBasis_span e ω hF K b) hH
    (F.gradedHorizontalKernelBasis_height e ω hF K b hH hb) hp hk hHp

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

abbrev TopGradedBasisIndex (s : ℕ) (ω : ι → ℕ) := {i : ι // s + 1 ≤ ω i}

local notation "ωW" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)

noncomputable def fullFastDiagonalGenerators
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded) :
    κ ⊕ TopGradedBasisIndex s ω → F.AssociatedGraded :=
  Sum.elim (fun j => F.quotientTopGradedSection e ω hF (F.reducedSquareGradedSndMap (v j)))
    (fun i => F.associatedGradedBasis e ω hF i.val)

theorem fullFastDiagonalGenerators_span
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule) :
    Submodule.span ℚ (Set.range (F.fullFastDiagonalGenerators e ω hF v)) =
      (F.fullFastGradedDiagonal W).toSubmodule := by
  have himage : Submodule.span ℚ (Set.range (fun j => F.reducedSquareGradedSndMap (v j))) =
      (F.fastGradedDiagonal W).toSubmodule := by
    change _ = W.toSubmodule.map F.reducedSquareGradedSndMap.toLinearMap
    rw [← hv, Submodule.map_span, ← Set.range_comp]
    rfl
  have hker : Submodule.span ℚ (Set.range (fun i : TopGradedBasisIndex s ω =>
      F.associatedGradedBasis e ω hF i.val)) = LinearMap.ker F.quotientTopGradedMap.toLinearMap := by
    rw [F.quotientTopGradedMap_kernel e ω hF]
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  exact split_preimage_spanning F.quotientTopGradedMap.toLinearMap
    (F.quotientTopGradedSection e ω hF) (F.quotientTopGradedSection_rightInverse e ω hF)
    (F.fastGradedDiagonal W).toSubmodule (fun j => F.reducedSquareGradedSndMap (v j)) himage
    (fun i : TopGradedBasisIndex s ω => F.associatedGradedBasis e ω hF i.val) hker

theorem fullFastDiagonalGenerators_height
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H) :
    ∀ j i, RationalHeightLE ((F.associatedGradedBasis e ω hF).repr
      (F.fullFastDiagonalGenerators e ω hF v j) i) H := by
  intro j i
  cases j with
  | inl j =>
    change RationalHeightLE ((F.associatedGradedBasis e ω hF).repr
      (F.quotientTopGradedSection e ω hF (F.reducedSquareGradedSndMap (v j))) i) H
    by_cases hi : s + 1 ≤ ω i
    · rw [F.quotientTopGradedSection_coordinate_zero e ω hF _ i hi]
      exact rationalHeightLE_zero hH
    · rw [F.quotientTopGradedSection_coordinate e ω hF _ ⟨i, hi⟩,
        F.reducedSquareGradedSndMap_coordinate]
      exact hv j _
  | inr j =>
    exact (basis_repr_height_one (F.associatedGradedBasis e ω hF) j.val i).mono hH

theorem fullFastDiagonalGenerators_card [Fintype κ] [Fintype ι] :
    Fintype.card (κ ⊕ TopGradedBasisIndex s ω) ≤ Fintype.card κ + Fintype.card ι := by
  rw [Fintype.card_sum]
  exact Nat.add_le_add_left (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) _

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct Matrix

variable {ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

local notation "ωW" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)

noncomputable def fullFastHorizontalGenerators
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded) :
    κ ⊕ TopGradedBasisIndex s ω → L ⧸ F.layer 2 :=
  fun j => F.gradedLayerOneProjection e ω hF (F.fullFastDiagonalGenerators e ω hF v j)

theorem fullFastHorizontalGenerators_span
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule) :
    Submodule.span ℚ (Set.range (F.fullFastHorizontalGenerators e ω hF v)) =
      F.layerOneGradedSubmodule e ω hF (F.fullFastGradedDiagonal W) :=
  F.gradedLayerOneProjection_spanning e ω hF (F.fullFastGradedDiagonal W)
    (F.fullFastGradedDiagonal_graded e ω hF W hW) (F.fullFastDiagonalGenerators e ω hF v)
    (F.fullFastDiagonalGenerators_span e ω hF W v hv)

theorem fullFastHorizontalGenerators_height
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H) :
    ∀ j i, RationalHeightLE ((F.layerOneBasis e ω hF).repr
      (F.fullFastHorizontalGenerators e ω hF v j) i) H := by
  intro j
  exact F.gradedLayerOneProjection_height e ω hF (F.fullFastDiagonalGenerators e ω hF v j)
    (F.fullFastDiagonalGenerators_height e ω hF v hH hv j)

noncomputable def fullFastHorizontalMatrix
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded) :
    Matrix (LayerOneBasisIndex ω) (κ ⊕ TopGradedBasisIndex s ω) ℚ :=
  fun i j => (F.layerOneBasis e ω hF).repr (F.fullFastHorizontalGenerators e ω hF v j) i

theorem fullFastHorizontalMatrix_height
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H) :
    ∀ i j, RationalHeightLE (F.fullFastHorizontalMatrix e ω hF v i j) H := by
  intro i j
  exact F.fullFastHorizontalGenerators_height e ω hF v hH hv j i

noncomputable def fullFastHorizontalCoordinates [Fintype ι]
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded) :
    Submodule ℝ (LayerOneBasisIndex ω → ℝ) :=
  ((F.layerOneGradedSubmodule e ω hF (F.fullFastGradedDiagonal W)).baseChange ℝ).map
    ((F.layerOneBasis e ω hF).baseChange ℝ).equivFun.toLinearMap

theorem mem_fullFastHorizontalCoordinates [Fintype ι]
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (x : ℝ ⊗[ℚ] (L ⧸ F.layer 2)) :
    ((F.layerOneBasis e ω hF).baseChange ℝ).equivFun x ∈
        F.fullFastHorizontalCoordinates e ω hF W ↔
      x ∈ (F.layerOneGradedSubmodule e ω hF (F.fullFastGradedDiagonal W)).baseChange ℝ := by
  rw [fullFastHorizontalCoordinates, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

theorem fullFastHorizontalMatrix_span [Fintype ι]
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule) :
    Submodule.span ℝ (Set.range ((F.fullFastHorizontalMatrix e ω hF v).map (Rat.castHom ℝ)).col) =
      F.fullFastHorizontalCoordinates e ω hF W := by
  have hspan : Submodule.span ℝ (Set.range (fun j => (1 : ℝ) ⊗ₜ[ℚ]
      F.fullFastHorizontalGenerators e ω hF v j)) =
      (F.layerOneGradedSubmodule e ω hF (F.fullFastGradedDiagonal W)).baseChange ℝ := by
    rw [← F.fullFastHorizontalGenerators_span e ω hF W hW v hv,
      Submodule.baseChange_span, ← Set.range_comp]
    rfl
  rw [fullFastHorizontalCoordinates, ← hspan, Submodule.map_span, ← Set.range_comp]
  congr 1
  apply congrArg Set.range
  funext j i
  change ((F.layerOneBasis e ω hF).repr (F.fullFastHorizontalGenerators e ω hF v j) i : ℝ) =
    ((F.layerOneBasis e ω hF).baseChange ℝ).repr
      ((1 : ℝ) ⊗ₜ[ℚ] F.fullFastHorizontalGenerators e ω hF v j) i
  rw [Basis.baseChange_repr_tmul]
  simp only [Rat.smul_def, mul_one]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.GradedPolynomialSymbolInverse
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

section General

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem realAdaptedShiftedGradedPolynomial_coefficient (k : ℕ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) (α : σ →₀ ℕ) :
    coefficients (F.realAdaptedShiftedGradedPolynomial e ω hF w k x) α =
      (F.gradedPieceProjection e ω hF (Finsupp.weight w α + k)).baseChange ℝ
        (coefficients (F.realAdaptedPolynomialMap w x) α) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul a x =>
    rw [F.realAdaptedShiftedGradedPolynomial_tensor, LinearMap.baseChange_tmul,
      realificationRealLinearEquiv_apply, coefficients_realificationLinearEquiv_tmul,
      F.adaptedShiftedGradedPolynomial_apply, F.shiftedGradedPolynomial_coefficient,
      F.realAdaptedPolynomialMap_coefficient_tmul, LinearMap.baseChange_tmul]

theorem realAdaptedGradedPolynomialLie_coefficient
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) (α : σ →₀ ℕ) :
    coefficients (F.realAdaptedGradedPolynomialLie e ω hF w x) α =
      (F.gradedPieceProjection e ω hF (Finsupp.weight w α)).baseChange ℝ
        (coefficients (F.realAdaptedPolynomialMap w x) α) := by
  rw [F.realAdaptedGradedPolynomialLie_apply, F.realAdaptedShiftedGradedPolynomial_coefficient]
  simp only [Nat.add_zero]

theorem realAdaptedGradedPolynomialLie_graded (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    F.realAdaptedGradedPolynomialLie e ω hF w x ∈
      gradedPolynomialSubmodule ((F.associatedGradedBasis e ω hF).baseChange ℝ) ω w := by
  rw [F.realAdaptedGradedPolynomialLie_symbol]
  exact F.realGradedSymbolPolynomial_mem_gradedPolynomialSubmodule e ω hF w _

theorem realAdaptedGradedPolynomialLie_constant (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    coefficients (F.realAdaptedGradedPolynomialLie e ω hF w x) 0 = 0 := by
  rw [F.realAdaptedGradedPolynomialLie_symbol]
  apply ((F.associatedGradedBasis e ω hF).baseChange ℝ).repr.injective
  ext i
  have hi : Finsupp.weight w (0 : σ →₀ ℕ) ≠ ω i := by
    rw [map_zero]
    exact Nat.ne_of_lt (F.adaptedBasis_weight_pos e ω hF i)
  simpa only [map_zero, Finsupp.zero_apply] using
    F.realGradedSymbolPolynomial_coordinate_of_ne e ω hF w
      (realificationLieHom (F.polynomialSymbolMap w) x) 0 i hi

omit w in
theorem realAdaptedGradedPolynomialLie_linear
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1)) (i : σ) :
    coefficients (F.realAdaptedGradedPolynomialLie e ω hF (fun _ : σ => 1) x)
        (Finsupp.single i 1) =
      (F.layerOneGradedMap e ω hF).baseChange ℝ ((F.layer 2).mkQ.baseChange ℝ
        (coefficients (F.realAdaptedPolynomialMap (fun _ : σ => 1) x) (Finsupp.single i 1))) := by
  rw [F.realAdaptedGradedPolynomialLie_coefficient, F.realLayerOneGradedMap_mk]
  simp only [Finsupp.weight_single, one_smul]

omit w in
theorem realAdaptedGradedPolynomialLie_horizontal_mem
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra (fun _ : σ => 1))
    (K : Submodule ℝ (ℝ ⊗[ℚ] F.AssociatedGraded))
    (hK : ∀ i, (F.layerOneGradedMap e ω hF).baseChange ℝ ((F.layer 2).mkQ.baseChange ℝ
      (coefficients (F.realAdaptedPolynomialMap (fun _ : σ => 1) x) (Finsupp.single i 1))) ∈ K)
    (α : σ →₀ ℕ) :
    basisGradeProjection ((F.associatedGradedBasis e ω hF).baseChange ℝ) ω 1
      (coefficients (F.realAdaptedGradedPolynomialLie e ω hF (fun _ : σ => 1) x) α) ∈ K := by
  have hgraded := F.realAdaptedGradedPolynomialLie_graded e ω hF (fun _ : σ => 1) x
  by_cases hα : Finsupp.weight (fun _ : σ => (1 : ℕ)) α = 1
  · obtain hz | ⟨i, rfl⟩ := exponent_of_weight_le_one α hα.le
    · subst α
      simp only [map_zero] at hα
      omega
    · have hg := hgraded (Finsupp.single i 1)
      simp only [Finsupp.weight_single, one_smul, LinearMap.restrictScalars_apply] at hg
      rw [hg, F.realAdaptedGradedPolynomialLie_linear]
      exact hK i
  · have hz := gradedPolynomialSubmodule_projection_homogeneous
      ((F.associatedGradedBasis e ω hF).baseChange ℝ) ω (fun _ : σ => 1) _ hgraded 1 α hα
    simp only [coefficients_map, LinearMap.restrictScalars_apply] at hz
    rw [hz]
    exact K.zero_mem

end General

variable {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

theorem realAdaptedGradedPolynomialLie_fullFast_mem
    (hW : BasisGradedSubmodule
      (F.squareFiltration.quotientTop.associatedGradedBasis (F.reducedSquareBasis e ω hF)
        (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF))
      (fun i => squareBasisWeight ω i.val) W.toSubmodule)
    (g : F.realFastDiagonalSubgroup (fun _ : σ => 1) (F.fastPointwiseSquare e ω hF (fun _ => 1) W))
    (α : σ →₀ ℕ) :
    coefficients (F.realAdaptedGradedPolynomialLie e ω hF (fun _ : σ => 1) g.val.coord) α ∈
      realificationLieSubalgebra (F.fullFastGradedDiagonal W) := by
  have hg : g.val ∈ F.realPointwisePolynomialSubgroup e ω hF (fun _ : σ => 1)
      (F.fullFastGradedDiagonal W) := by
    rw [F.fullFastPointwise_subgroup_eq e ω hF (fun _ => 1) (fun _ => Nat.zero_lt_one) W hW]
    exact g.property
  have hs := (F.mem_realPointwisePolynomialSubgroup e ω hF (fun _ => 1)
    (F.fullFastGradedDiagonal W) g.val).mp hg
  have hc := (F.mem_real_symbolPointwiseSubalgebra_iff_coefficients e ω hF (fun _ => 1)
    (F.fullFastGradedDiagonal W) _).mp hs α
  rw [F.realAdaptedGradedPolynomialLie_symbol]
  exact hc

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

section General

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem realAdaptedGradedPolynomialHom_coordinate
    (g : F.RealAdaptedPolynomialGroup w) (α : σ →₀ ℕ) (i : ι) :
    ((F.associatedGradedBasis e ω hF).baseChange ℝ).repr
      (coefficients (F.realAdaptedGradedPolynomialHom e ω hF w g).coord α) i =
        if ω i = Finsupp.weight w α then
          (e.baseChange ℝ).repr (coefficients (F.realAdaptedPolynomialMap w g.coord) α) i else 0 := by
  change ((F.associatedGradedBasis e ω hF).baseChange ℝ).repr
    (coefficients (F.realAdaptedGradedPolynomialLie e ω hF w g.coord) α) i = _
  rw [F.realAdaptedGradedPolynomialLie_coefficient, F.real_gradedPieceProjection_coordinate]

theorem realAdaptedGradedPolynomialHom_bound
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (g : F.RealAdaptedPolynomialGroup w) (hg : F.RealAdaptedCoefficientBound e ω hF w T M g.coord) :
    CoefficientBound ((F.associatedGradedBasis e ω hF).baseChange ℝ) T M
      (F.realAdaptedGradedPolynomialHom e ω hF w g).coord := by
  have hfull := (F.realAdaptedCoefficientBound_iff_formal e ω hF w T hT hM g.coord).mp hg
  intro α i
  rw [F.realAdaptedGradedPolynomialHom_coordinate]
  split_ifs
  · exact hfull α i
  · rw [abs_zero]
    exact div_nonneg hM (monomialScale_pos T hT α).le

theorem realAdaptedGradedPolynomialHom_grid (l : ℕ)
    (g : F.RealAdaptedPolynomialGroup w) (hg : F.RealAdaptedCoefficientGrid e ω hF w l g.coord) :
    CoefficientGrid ((F.associatedGradedBasis e ω hF).baseChange ℝ) l
      (F.realAdaptedGradedPolynomialHom e ω hF w g).coord := by
  classical
  intro α
  obtain ⟨a, ha⟩ := (F.realAdaptedCoefficientGrid_iff_formal e ω hF w l g.coord).mp hg α
  refine ⟨fun i => if ω i = Finsupp.weight w α then a i else 0, ?_⟩
  funext i
  change ((if ω i = Finsupp.weight w α then a i else 0 : ℤ) : ℝ) =
    (l : ℝ) * ((F.associatedGradedBasis e ω hF).baseChange ℝ).repr
      (coefficients (F.realAdaptedGradedPolynomialHom e ω hF w g).coord α) i
  rw [F.realAdaptedGradedPolynomialHom_coordinate]
  split_ifs
  · exact congrFun ha i
  · simp only [Int.cast_zero, mul_zero]

end General

variable {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

theorem realAdaptedGradedPolynomialHom_correction
    (hW : BasisGradedSubmodule
      (F.squareFiltration.quotientTop.associatedGradedBasis (F.reducedSquareBasis e ω hF)
        (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF))
      (fun i => squareBasisWeight ω i.val) W.toSubmodule)
    (g : F.realFastDiagonalSubgroup (fun _ : σ => 1) (F.fastPointwiseSquare e ω hF (fun _ => 1) W)) :
    F.associatedGradedFiltration.FormalCorrectionProperty (F.associatedGradedBasis e ω hF) ω
      (realificationLieSubalgebra (F.fullFastGradedDiagonal W))
      (F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g.val) :=
  ⟨F.realAdaptedGradedPolynomialLie_fullFast_mem e ω hF W hW g,
    F.realAdaptedGradedPolynomialLie_graded e ω hF (fun _ : σ => 1) g.val.coord,
    F.realAdaptedGradedPolynomialLie_constant e ω hF (fun _ : σ => 1) g.val.coord⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)

noncomputable def realSymbolOfGradedPolynomial
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded)) : F.RealPolynomialSymbol w :=
  ((F.polynomialSymbolBasis e ω hF w).baseChange ℝ).repr.symm
    (supportedCoordinates ((F.associatedGradedBasis e ω hF).baseChange ℝ)
      {z : (σ →₀ ℕ) × ι | Finsupp.weight w z.1 = ω z.2} P)

theorem realSymbolOfGradedPolynomial_coordinate
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded)) (z : SymbolBasisIndex w ω) :
    ((F.polynomialSymbolBasis e ω hF w).baseChange ℝ).repr
      (F.realSymbolOfGradedPolynomial e ω hF w P) z =
      ((F.associatedGradedBasis e ω hF).baseChange ℝ).repr (coefficients P z.val.1) z.val.2 := by
  rw [realSymbolOfGradedPolynomial, LinearEquiv.apply_symm_apply]
  rfl

theorem realGradedSymbolPolynomial_ofGradedPolynomial
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded))
    (hP : P ∈ gradedPolynomialSubmodule ((F.associatedGradedBasis e ω hF).baseChange ℝ) ω w) :
    F.realGradedSymbolPolynomial e ω hF w (F.realSymbolOfGradedPolynomial e ω hF w P) = P := by
  apply coefficients.injective
  ext α
  apply ((F.associatedGradedBasis e ω hF).baseChange ℝ).repr.injective
  ext i
  by_cases h : Finsupp.weight w α = ω i
  · exact (F.realGradedSymbolPolynomial_coordinate e ω hF w _ ⟨(α, i), h⟩).trans
      (F.realSymbolOfGradedPolynomial_coordinate e ω hF w P ⟨(α, i), h⟩)
  · rw [F.realGradedSymbolPolynomial_coordinate_of_ne e ω hF w _ α i h]
    have hi := congrArg (fun v => ((F.associatedGradedBasis e ω hF).baseChange ℝ).repr v i) (hP α)
    simp only [LinearMap.restrictScalars_apply] at hi
    rw [basisGradeProjection_repr, ite_eq_right (Ne.symm h)] at hi
    exact hi

noncomputable def realGradedSymbolPolynomialHom :
    F.RealPolynomialSymbolGroup w →*
      PolynomialGroup σ F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot :=
  NilpotentLieBCHGroup.map (F.realGradedSymbolPolynomial e ω hF w)

theorem realGradedSymbolPolynomialHom_injective :
    Function.Injective (F.realGradedSymbolPolynomialHom e ω hF w) := by
  intro x y h
  apply NilpotentLieBCHGroup.ext
  apply F.realGradedSymbolPolynomial_injective e ω hF w
  exact congrArg NilpotentLieBCHGroup.coord h

theorem exists_symbol_of_gradedPolynomial
    (P : PolynomialGroup σ F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot)
    (hP : P.coord ∈ gradedPolynomialSubmodule ((F.associatedGradedBasis e ω hF).baseChange ℝ) ω w) :
    ∃ x : F.RealPolynomialSymbolGroup w, F.realGradedSymbolPolynomialHom e ω hF w x = P := by
  refine ⟨⟨F.realSymbolOfGradedPolynomial e ω hF w P.coord⟩, ?_⟩
  apply NilpotentLieBCHGroup.ext
  exact F.realGradedSymbolPolynomial_ofGradedPolynomial e ω hF w P.coord hP

theorem realGradedSymbolPolynomialHom_native (g : F.RealAdaptedPolynomialGroup w) :
    F.realGradedSymbolPolynomialHom e ω hF w
      (F.realPolynomialSymbolHom e ω hF w (F.realAdaptedPolynomialGroupHom w g)) =
      F.realAdaptedGradedPolynomialHom e ω hF w g := by
  apply NilpotentLieBCHGroup.ext
  change F.realGradedSymbolPolynomial e ω hF w
    (F.realSymbolOfPolynomial e ω hF w (F.realAdaptedPolynomialMap w g.coord)) = _
  rw [F.realSymbolOfPolynomial_realAdaptedPolynomialMap]
  exact (F.realAdaptedGradedPolynomialLie_symbol e ω hF w g.coord).symm

theorem symbolSlowBound_of_gradedPolynomial (T : σ → ℝ) (M : ℝ) (x : F.RealPolynomialSymbolGroup w)
    (hx : CoefficientBound ((F.associatedGradedBasis e ω hF).baseChange ℝ) T M
      (F.realGradedSymbolPolynomialHom e ω hF w x).coord) : F.SymbolSlowBound e ω hF w T M x := by
  intro z
  rw [← F.realGradedSymbolPolynomial_coordinate e ω hF w x.coord z]
  exact hx z.val.1 z.val.2

theorem symbolRationalGrid_of_gradedPolynomial (l : ℕ) (x : F.RealPolynomialSymbolGroup w)
    (hx : CoefficientGrid ((F.associatedGradedBasis e ω hF).baseChange ℝ) l
      (F.realGradedSymbolPolynomialHom e ω hF w x).coord) : F.SymbolRationalGrid e ω hF w l x := by
  choose a ha using hx
  refine ⟨fun z => a z.val.1 z.val.2, ?_⟩
  funext z
  have hz := congrFun (ha z.val.1) z.val.2
  change (a z.val.1 z.val.2 : ℝ) = (l : ℝ) *
    ((F.associatedGradedBasis e ω hF).baseChange ℝ).repr
      (coefficients (F.realGradedSymbolPolynomial e ω hF w x.coord) z.val.1) z.val.2 at hz
  rw [F.realGradedSymbolPolynomial_coordinate e ω hF w x.coord z] at hz
  exact hz

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NativeFrozenMultidegreeNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound) (S : Finset σ)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.weightedSubalgebra (retainedCoordinateWeight S))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.weightedSubalgebra (retainedCoordinateWeight S))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.weightedSubalgebra (retainedCoordinateWeight S))]
  [T2Space (ℝ ⊗[ℚ] M.filtration.weightedSubalgebra (retainedCoordinateWeight S))]

theorem exists_frozen_niltest {n : ℕ}
    (E : RationalFilteredNilmanifold (M.filtration.weightedSubalgebra (retainedCoordinateWeight S))
      (multidegreeWeight (retainedCoordinateWeight S) bound) n)
    (hEF : E.filtration = M.filtration.weightedFiltration (retainedCoordinateWeight S))
    (hEL : E.lattice = D.lattice.comap
      (mapOfSteps (M.filtration.weightedSubalgebra (retainedCoordinateWeight S)).incl))
    (b : σ → ℤ) (p : M.filtration.realification.PolynomialOrbit)
    (u : D.Space → ℂ) (ℓ B : ℝ≥0)
    (hu : letI := D.metricSpace; LipschitzWith ℓ u) (hub : ∀ x, ‖u x‖ ≤ B)
    (a γ : D.RealGroup) (hγ : γ ∈ D.realLattice)
    (hfactor : M.filtration.realification.polynomialOrbitEval (freezeCoordinates S b 0) p = a * γ)
    (A : ℝ≥0) (hA : letI := D.metricSpace; LipschitzWith A (fun x : D.Space => a • x))
    (H : ℕ) (he : ∀ i k, RationalHeightLE (D.basis.repr (E.basis i : L) k) H) :
    ∃ T : E.Niltest (fun _ : S => 1), T.normBound = B ∧
      T.lipBound = ℓ * (A * coordinateLipschitzBound d n H) ∧
      E.filtration.realification.polynomialOrbitEval _ 0 T.orbit = 1 ∧
      ∀ x, T.eval x = u (QuotientGroup.mk
        (M.filtration.realification.polynomialOrbitEval (freezeCoordinates S b x) p)) := by
  let c := retainedCoordinateWeight S
  let K := M.filtration.weightedSubalgebra c
  let F := M.filtration.weightedFiltration c
  have hΓ : E.lattice ≤ D.lattice.comap (mapOfSteps K.incl) := by rw [hEL]
  let φ : E.RealGroup →* D.RealGroup := realificationMap
    (hnil := E.filtration.lowerCentralSeries_eq_bot) (hM := D.filtration.lowerCentralSeries_eq_bot) K.incl
  have hφ : E.realLattice ≤ D.realLattice.comap φ :=
    realificationMap_subgroup K.incl E.lattice D.lattice hΓ
  let π : E.Space → D.Space := cosetMap E.realLattice D.realLattice φ hφ
  have hπ : letI := E.metricSpace; letI := D.metricSpace
      LipschitzWith (coordinateLipschitzBound d n H) π := by
    let : MetricSpace (E.RealGroup ⧸ E.lattice.map realificationHom) :=
      realificationQuotientMetricSpace E.basis E.lattice E.grid E.grid_pos E.outer_grid
    let : MetricSpace (D.RealGroup ⧸ D.lattice.map realificationHom) :=
      realificationQuotientMetricSpace D.basis D.lattice D.grid D.grid_pos D.outer_grid
    exact (lipschitz_realificationMap_quotient E.basis D.basis K.incl E.lattice D.lattice hΓ
      E.grid D.grid E.grid_pos D.grid_pos E.outer_grid D.outer_grid H
      (fun k i => he i k)).weaken (by simp only [Fintype.card_fin]; exact le_rfl)
  obtain ⟨q, hq, hval⟩ := M.filtration.exists_real_normalized_frozen_orbit S b p a γ hfactor
  have hF : F.realification = E.filtration.realification := by rw [hEF]
  let qE := F.realification.orbitEquivOfEq hF (fun _ : S => 1) q
  have hqE (x : S → ℤ) : E.filtration.realification.polynomialOrbitEval _ x qE =
      F.realification.polynomialOrbitEval _ x q :=
    F.realification.orbitEquivOfEq_eval hF _ q x
  have hvalE (x : S → ℤ) : φ (E.filtration.realification.polynomialOrbitEval _ x qE) =
      a⁻¹ * M.filtration.realification.polynomialOrbitEval (freezeCoordinates S b x) p * γ⁻¹ := by
    rw [hqE]
    exact hval x
  let T : E.Niltest (fun _ : S => 1) :=
    { orbit := qE
      observable := fun x => u (a • π x)
      normBound := B
      lipBound := ℓ * (A * coordinateLipschitzBound d n H)
      norm_le := fun _ => hub _
      lipschitz := by
        let := E.metricSpace
        let := D.metricSpace
        exact hu.comp (hA.comp hπ) }
  refine ⟨T, rfl, rfl, (hqE 0).trans hq, ?_⟩
  intro x
  change u (a • π (QuotientGroup.mk
    (E.filtration.realification.polynomialOrbitEval _ x qE))) = _
  rw [show π (QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval _ x qE)) =
      QuotientGroup.mk (φ (E.filtration.realification.polynomialOrbitEval _ x qE)) from rfl, hvalE]
  simp only [MulAction.Quotient.smul_mk, smul_eq_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  exact congrArg u (QuotientGroup.mk_mul_of_mem _ (D.realLattice.inv_mem hγ))

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.NativeFormalPolynomialSystems
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val a))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "Wf" => F.fastPointwiseSquare e ω hF (fun _ : σ => 1) W
local notation "Kf" => F.realFirstCoefficientFastSubmodule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
  (F.reducedSquareFastRelativeSubmodule (fun _ : σ => 1) Wf)
local notation "φ" => F.realFirstCoefficientGradedPolynomial e ω hF (fun _ : σ => 1)
local notation "Vg" => Submodule.restrictScalars ℚ (Submodule.baseChange ℝ (F.fullFastGradedRelative e ω hF W))

theorem realFastCoefficient_relative_iff_polynomial
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (x : F.RealFirstCoefficientModule (fun _ : σ => 1)) :
    x ∈ Kf ↔ φ x ∈ coefficientSubmodule Vg := by
  rw [F.realFirstCoefficientFastSubmodule_relative]
  exact F.realFirstCoefficientFastSubmodule_iff_graded e ω hF (fun _ : σ => 1) W
    (fun _ => Nat.zero_lt_one) hW x

theorem nativeFast_liftSystem_to_formal
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (g : F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf)
    (S R : κ → F.RealFirstCoefficientModule (fun _ : σ => 1))
    (h : ∀ z, (Kf).mkQ (S z) =
      F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Wf g ((Kf).mkQ (R z))) :
    PolynomialLiftSystemMod Vg (F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g.val)
      (fun z => φ (S z)) (fun z => φ (R z)) := by
  intro z
  have hz := h z
  rw [F.realFastCoefficientAction_mk] at hz
  have hq : (Kf).mkQ (S z - F.realFirstCoefficientAdjoint (fun _ : σ => 1) g.val (R z)) = 0 := by
    rw [map_sub, hz, sub_self]
  have hm : S z - F.realFirstCoefficientAdjoint (fun _ : σ => 1) g.val (R z) ∈ Kf :=
    (Submodule.Quotient.mk_eq_zero _).mp hq
  have hp := (F.realFastCoefficient_relative_iff_polynomial e ω hF W hW _).mp hm
  simpa only [map_sub, F.realFirstCoefficientGradedPolynomial_adjoint] using hp

theorem realFirstCoefficientGradedPolynomial_basisLift {K : Type*}
    [AddCommGroup K] [Module ℝ K] (b : Basis κ ℝ K)
    (S : K →ₗ[ℝ] F.RealFirstCoefficientModule (fun _ : σ => 1)) (x : K) :
    φ (S x) = basisPolynomialLift b (fun z => φ (S (b z))) x := by
  have he : (φ).comp S = basisPolynomialLift b (fun z => φ (S (b z))) := by
    apply b.ext
    intro z
    simp only [LinearMap.comp_apply, basisPolynomialLift_basis]
  exact LinearMap.congr_fun he x

variable [Fintype σ] [DecidableEq σ]

theorem nativeFast_derivativeSystem_to_formal
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (g : F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf)
    (small rational extra : σ → F.RealFirstCoefficientModule (fun _ : σ => 1))
    (h : ∀ i, F.realFastCoefficientDirectionMap Wf g.val (Pi.single i 1) =
      (Kf).mkQ (small i) +
        F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Wf g ((Kf).mkQ (rational i)) +
          (Kf).mkQ (extra i)) :
    PolynomialDerivativeSystemMod Vg (F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g.val)
      (fun i => φ (small i)) (fun i => φ (rational i)) (fun i => φ (extra i)) := by
  intro i
  have hi := h i
  rw [F.realFastCoefficientAction_mk] at hi
  change (Kf).mkQ (F.realFirstCoefficientDirectionMap g.val.coord (Pi.single i 1)) = _ at hi
  have hq : (Kf).mkQ (F.realFirstCoefficientDirectionMap g.val.coord (Pi.single i 1) -
      (small i + F.realFirstCoefficientAdjoint (fun _ : σ => 1) g.val (rational i) + extra i)) = 0 := by
    rw [map_sub, map_add, map_add]
    exact sub_eq_zero.mpr hi
  have hm : F.realFirstCoefficientDirectionMap g.val.coord (Pi.single i 1) -
      (small i + F.realFirstCoefficientAdjoint (fun _ : σ => 1) g.val (rational i) + extra i) ∈ Kf :=
    (Submodule.Quotient.mk_eq_zero _).mp hq
  have hp := (F.realFastCoefficient_relative_iff_polynomial e ω hF W hW
    (F.realFirstCoefficientDirectionMap g.val.coord (Pi.single i 1) -
      (small i + F.realFirstCoefficientAdjoint (fun _ : σ => 1) g.val (rational i) + extra i))).mp hm
  simpa only [map_sub, map_add, F.realFirstCoefficientGradedPolynomial_direction,
    F.realFirstCoefficientGradedPolynomial_adjoint] using hp

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FullFastHorizontalNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_controlled_derivative_absorption {H E V ι κ ν τ σ : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] [Fintype κ] [Fintype ν]
    (e : H ≃ₗ[ℝ] (ι → ℝ)) (U K : Submodule ℝ H)
    (A : Matrix ι κ ℚ) (B : Matrix ι ν ℚ)
    (hAspan : Submodule.span ℝ (Set.range (A.map (Rat.castHom ℝ)).col) = U.map e.toLinearMap)
    (hBspan : Submodule.span ℝ (Set.range (B.map (Rat.castHom ℝ)).col) = K.map e.toLinearMap)
    (b : ν → K) (hb : ∀ j, e (b j).val = (B.map (Rat.castHom ℝ)).col j)
    (P : E →ₗ[ℝ] H) (f : E →ₗ[ℝ] E) (hf : P.comp f = P)
    (S R : K →ₗ[ℝ] E) (hSR : S = f.comp R)
    (hS : P.comp S = K.subtype) (hR : P.comp R = K.subtype)
    (c : E →ₗ[ℝ] (τ → ℝ)) (N : E →ₗ[ℝ] V)
    (n rden : ℕ) (hRgrid : ∀ j, c (R (b j)) ∈ realDenominatorGrid n)
    {J l : ℕ} (hJ : 1 ≤ J) (hl : 0 < l)
    (hA : ∀ i j, RationalHeightLE (A i j) J) (hB : ∀ i j, RationalHeightLE (B i j) J)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hcols : (Fintype.card (κ ⊕ ν) : ℝ) ≤ p)
    (hJp : (J : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    (M C : ℝ) (hC : 0 ≤ C) (hSbound : ∀ x, ‖N (S x)‖ ≤ C * ‖e x.val‖)
    (y small rational : σ → E) (k : σ → K)
    (hsystem : ∀ i, y i = small i + f (rational i) + S (k i))
    (hy : ∀ i, P (y i) ∈ U)
    (hsmall : ∀ i, ‖e (P (small i))‖ ≤ Real.exp p / T i)
    (hNsmall : ∀ i, ‖N (small i)‖ ≤ M / T i)
    (hrational : ∀ i, e (P (rational i)) ∈ realDenominatorGrid l)
    (hrgrid : ∀ i, c (rational i) ∈ realDenominatorGrid rden) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧
      ∃ ks kr : σ → K, ∀ i,
        P (small i - S (ks i)) ∈ U ∧
        P (rational i - R (kr i)) ∈ U ∧
        (k i + ks i + kr i).val ∈ U ∧
        y i = (small i - S (ks i)) + f (rational i - R (kr i)) + S (k i + ks i + kr i) ∧
        ‖e (ks i).val‖ ≤ Real.exp ((p + 2) ^ 19) * Real.exp p / T i ∧
        ‖N (small i - S (ks i))‖ ≤ (M + C * Real.exp ((p + 2) ^ 19) * Real.exp p) / T i ∧
        ‖e (P (small i - S (ks i)))‖ ≤ (1 + Real.exp ((p + 2) ^ 19)) * Real.exp p / T i ∧
        c (rational i - R (kr i)) ∈ realDenominatorGrid (rden * (n * m)) := by
  obtain ⟨m, hm, hmp, split, hsplit, hnorm, hgrid⟩ :=
    exists_controlled_kernel_split_equiv e U K A B hAspan hBspan b hb (c.comp R) n hRgrid
      hJ hl hA hB hp hι hcols hJp hlp
  let ks : σ → K := fun i => split (P (small i))
  let kr : σ → K := fun i => split (P (rational i))
  have hks (i : σ) : ‖e (ks i).val‖ ≤ Real.exp ((p + 2) ^ 19) * Real.exp p / T i := by
    calc
      _ ≤ Real.exp ((p + 2) ^ 19) * ‖e (P (small i))‖ := hnorm _
      _ ≤ Real.exp ((p + 2) ^ 19) * (Real.exp p / T i) :=
        mul_le_mul_of_nonneg_left (hsmall i) (Real.exp_nonneg _)
      _ = _ := by ring
  refine ⟨m, hm, hmp, ks, kr, fun i => ?_⟩
  have hproj : P (y i) = P (small i) + P (rational i) + (k i).val := by
    rw [hsystem i, map_add, map_add,
      show P (f (rational i)) = P (rational i) from DFunLike.congr_fun hf _,
      show P (S (k i)) = (k i).val from DFunLike.congr_fun hS _]
  have hparts := horizontal_parts_separation_equiv e U K A B hAspan hBspan
    hJ hl hA hB hp hι hcols hJp hlp T hT i
    (P (y i)) (P (small i)) (P (rational i)) (k i) hproj (hy i) (hsmall i) (hrational i)
  have habsorb := horizontal_absorption_with_split U K P f hf S R hSR hS hR split hsplit
    (y i) (small i) (rational i) (k i) (hsystem i) (hy i) hparts.1 hparts.2
  refine ⟨habsorb.1, habsorb.2.1, habsorb.2.2.1, habsorb.2.2.2, hks i, ?_, ?_, ?_⟩
  · calc
      _ ≤ ‖N (small i)‖ + ‖N (S (ks i))‖ := by rw [map_sub]; exact norm_sub_le _ _
      _ ≤ M / T i + C * (Real.exp ((p + 2) ^ 19) * Real.exp p / T i) :=
        add_le_add (hNsmall i) ((hSbound _).trans (mul_le_mul_of_nonneg_left (hks i) hC))
      _ = _ := by ring
  · rw [map_sub, map_sub, show P (S (ks i)) = (ks i).val from DFunLike.congr_fun hS _]
    calc
      _ ≤ ‖e (P (small i))‖ + ‖e (ks i).val‖ := norm_sub_le _ _
      _ ≤ Real.exp p / T i + Real.exp ((p + 2) ^ 19) * Real.exp p / T i :=
        add_le_add (hsmall i) (hks i)
      _ = _ := by ring
  · rw [map_sub]
    exact realDenominatorGrid_sub_product rden (n * m) _ _ (hrgrid i) (hgrid _ (hrational i))

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ ν τ L V : Type*} [Fintype σ] [DecidableEq σ]
  [Fintype ι] [Fintype κ] [Fintype ν] [LieRing L] [LieAlgebra ℚ L]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "Wf" => F.fastPointwiseSquare e ω hF (fun _ : σ => 1) W
local notation "𝓗" => ℝ ⊗[ℚ] (L ⧸ F.layer 2)
local notation "𝓔" => F.RealFastCoefficientModule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Wf
local notation "𝓖" => F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf
local notation "𝓟" => F.realFastCoefficientHorizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
  (F.reducedSquareFastRelativeSubmodule (fun _ => 1) Wf)
local notation "𝓤" => Submodule.baseChange ℝ (F.layerOneGradedSubmodule e ω hF (F.fullFastGradedDiagonal W))
local notation "cH" => Basis.equivFun (Basis.baseChange ℝ (F.layerOneBasis e ω hF))
local notation "ρ" => F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Wf
local notation "Y" => (fun (g : 𝓖) i => F.realFastCoefficientDirectionMap Wf (Subtype.val g) (Pi.single i 1))

theorem exists_fullFast_derivative_absorption
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (g : 𝓖) (hzero : coefficients (F.realAdaptedPolynomialMap (fun _ => 1) g.val.coord) 0 = 0)
    (K : Submodule ℝ 𝓗) (Q : Matrix (LayerOneBasisIndex ω) ν ℚ)
    (hQspan : Submodule.span ℝ (Set.range (Q.map (Rat.castHom ℝ)).col) = K.map (cH).toLinearMap)
    (b : ν → K) (hb : ∀ j, cH (b j).val = (Q.map (Rat.castHom ℝ)).col j)
    (S R : K →ₗ[ℝ] 𝓔) (hSR : S = (ρ g).toLinearMap.comp R)
    (hS : (𝓟).comp S = K.subtype) (hR : (𝓟).comp R = K.subtype)
    (c : 𝓔 →ₗ[ℝ] (τ → ℝ)) (N : 𝓔 →ₗ[ℝ] V)
    (n rden : ℕ) (hRgrid : ∀ j, c (R (b j)) ∈ realDenominatorGrid n)
    {J l : ℕ} (hJ : 1 ≤ J) (hl : 0 < l)
    (hheight : ∀ j i, RationalHeightLE ((bW).repr (v j) i) J)
    (hQ : ∀ i j, RationalHeightLE (Q i j) J)
    {p : ℝ} (hp : 0 ≤ p)
    (hsize : ((Fintype.card κ + Fintype.card ι + Fintype.card ν : ℕ) : ℝ) ≤ p)
    (hJp : (J : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    (M C : ℝ) (hC : 0 ≤ C) (hSbound : ∀ x, ‖N (S x)‖ ≤ C * ‖cH x.val‖)
    (small rational : σ → 𝓔) (k : σ → K)
    (hsystem : ∀ i, Y g i = small i + ρ g (rational i) + S (k i))
    (hsmall : ∀ i, ‖cH (𝓟 (small i))‖ ≤ Real.exp p / T i)
    (hNsmall : ∀ i, ‖N (small i)‖ ≤ M / T i)
    (hrational : ∀ i, cH (𝓟 (rational i)) ∈ realDenominatorGrid l)
    (hrgrid : ∀ i, c (rational i) ∈ realDenominatorGrid rden) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧
      ∃ ks kr : σ → K, ∀ i,
        𝓟 (small i - S (ks i)) ∈ 𝓤 ∧
        𝓟 (rational i - R (kr i)) ∈ 𝓤 ∧
        (k i + ks i + kr i).val ∈ 𝓤 ∧
        Y g i = (small i - S (ks i)) + ρ g (rational i - R (kr i)) + S (k i + ks i + kr i) ∧
        ‖cH (ks i).val‖ ≤ Real.exp ((p + 2) ^ 19) * Real.exp p / T i ∧
        ‖N (small i - S (ks i))‖ ≤ (M + C * Real.exp ((p + 2) ^ 19) * Real.exp p) / T i ∧
        ‖cH (𝓟 (small i - S (ks i)))‖ ≤ (1 + Real.exp ((p + 2) ^ 19)) * Real.exp p / T i ∧
        c (rational i - R (kr i)) ∈ realDenominatorGrid (rden * (n * m)) := by
  have hrow : Fintype.card (LayerOneBasisIndex ω) ≤ Fintype.card ι :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hrows : (Fintype.card (LayerOneBasisIndex ω) : ℝ) ≤ p := by
    have hle : Fintype.card (LayerOneBasisIndex ω) ≤
        Fintype.card κ + Fintype.card ι + Fintype.card ν := by omega
    exact (Nat.cast_le.mpr hle).trans hsize
  have hcol : Fintype.card ((κ ⊕ TopGradedBasisIndex s ω) ⊕ ν) ≤
      Fintype.card κ + Fintype.card ι + Fintype.card ν := by
    rw [Fintype.card_sum]
    exact Nat.add_le_add_right (fullFastDiagonalGenerators_card (κ := κ) (s := s) (ω := ω)) _
  have hf : (𝓟).comp (ρ g).toLinearMap = 𝓟 := by
    apply LinearMap.ext
    intro x
    exact F.realFastCoefficientAction_horizontal (fun _ => 1) (fun _ => Nat.zero_lt_one)
      Wf e ω hF g x
  exact exists_controlled_derivative_absorption cH 𝓤 K (F.fullFastHorizontalMatrix e ω hF v) Q
    (F.fullFastHorizontalMatrix_span e ω hF W hW v hv) hQspan b hb 𝓟 (ρ g).toLinearMap hf
    S R hSR hS hR c N n rden hRgrid hJ hl (F.fullFastHorizontalMatrix_height e ω hF v hJ hheight)
    hQ hp hrows ((Nat.cast_le.mpr hcol).trans hsize) hJp hlp T hT M C hC hSbound
    (Y g) small rational k hsystem
    (fun i => F.fullFast_horizontal_derivative_mem e ω hF W hW g.val g.property hzero i)
    hsmall hNsmall hrational hrgrid

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ ν τ L V : Type*} [Fintype σ] [DecidableEq σ]
  [Fintype ι] [Fintype κ] [Fintype ν] [LieRing L] [LieAlgebra ℚ L]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "Wf" => F.fastPointwiseSquare e ω hF (fun _ : σ => 1) W
local notation "𝓗" => ℝ ⊗[ℚ] (L ⧸ F.layer 2)
local notation "𝓔" => F.RealFastCoefficientModule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Wf
local notation "𝓖" => F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf
local notation "𝓟" => F.realFastCoefficientHorizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
  (F.reducedSquareFastRelativeSubmodule (fun _ => 1) Wf)
local notation "𝓤" => Submodule.baseChange ℝ (F.layerOneGradedSubmodule e ω hF (F.fullFastGradedDiagonal W))
local notation "cH" => Basis.equivFun (Basis.baseChange ℝ (F.layerOneBasis e ω hF))
local notation "ρ" => F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Wf
local notation "Y" => (fun (g : 𝓖) i => F.realFastCoefficientDirectionMap Wf (Subtype.val g) (Pi.single i 1))

theorem exists_fullFast_horizontal_normalization
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (v : κ → F.squareFiltration.quotientTop.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (g : 𝓖) (hzero : coefficients (F.realAdaptedPolynomialMap (fun _ => 1) g.val.coord) 0 = 0)
    (K : Submodule ℝ 𝓗) (Q : Matrix (LayerOneBasisIndex ω) ν ℚ)
    (hQspan : Submodule.span ℝ (Set.range (Q.map (Rat.castHom ℝ)).col) = K.map (cH).toLinearMap)
    (b : ν → K) (hb : ∀ j, cH (b j).val = (Q.map (Rat.castHom ℝ)).col j)
    (S R : K →ₗ[ℝ] 𝓔) (hSR : S = (ρ g).toLinearMap.comp R)
    (hS : (𝓟).comp S = K.subtype) (hR : (𝓟).comp R = K.subtype)
    (c : 𝓔 →ₗ[ℝ] (τ → ℝ)) (N : 𝓔 →ₗ[ℝ] V)
    (n rden : ℕ) (hRgrid : ∀ j, c (R (b j)) ∈ realDenominatorGrid n)
    {J l : ℕ} (hJ : 1 ≤ J) (hl : 0 < l)
    (hheight : ∀ j i, RationalHeightLE ((bW).repr (v j) i) J)
    (hQ : ∀ i j, RationalHeightLE (Q i j) J)
    {p : ℝ} (hp : 0 ≤ p)
    (hsize : ((Fintype.card κ + Fintype.card ι + Fintype.card ν : ℕ) : ℝ) ≤ p)
    (hJp : (J : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    (M C : ℝ) (hC : 0 ≤ C) (hSbound : ∀ x, ‖N (S x)‖ ≤ C * ‖cH x.val‖)
    (small rational : σ → 𝓔) (k : σ → K)
    (hsystem : ∀ i, Y g i = small i + ρ g (rational i) + S (k i))
    (hsmall : ∀ i, ‖cH (𝓟 (small i))‖ ≤ Real.exp p / T i)
    (hNsmall : ∀ i, ‖N (small i)‖ ≤ M / T i)
    (hrational : ∀ i, cH (𝓟 (rational i)) ∈ realDenominatorGrid l)
    (hrgrid : ∀ i, c (rational i) ∈ realDenominatorGrid rden)
    (dproj : ℕ) (hprojgrid : ∀ l x, c x ∈ realDenominatorGrid l →
      cH (𝓟 x) ∈ realDenominatorGrid (dproj * l)) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧
      ∃ ks kr : σ → K,
        (∀ i, ‖N (small i - S (ks i))‖ ≤ (M + C * Real.exp ((p + 2) ^ 19) * Real.exp p) / T i ∧
          c (rational i - R (kr i)) ∈ realDenominatorGrid (rden * (n * m))) ∧
        ∃ a g' q : 𝓖,
          a.val = F.realLayerOneCorrection e ω hF (fun i => 𝓟 (small i - S (ks i))) ∧
          q.val = F.realLayerOneCorrection e ω hF (fun i => 𝓟 (rational i - R (kr i))) ∧
          F.RealAdaptedCoefficientBound e ω hF (fun _ => 1) T
            ((1 + Real.exp ((p + 2) ^ 19)) * Real.exp p) a.val.coord ∧
          F.RealAdaptedCoefficientGrid e ω hF (fun _ => 1) (dproj * (rden * (n * m))) q.val.coord ∧
          coefficients (F.realAdaptedPolynomialMap (fun _ => 1) g'.val.coord) 0 = 0 ∧
          (∀ i, (F.layer 2).mkQ.baseChange ℝ
            (coefficients (F.realAdaptedPolynomialMap (fun _ => 1) g'.val.coord) (Finsupp.single i 1)) =
              (k i + ks i + kr i).val) ∧
          let S' := (ρ a).symm.toLinearMap.comp S
          let R' := (ρ q).toLinearMap.comp R
          let small' := fun i => (ρ a).symm ((small i - S (ks i)) - Y a i)
          let rational' := fun i => ρ q (rational i - R (kr i)) - Y q i
          a * g' * q = g ∧ S' = (ρ g').toLinearMap.comp R' ∧
            (𝓟).comp S' = K.subtype ∧ (𝓟).comp R' = K.subtype ∧
            ∀ i, Y g' i = small' i + ρ g' (rational' i) + S' (k i + ks i + kr i) ∧
              𝓟 (small' i) = 0 ∧ 𝓟 (rational' i) = 0 ∧ 𝓟 (Y g' i) = (k i + ks i + kr i).val ∧
              𝓟 (Y g' i) ∈ 𝓤 ⊓ K := by
  classical
  have h := F.exists_fullFast_derivative_absorption
    (σ := σ) (ι := ι) (κ := κ) (ν := ν) (τ := τ) (V := V) e ω hF W hW v hv
    g hzero K Q hQspan b hb S R hSR hS hR c N n rden hRgrid hJ hl hheight hQ hp hsize hJp hlp
    T hT M C hC hSbound small rational k hsystem hsmall hNsmall hrational hrgrid
  obtain ⟨m, hm, hmp, ks, kr, habs⟩ := h
  let small0 : σ → 𝓔 := fun i => small i - S (ks i)
  let rational0 : σ → 𝓔 := fun i => rational i - R (kr i)
  let k0 : σ → K := fun i => k i + ks i + kr i
  have hs0 : ∀ i, 𝓟 (small0 i) ∈ 𝓤 := fun i => (habs i).1
  have hr0 : ∀ i, 𝓟 (rational0 i) ∈ 𝓤 := fun i => (habs i).2.1
  have hk0 : ∀ i, (k0 i).val ∈ 𝓤 := fun i => (habs i).2.2.1
  have hsys0 : ∀ i, Y g i = small0 i + ρ g (rational0 i) + S (k0 i) :=
    fun i => (habs i).2.2.2.1
  have hN0 : ∀ i, ‖N (small0 i)‖ ≤ (M + C * Real.exp ((p + 2) ^ 19) * Real.exp p) / T i := by
    intro i
    rcases habs i with ⟨_, _, _, _, _, hn, _, _⟩
    exact hn
  have hP0 : ∀ i, ‖cH (𝓟 (small0 i))‖ ≤ (1 + Real.exp ((p + 2) ^ 19)) * Real.exp p / T i := by
    intro i
    rcases habs i with ⟨_, _, _, _, _, _, hp, _⟩
    exact hp
  have hgrid0 : ∀ i, c (rational0 i) ∈ realDenominatorGrid (rden * (n * m)) := by
    intro i
    rcases habs i with ⟨_, _, _, _, _, _, _, hg⟩
    exact hg
  refine ⟨m, hm, hmp, ks, kr, fun i => ⟨hN0 i, hgrid0 i⟩, ?_⟩
  exact F.realFast_bounded_horizontal_normalization e ω hF (F.fullFastGradedDiagonal W) Wf
    (F.fullFastPointwise_image_le e ω hF (fun _ => 1) (fun _ => Nat.zero_lt_one) W hW)
    g hzero K S R hSR hS hR small0 rational0 k0 hsys0 hs0 hr0 hk0
    T (fun i => (Real.exp_pos _).trans_le (hT i))
    ((1 + Real.exp ((p + 2) ^ 19)) * Real.exp p) (by positivity) hP0
    (dproj * (rden * (n * m))) (fun i => hprojgrid _ _ (hgrid0 i))

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ExtractedInitialState
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 590000 in
theorem exists_fastCoefficient_rational_removal_grid (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H) →
      ∀ (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))
      (b : Basis κ ℝ (F.RealFastCoefficientModule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) U))
      (R : (κ → ℝ) →ₗ[ℝ] F.RealFirstCoefficientModule (fun _ : σ => 1)),
      (∀ y, (F.realFirstCoefficientFastSubmodule (fun _ => 1) (fun _ => Nat.zero_lt_one)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ (R y) = b.equivFun.symm y) →
      ∀ l L₀ dproj : ℕ, 0 < L₀ → (L₀ : ℝ) ≤ Real.exp p →
      0 < dproj → (dproj : ℝ) ≤ Real.exp p →
      (∀ y, y ∈ realDenominatorGrid l → F.FirstCoefficientGrid e ω hF (fun _ => 1) L₀ (R y)) →
      (∀ m x, F.FirstCoefficientGrid e ω hF (fun _ => 1) m x →
        b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (fun _ => Nat.zero_lt_one)
          (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ x) ∈
            realDenominatorGrid (dproj * m)) →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ g : F.realFastDiagonalSubgroup (fun _ : σ => 1) U,
          F.RealAdaptedCoefficientGrid e ω hF (fun _ => 1) L₀ g.val.coord →
          (∀ x, b.equivFun x ∈ realDenominatorGrid l →
            b.equivFun (F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U g x) ∈
              realDenominatorGrid q) ∧
          (∀ h : σ → ℤ, b.equivFun (F.realFastCoefficientDirectionMap U g.val (fun i => (h i : ℝ))) ∈
            realDenominatorGrid q) ∧
          ∀ x, b.equivFun x ∈ realDenominatorGrid l → ∀ h : σ → ℤ,
            b.equivFun (F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U g x -
              F.realFastCoefficientDirectionMap U g.val (fun i => (h i : ℝ))) ∈ realDenominatorGrid q := by
  have hex := exists_firstCoefficient_operation_grid (s + 1)
  obtain ⟨D, _, hfirst⟩ := hex
  let B : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C D) ^ D
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget B
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F e ω hF H p hH hp hι hσ hHp hc U b R hR
    l L₀ dproj hL hLp hd hdP hlift hproj
  have hdata := hfirst F e ω hF H p hH hp hι hσ hHp hc L₀ hL hLp
  obtain ⟨m, hm, hmp, _, had, hlog⟩ := hdata
  have hfinal : p + (p + D) ^ D ≤ (p + C) ^ C := by
    simpa [B, Polynomial.eval₂_pow] using hbudget p hp
  have hq : ((dproj * m : ℕ) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp p * Real.exp ((p + D) ^ D) :=
        mul_le_mul hdP hmp (Nat.cast_nonneg m) (Real.exp_nonneg p)
      _ = Real.exp (p + (p + D) ^ D) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hfinal
  refine ⟨dproj * m, Nat.mul_pos hd hm, hq, ?_⟩
  intro g hg
  have haction : ∀ x, b.equivFun x ∈ realDenominatorGrid l →
      b.equivFun (F.realFastCoefficientAction (fun _ => 1) (fun _ => Nat.zero_lt_one) U g x) ∈
        realDenominatorGrid (dproj * m) := by
    intro x hx
    exact F.fastCoefficientAdjoint_grid e ω hF (fun _ => 1) (fun _ => Nat.zero_lt_one)
      U b R hR g l L₀ m (dproj * m) hlift (fun y hy => had g.val y hg hy) (hproj m) x hx
  have hderivative : ∀ h : σ → ℤ,
      b.equivFun (F.realFastCoefficientDirectionMap U g.val (fun i => (h i : ℝ))) ∈
        realDenominatorGrid (dproj * m) := by
    intro h
    exact hproj m _ (hlog g.val.coord hg h)
  refine ⟨haction, hderivative, ?_⟩
  intro x hx h
  rw [map_sub]
  exact realDenominatorGrid_sub (dproj * m) _ _ (haction x hx) (hderivative h)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (w : σ → ℕ) (hw : ∀ i, 0 < w i)

include hw

theorem realFirstCoefficientGradedPolynomial_initial_remainder
    (x : F.RealFirstCoefficientModule w) (α : σ →₀ ℕ) :
    coefficients (F.realFirstCoefficientGradedPolynomial e ω hF w x -
      monomial 0 ((F.layerOneGradedMap e ω hF).baseChange ℝ
        (F.realFirstCoefficientHorizontal w x))) α ∈
      (F.associatedGradedFiltration.realLayer 2).toSubmodule := by
  classical
  rw [← F.realFirstCoefficientGradedPolynomial_horizontal]
  by_cases hα : α = 0
  · subst α
    simp only [map_sub, Finsupp.sub_apply, coefficients_monomial,
      Finsupp.single_eq_same, sub_self]
    exact Submodule.zero_mem _
  · rw [map_sub, Finsupp.sub_apply, coefficients_monomial,
      Finsupp.single_eq_of_ne hα, sub_zero]
    apply (F.associatedGradedFiltration.real_mem_layer_iff_basis_coordinates
      (F.associatedGradedBasis e ω hF) ω (F.associatedGradedFiltration_layer e ω hF) 2 _).mpr
    intro i hi
    have hpos := positive_weight_of_ne_zero w hw hα
    exact F.realFirstCoefficientGradedPolynomial_coordinate_of_ne e ω hF w x α i (by omega)

theorem realFirstCoefficientGradedPolynomial_mem_second
    (x : F.RealFirstCoefficientModule w) (hx : F.realFirstCoefficientHorizontal w x = 0)
    (α : σ →₀ ℕ) :
    coefficients (F.realFirstCoefficientGradedPolynomial e ω hF w x) α ∈
      (F.associatedGradedFiltration.realLayer 2).toSubmodule := by
  have h := F.realFirstCoefficientGradedPolynomial_initial_remainder e ω hF w hw x α
  simpa only [hx, map_zero, monomial, TensorProduct.tmul_zero, sub_zero] using h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_fastCoefficient_slow_removal_bound (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ L : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H) →
      ∀ (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))
      (b : Basis κ ℝ (F.RealFastCoefficientModule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) U))
      (R : (κ → ℝ) →ₗ[ℝ] F.RealFirstCoefficientModule (fun _ : σ => 1)),
      (∀ y, (F.realFirstCoefficientFastSubmodule (fun _ => 1) (fun _ => Nat.zero_lt_one)
        (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ (R y) = b.equivFun.symm y) →
      ∀ (rows : κ → FirstCoefficientIndex (fun _ : σ => 1) ω) (T : σ → ℝ), (∀ i, 0 < T i) →
      ∀ K : ℝ, 0 ≤ K → K ≤ Real.exp p →
      (∀ M, 0 ≤ M → ∀ x, F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T M x →
        ∀ i, |b.equivFun ((F.realFirstCoefficientFastSubmodule (fun _ => 1) (fun _ => Nat.zero_lt_one)
          (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)).mkQ x) i| ≤
            K * M / monomialScale T (rows i).val.1) →
      (∀ M, 0 ≤ M → ∀ y, (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
        F.FirstCoefficientSlowBound e ω hF (fun _ => 1) T (K * M) (R y)) →
      let N := basisWeightedCoordinates b (fun i => monomialScale T (rows i).val.1)
      let ρ := F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) U
      let Y := fun (g : F.realFastDiagonalSubgroup (fun _ : σ => 1) U) i =>
        F.realFastCoefficientDirectionMap U g.val (Pi.single i 1)
      ∀ g : F.realFastDiagonalSubgroup (fun _ : σ => 1) U,
        F.RealAdaptedCoefficientBound e ω hF (fun _ => 1) T (Real.exp ((p + 2) ^ a)) g.val.coord →
        (∀ x, ‖N ((ρ g).symm x)‖ ≤ Real.exp ((p + C) ^ C) * ‖N x‖) ∧
        (∀ i, ‖N (Y g i)‖ ≤ Real.exp ((p + C) ^ C) / T i) ∧
        ∀ (M : ℝ) (small : σ → F.RealFastCoefficientModule (fun _ => 1) (fun _ => Nat.zero_lt_one) U),
          (∀ i, ‖N (small i)‖ ≤ M / T i) →
          ∀ i, ‖N ((ρ g).symm (small i - Y g i))‖ ≤
            Real.exp ((p + C) ^ C) * (M + Real.exp ((p + C) ^ C)) / T i := by
  have hexA := exists_firstCoefficient_adjoint_bound (s + 1) a
  obtain ⟨cA, _, hA⟩ := hexA
  have hexD := exists_firstCoefficient_coordinate_derivative_bound (s + 1) a
  obtain ⟨cD, _, hD⟩ := hexD
  have hfactorBudget := exists_fast_removal_factor_budget s a cA cD
  obtain ⟨C, hC, hbudget⟩ := hfactorBudget
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ _ F e ω hF H p hH hp hι hσ hHp hc U b R hR rows T hT K hK hKp
    hproj hlift N ρ Y g hg
  obtain ⟨hAfactor, hDfactor⟩ := hbudget p hp K hK hKp
  have hginv := F.realAdaptedCoefficientBound_inv e ω hF (fun _ => 1) T
    (Real.exp ((p + 2) ^ a)) g.val hg
  have had := hA F e ω hF (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
    H p hH hp hι hσ hHp hc T hT (g⁻¹).val hginv
  have haction : ∀ x, ‖N ((ρ g).symm x)‖ ≤ Real.exp ((p + C) ^ C) * ‖N x‖ := by
    intro x
    have he := F.realFastCoefficientAction_symm (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) U g x
    have hb := F.fastCoefficientAdjoint_norm_bound e ω hF (fun _ => 1) (fun _ => Nat.zero_lt_one)
      U b R hR rows T hT K K (Real.exp ((p + cA) ^ cA)) hK hK (Real.exp_nonneg _) hproj hlift
      g⁻¹ had x
    exact (congrArg (fun y => ‖N y‖) he).le.trans
      (hb.trans (mul_le_mul_of_nonneg_right hAfactor (norm_nonneg _)))
  have hfirst := hD F e ω hF H p hH hp hι hσ hHp hc T hT g.val.coord hg
  have hderivative : ∀ i, ‖N (Y g i)‖ ≤ Real.exp ((p + C) ^ C) / T i := by
    intro i
    have hb := F.fastCoefficientDirection_norm_bound e ω hF U b rows T hT K
      (Real.exp ((p + cD) ^ cD) * ((s + 1 : ℕ) * Real.exp ((p + 2) ^ a))) hK (by positivity)
      hproj g.val (fun j => by simpa only [mul_div_assoc] using hfirst j) i
    exact hb.trans (div_le_div_of_nonneg_right hDfactor (hT i).le)
  refine ⟨haction, hderivative, ?_⟩
  intro M small hsmall i
  exact norm_removed_derivative_bound N (ρ g).symm.toLinearMap (small i) (Y g i)
    (Real.exp ((p + C) ^ C)) M (Real.exp ((p + C) ^ C)) (T i)
    (Real.exp_nonneg _) (hT i) haction (hsmall i) (hderivative i)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {σ ι ν τ K L V : Type*} [Fintype σ] [DecidableEq σ]
  [AddCommGroup K] [Module ℝ K] [LieRing L] [LieAlgebra ℚ L]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1))
  (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))
  (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

local notation "𝓔" => F.RealFastCoefficientModule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) U
local notation "𝓖" => F.realFastDiagonalSubgroup (fun _ : σ => 1) U
local notation "ρ" => F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) U
local notation "P" => F.realFastCoefficientHorizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
  (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)
local notation "Y" => (fun (g : 𝓖) i => F.realFastCoefficientDirectionMap U (Subtype.val g) (Pi.single i 1))

include e ω hF

theorem realFast_derivative_removal_controlled
    (a b c : 𝓖) (S R : K →ₗ[ℝ] 𝓔)
    (hSR : S = (ρ (a * b * c)).toLinearMap.comp R)
    (I : K →ₗ[ℝ] (ℝ ⊗[ℚ] (L ⧸ F.layer 2))) (hS : (P).comp S = I) (hR : (P).comp R = I)
    (small rational : σ → 𝓔) (k : σ → K)
    (hsystem : ∀ i, Y (a * b * c) i = small i + ρ (a * b * c) (rational i) + S (k i))
    (N : 𝓔 →ₗ[ℝ] V) (coord : 𝓔 →ₗ[ℝ] (τ → ℝ))
    (C M D : ℝ) (hC : 0 ≤ C) (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (haction : ∀ x, ‖N ((ρ a).symm x)‖ ≤ C * ‖N x‖)
    (hsmall : ∀ i, ‖N (small i)‖ ≤ M / T i) (hYa : ∀ i, ‖N (Y a i)‖ ≤ D / T i)
    (B : K → ℝ) (hSbound : ∀ x, ‖N (S x)‖ ≤ B x)
    (v : ν → K) (l q : ℕ) (hRgrid : ∀ j, coord (R (v j)) ∈ realDenominatorGrid l)
    (hrational : ∀ i, coord (rational i) ∈ realDenominatorGrid l)
    (hc : ∀ x, coord x ∈ realDenominatorGrid l → coord (ρ c x) ∈ realDenominatorGrid q)
    (hYc : ∀ i, coord (Y c i) ∈ realDenominatorGrid q) :
    let S' := (ρ a).symm.toLinearMap.comp S
    let R' := (ρ c).toLinearMap.comp R
    let small' := fun i => (ρ a).symm (small i - Y a i)
    let rational' := fun i => ρ c (rational i) - Y c i
    S' = (ρ b).toLinearMap.comp R' ∧ (P).comp S' = I ∧ (P).comp R' = I ∧
      (∀ x, ‖N (S' x)‖ ≤ C * B x) ∧
      (∀ j, coord (R' (v j)) ∈ realDenominatorGrid q) ∧
      ∀ i, Y b i = small' i + ρ b (rational' i) + S' (k i) ∧
        ‖N (small' i)‖ ≤ C * (M + D) / T i ∧
        coord (rational' i) ∈ realDenominatorGrid q := by
  have hfactor := F.realFastCoefficient_remove_lifts U a b c S R hSR
  have hhorizontal := F.realFastCoefficient_remove_horizontal_lifts U e ω hF a c S R I hS hR
  refine ⟨hfactor, hhorizontal.1, hhorizontal.2, ?_, ?_, ?_⟩
  · intro x
    exact (haction (S x)).trans (mul_le_mul_of_nonneg_left (hSbound x) hC)
  · intro j
    exact hc _ (hRgrid j)
  · intro i
    refine ⟨F.realFastCoefficient_remove_derivative U e ω hF a b c (Pi.single i 1)
      (small i) (rational i) (S (k i)) (hsystem i), ?_, ?_⟩
    · exact norm_removed_derivative_bound N (ρ a).symm.toLinearMap (small i) (Y a i)
        C M D (T i) hC (hT i) haction (hsmall i) (hYa i)
    · rw [map_sub]
      exact realDenominatorGrid_sub q _ _ (hc _ (hrational i)) (hYc i)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ ι κ L : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val a))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "bG" => F.associatedGradedBasis e ω hF
local notation "Wf" => F.fastPointwiseSquare e ω hF (fun _ : σ => 1) W
local notation "Kf" => F.realFirstCoefficientFastSubmodule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
  (F.reducedSquareFastRelativeSubmodule (fun _ : σ => 1) Wf)
local notation "E" => F.RealFirstCoefficientModule (fun _ : σ => 1)
local notation "φ" => F.realFirstCoefficientGradedPolynomial e ω hF (fun _ : σ => 1)
local notation "ρ" => F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Wf
local notation "H₁" => F.realFirstCoefficientHorizontal (fun _ : σ => 1)

noncomputable def nativeInitialFormalState
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (g : F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf)
    (K : Submodule ℚ (L ⧸ F.layer 2)) (bK : Basis κ ℚ K)
    (S R : (κ → ℝ) →ₗ[ℝ] E)
    (small rational : σ → E) (k : σ → κ → ℝ)
    (hSR : ∀ z, (Kf).mkQ (S (Pi.basisFun ℝ κ z)) =
      ρ g ((Kf).mkQ (R (Pi.basisFun ℝ κ z))))
    (hsystem : ∀ i, F.realFastCoefficientDirectionMap Wf g.val (Pi.single i 1) =
      (Kf).mkQ (small i) + ρ g ((Kf).mkQ (rational i)) + (Kf).mkQ (S (k i)))
    (hS : ∀ z, H₁ (S (Pi.basisFun ℝ κ z)) = (1 : ℝ) ⊗ₜ[ℚ] (bK z : L ⧸ F.layer 2))
    (hR : ∀ z, H₁ (R (Pi.basisFun ℝ κ z)) = (1 : ℝ) ⊗ₜ[ℚ] (bK z : L ⧸ F.layer 2))
    (hsmall : ∀ i, H₁ (small i) = 0) (hrational : ∀ i, H₁ (rational i) = 0)
    (hhorizontal : ∀ i, (F.layer 2).mkQ.baseChange ℝ
      (coefficients (F.realAdaptedPolynomialMap (fun _ : σ => 1) g.val.coord) (Finsupp.single i 1)) ∈
        K.baseChange ℝ)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (p : ℝ) (l : ℕ) (hl : 0 < l)
    (hlp : (l : ℝ) ≤ Real.exp p)
    (hSbound : ∀ z, F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T
      (Real.exp p) (S (Pi.basisFun ℝ κ z)))
    (hRgrid : ∀ z, F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) l (R (Pi.basisFun ℝ κ z)))
    (hsmallBound : ∀ i, F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T
      (Real.exp p / T i) (small i))
    (hrationalGrid : ∀ i, F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) l (rational i)) :
    F.associatedGradedFiltration.FormalInductionState bG ω
      (realificationLieSubalgebra (F.fullFastGradedDiagonal W))
      (F.fullFastGradedRelative e ω hF W) (F.gradedHorizontalKernel e ω hF K)
      (F.gradedHorizontalKernelBasis e ω hF K bK) T 2 p where
  P := F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g.val
  S := fun z => φ (S (Pi.basisFun ℝ κ z))
  R := fun z => φ (R (Pi.basisFun ℝ κ z))
  small := fun i => φ (small i)
  rational := fun i => φ (rational i)
  k := k
  denominator := l
  denominator_pos := hl
  denominator_bound := hlp
  constant_zero := F.realAdaptedGradedPolynomialLie_constant e ω hF (fun _ : σ => 1) g.val.coord
  mem_U := F.realAdaptedGradedPolynomialLie_fullFast_mem e ω hF W hW g
  graded := F.realAdaptedGradedPolynomialLie_graded e ω hF (fun _ : σ => 1) g.val.coord
  horizontal := F.realAdaptedGradedPolynomialLie_horizontal_mem e ω hF g.val.coord
    ((F.gradedHorizontalKernel e ω hF K).baseChange ℝ)
    (fun i => F.gradedHorizontalKernel_real_mem e ω hF K _ (hhorizontal i))
  lower_log := by intro α d hd hlt; omega
  lower_bracket := by
    intro d hd z α
    have hd0 : d = 0 := by omega
    subst d
    have hz := F.associatedGradedFiltration.realGradeProjection_eq_zero_of_mem_next_layer
      bG ω (F.associatedGradedFiltration_layer e ω hF) 0
      (coefficients (F.realAdaptedGradedPolynomialLie e ω hF (fun _ : σ => 1) g.val.coord) α)
      (by rw [Nat.zero_add, F.associatedGradedFiltration.realification.one_eq_top]; trivial)
    change ⁅basisGradeProjection ((bG).baseChange ℝ) ω 0
      (coefficients (F.realAdaptedGradedPolynomialLie e ω hF (fun _ : σ => 1) g.val.coord) α),
      (1 : ℝ) ⊗ₜ[ℚ] (F.gradedHorizontalKernelBasis e ω hF K bK z : F.AssociatedGraded)⁆ ∈ _
    rw [hz, zero_lie]
    exact Submodule.zero_mem _
  lift_system := F.nativeFast_liftSystem_to_formal e ω hF W hW g
    (fun z => S (Pi.basisFun ℝ κ z)) (fun z => R (Pi.basisFun ℝ κ z)) hSR
  derivative_system := by
    have he : (fun i : σ => basisPolynomialLift (Pi.basisFun ℝ κ)
        (fun z => φ (S (Pi.basisFun ℝ κ z))) (k i)) = (fun i : σ => φ (S (k i))) := by
      funext i
      exact (F.realFirstCoefficientGradedPolynomial_basisLift e ω hF (Pi.basisFun ℝ κ) S (k i)).symm
    rw [he]
    exact F.nativeFast_derivativeSystem_to_formal e ω hF W hW g small rational (fun i => S (k i)) hsystem
  S_shift := fun z => F.realFirstCoefficientGradedPolynomial_homogeneous e ω hF (fun _ : σ => 1) _
  R_shift := fun z => F.realFirstCoefficientGradedPolynomial_homogeneous e ω hF (fun _ : σ => 1) _
  small_shift := fun i => F.realFirstCoefficientGradedPolynomial_homogeneous e ω hF (fun _ : σ => 1) _
  rational_shift := fun i => F.realFirstCoefficientGradedPolynomial_homogeneous e ω hF (fun _ : σ => 1) _
  S_remainder := by
    intro z α
    apply Submodule.mem_sup_right
    have h := F.realFirstCoefficientGradedPolynomial_initial_remainder e ω hF (fun _ : σ => 1)
      (fun _ => Nat.zero_lt_one) (S (Pi.basisFun ℝ κ z)) α
    rw [hS z, LinearMap.baseChange_tmul] at h
    rw [F.gradedHorizontalKernelBasis_coe]
    exact h
  R_remainder := by
    intro z α
    apply Submodule.mem_sup_right
    have h := F.realFirstCoefficientGradedPolynomial_initial_remainder e ω hF (fun _ : σ => 1)
      (fun _ => Nat.zero_lt_one) (R (Pi.basisFun ℝ κ z)) α
    rw [hR z, LinearMap.baseChange_tmul] at h
    rw [F.gradedHorizontalKernelBasis_coe]
    exact h
  small_remainder := fun i α => Submodule.mem_sup_right
    (F.realFirstCoefficientGradedPolynomial_mem_second e ω hF (fun _ : σ => 1)
      (fun _ => Nat.zero_lt_one) (small i) (hsmall i) α)
  rational_remainder := fun i α => Submodule.mem_sup_right
    (F.realFirstCoefficientGradedPolynomial_mem_second e ω hF (fun _ : σ => 1)
      (fun _ => Nat.zero_lt_one) (rational i) (hrational i) α)
  S_bound := fun z => F.realFirstCoefficientGradedPolynomial_bound e ω hF (fun _ : σ => 1) T hT
    (Real.exp_pos p).le _ (hSbound z)
  R_grid := fun z => F.realFirstCoefficientGradedPolynomial_grid e ω hF (fun _ : σ => 1) l _ (hRgrid z)
  small_bound := fun i => F.realFirstCoefficientGradedPolynomial_bound e ω hF (fun _ : σ => 1) T hT
    (div_nonneg (Real.exp_pos p).le (hT i).le) _ (hsmallBound i)
  rational_grid := fun i => F.realFirstCoefficientGradedPolynomial_grid e ω hF (fun _ : σ => 1) l _ (hrationalGrid i)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ ι κ ν L : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
  [Fintype κ] [Fintype ν] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val a))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "Wf" => F.fastPointwiseSquare e ω hF (fun _ : σ => 1) W
local notation "Uf" => F.reducedSquareFastRelativeSubmodule (fun _ : σ => 1) Wf
local notation "J" => F.realFirstCoefficientFastSubmodule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "E" => F.RealFirstCoefficientModule (fun _ : σ => 1)
local notation "Q" => (E ⧸ J)
local notation "ρ" => F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Wf
local notation "Hq" => F.realFastCoefficientHorizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf

theorem exists_initialFormalState_of_quotient_section
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (g : F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf)
    (K : Submodule ℚ (L ⧸ F.layer 2)) (bK : Basis κ ℚ K)
    (b : Basis ν ℝ Q) (rows : ν → FirstCoefficientIndex (fun _ : σ => 1) ω)
    (sectionMap : (ν → ℝ) →ₗ[ℝ] E)
    (hsection : ∀ y, (J).mkQ (sectionMap y) = b.equivFun.symm y)
    (S R : (κ → ℝ) →ₗ[ℝ] Q) (small rational : σ → Q) (k : σ → κ → ℝ)
    (hSR : ∀ z, S (Pi.basisFun ℝ κ z) = ρ g (R (Pi.basisFun ℝ κ z)))
    (hsystem : ∀ i, F.realFastCoefficientDirectionMap Wf g.val (Pi.single i 1) =
      small i + ρ g (rational i) + S (k i))
    (hS : ∀ z, Hq (S (Pi.basisFun ℝ κ z)) = (1 : ℝ) ⊗ₜ[ℚ] (bK z : L ⧸ F.layer 2))
    (hR : ∀ z, Hq (R (Pi.basisFun ℝ κ z)) = (1 : ℝ) ⊗ₜ[ℚ] (bK z : L ⧸ F.layer 2))
    (hsmall : ∀ i, Hq (small i) = 0) (hrational : ∀ i, Hq (rational i) = 0)
    (hhorizontal : ∀ i, (F.layer 2).mkQ.baseChange ℝ
      (coefficients (F.realAdaptedPolynomialMap (fun _ : σ => 1) g.val.coord) (Finsupp.single i 1)) ∈
        K.baseChange ℝ)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (C p q : ℝ)
    (hbudget : C * Real.exp p ≤ Real.exp q)
    (hsectionBound : ∀ M : ℝ, 0 ≤ M → ∀ y : ν → ℝ,
      (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
        F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T (C * M) (sectionMap y))
    (l m : ℕ) (hm : 0 < m) (hmp : (m : ℝ) ≤ Real.exp q)
    (hsectionGrid : ∀ y : ν → ℝ, y ∈ realDenominatorGrid l →
      F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) m (sectionMap y))
    (hSbound : ∀ z i, |b.equivFun (S (Pi.basisFun ℝ κ z)) i| ≤
      Real.exp p / monomialScale T (rows i).val.1)
    (hRgrid : ∀ z, b.equivFun (R (Pi.basisFun ℝ κ z)) ∈ realDenominatorGrid l)
    (hsmallBound : ∀ j i, |b.equivFun (small j) i| ≤
      (Real.exp p / T j) / monomialScale T (rows i).val.1)
    (hrationalGrid : ∀ i, b.equivFun (rational i) ∈ realDenominatorGrid l) :
    ∃ X : F.associatedGradedFiltration.FormalInductionState (F.associatedGradedBasis e ω hF) ω
      (realificationLieSubalgebra (F.fullFastGradedDiagonal W))
      (F.fullFastGradedRelative e ω hF W) (F.gradedHorizontalKernel e ω hF K)
      (F.gradedHorizontalKernelBasis e ω hF K bK) T 2 q,
      X.P = F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g.val := by
  let rep := F.realFastCoefficientRepresentative (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf b sectionMap
  have hrep (x : Q) : (J).mkQ (rep x) = x :=
    F.realFastCoefficientRepresentative_mk (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf b sectionMap hsection x
  have hrepH (x : Q) : F.realFirstCoefficientHorizontal (fun _ : σ => 1) (rep x) = Hq x :=
    F.realFastCoefficientRepresentative_horizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
      Uf b sectionMap hsection x
  have hrepBound {M : ℝ} (hM : 0 ≤ M) (x : Q)
      (hx : ∀ i, |b.equivFun x i| ≤ M / monomialScale T (rows i).val.1) :
      F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T (C * M) (rep x) :=
    hsectionBound M hM (b.equivFun x) hx
  have hrepGrid (x : Q) (hx : b.equivFun x ∈ realDenominatorGrid l) :
      F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) m (rep x) :=
    hsectionGrid (b.equivFun x) hx
  have hnSR (z : κ) : (J).mkQ ((rep.comp S) (Pi.basisFun ℝ κ z)) =
      ρ g ((J).mkQ ((rep.comp R) (Pi.basisFun ℝ κ z))) := by
    simp only [LinearMap.comp_apply, hrep]
    exact hSR z
  have hnSystem (i : σ) : F.realFastCoefficientDirectionMap Wf g.val (Pi.single i 1) =
      (J).mkQ (rep (small i)) + ρ g ((J).mkQ (rep (rational i))) + (J).mkQ ((rep.comp S) (k i)) := by
    simp only [LinearMap.comp_apply, hrep]
    exact hsystem i
  have hnSBound (z : κ) : F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T
      (Real.exp q) ((rep.comp S) (Pi.basisFun ℝ κ z)) :=
    FirstCoefficientSlowBound.mono F e ω hF (fun _ : σ => 1) T hT hbudget _
      (hrepBound (Real.exp_pos p).le _ (hSbound z))
  have hnSmallBound (i : σ) : F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T
      (Real.exp q / T i) (rep (small i)) := by
    have hb : C * (Real.exp p / T i) ≤ Real.exp q / T i := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hbudget (hT i).le
    exact FirstCoefficientSlowBound.mono F e ω hF (fun _ : σ => 1) T hT hb _
      (hrepBound (div_nonneg (Real.exp_pos p).le (hT i).le) _ (hsmallBound i))
  let X := F.nativeInitialFormalState e ω hF W hW g K bK (rep.comp S) (rep.comp R)
    (fun i => rep (small i)) (fun i => rep (rational i)) k hnSR hnSystem
    (fun z => (hrepH _).trans (hS z)) (fun z => (hrepH _).trans (hR z))
    (fun i => (hrepH _).trans (hsmall i)) (fun i => (hrepH _).trans (hrational i))
    hhorizontal T hT q m hm hmp hnSBound (fun z => hrepGrid _ (hRgrid z))
    hnSmallBound (fun i => hrepGrid _ (hrationalGrid i))
  exact ⟨X, rfl⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem fastCoefficientSection_budget {p : ℝ} (hp : 0 ≤ p) (a : ℕ) (ha : 1 ≤ a)
    (m : ℕ) (hm : (m : ℝ) ≤ Real.exp ((p + 2) ^ a)) :
    Real.exp ((p + 2) ^ a) * Real.exp p ≤ Real.exp ((p + 2) ^ (a + 1)) ∧
      (m : ℝ) ≤ Real.exp ((p + 2) ^ (a + 1)) := by
  constructor
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      (p + 2) ^ a + p ≤ 2 * (p + 2) ^ a := by linarith [le_power_budget hp ha]
      _ ≤ (p + 2) * (p + 2) ^ a :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (p + 2) ^ (a + 1) := by rw [pow_succ]; ring
  · exact hm.trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) (by omega)))

variable {σ ι κ ν L : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
  [Fintype κ] [Fintype ν] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val a))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "Wf" => F.fastPointwiseSquare e ω hF (fun _ : σ => 1) W
local notation "Uf" => F.reducedSquareFastRelativeSubmodule (fun _ : σ => 1) Wf
local notation "J" => F.realFirstCoefficientFastSubmodule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "E" => F.RealFirstCoefficientModule (fun _ : σ => 1)
local notation "Q" => (E ⧸ J)
local notation "ρ" => F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Wf
local notation "Hq" => F.realFastCoefficientHorizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf

theorem exists_initialFormalState_of_normalized_quotient
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (g : F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf)
    (K : Submodule ℚ (L ⧸ F.layer 2)) (bK : Basis κ ℚ K)
    (b : Basis ν ℝ Q) (rows : ν → FirstCoefficientIndex (fun _ : σ => 1) ω)
    (sectionMap : (ν → ℝ) →ₗ[ℝ] E)
    (hsection : ∀ y, (J).mkQ (sectionMap y) = b.equivFun.symm y)
    (S R : (K.baseChange ℝ) →ₗ[ℝ] Q) (small rational : σ → Q) (k : σ → K.baseChange ℝ)
    (hSR : S = (ρ g).toLinearMap.comp R)
    (hsystem : ∀ i, F.realFastCoefficientDirectionMap Wf g.val (Pi.single i 1) =
      small i + ρ g (rational i) + S (k i))
    (hS : (Hq).comp S = (K.baseChange ℝ).subtype)
    (hR : (Hq).comp R = (K.baseChange ℝ).subtype)
    (hsmall : ∀ i, Hq (small i) = 0) (hrational : ∀ i, Hq (rational i) = 0)
    (hlinear : ∀ i, (F.layer 2).mkQ.baseChange ℝ
      (coefficients (F.realAdaptedPolynomialMap (fun _ : σ => 1) g.val.coord) (Finsupp.single i 1)) =
        (k i).val)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (C p q : ℝ)
    (hbudget : C * Real.exp p ≤ Real.exp q)
    (hsectionBound : ∀ M : ℝ, 0 ≤ M → ∀ y : ν → ℝ,
      (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
        F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T (C * M) (sectionMap y))
    (l m : ℕ) (hm : 0 < m) (hmp : (m : ℝ) ≤ Real.exp q)
    (hsectionGrid : ∀ y : ν → ℝ, y ∈ realDenominatorGrid l →
      F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) m (sectionMap y))
    (hSbound : ∀ z i, |b.equivFun (S (realSubmoduleBasis K bK z)) i| ≤
      Real.exp p / monomialScale T (rows i).val.1)
    (hRgrid : ∀ z, b.equivFun (R (realSubmoduleBasis K bK z)) ∈ realDenominatorGrid l)
    (hsmallBound : ∀ j i, |b.equivFun (small j) i| ≤
      (Real.exp p / T j) / monomialScale T (rows i).val.1)
    (hrationalGrid : ∀ i, b.equivFun (rational i) ∈ realDenominatorGrid l) :
    ∃ X : F.associatedGradedFiltration.FormalInductionState (F.associatedGradedBasis e ω hF) ω
      (realificationLieSubalgebra (F.fullFastGradedDiagonal W))
      (F.fullFastGradedRelative e ω hF W) (F.gradedHorizontalKernel e ω hF K)
      (F.gradedHorizontalKernelBasis e ω hF K bK) T 2 q,
      X.P = F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g.val := by
  let I := realSubmoduleParameterization K bK
  let Sc := S.comp I.toLinearMap
  let Rc := R.comp I.toLinearMap
  let kc := fun i => I.symm (k i)
  have hSc (z : κ) : Sc (Pi.basisFun ℝ κ z) = S (realSubmoduleBasis K bK z) := by
    change S (realSubmoduleParameterization K bK (Pi.basisFun ℝ κ z)) = _
    rw [realSubmoduleParameterization_basis]
  have hRc (z : κ) : Rc (Pi.basisFun ℝ κ z) = R (realSubmoduleBasis K bK z) := by
    change R (realSubmoduleParameterization K bK (Pi.basisFun ℝ κ z)) = _
    rw [realSubmoduleParameterization_basis]
  have hSRc (z : κ) : Sc (Pi.basisFun ℝ κ z) = ρ g (Rc (Pi.basisFun ℝ κ z)) := by
    exact LinearMap.congr_fun hSR (I (Pi.basisFun ℝ κ z))
  have hScH (z : κ) : Hq (Sc (Pi.basisFun ℝ κ z)) = (1 : ℝ) ⊗ₜ[ℚ] (bK z : L ⧸ F.layer 2) := by
    have h := LinearMap.congr_fun hS (I (Pi.basisFun ℝ κ z))
    change Hq (Sc (Pi.basisFun ℝ κ z)) = (I (Pi.basisFun ℝ κ z)).val at h
    exact h.trans ((congrArg Subtype.val (realSubmoduleParameterization_basis K bK z)).trans
      (realSubmoduleBasis_coe K bK z))
  have hRcH (z : κ) : Hq (Rc (Pi.basisFun ℝ κ z)) = (1 : ℝ) ⊗ₜ[ℚ] (bK z : L ⧸ F.layer 2) := by
    have h := LinearMap.congr_fun hR (I (Pi.basisFun ℝ κ z))
    change Hq (Rc (Pi.basisFun ℝ κ z)) = (I (Pi.basisFun ℝ κ z)).val at h
    exact h.trans ((congrArg Subtype.val (realSubmoduleParameterization_basis K bK z)).trans
      (realSubmoduleBasis_coe K bK z))
  have hsys (i : σ) : F.realFastCoefficientDirectionMap Wf g.val (Pi.single i 1) =
      small i + ρ g (rational i) + Sc (kc i) := by
    change _ = small i + ρ g (rational i) + S (I (I.symm (k i)))
    rw [LinearEquiv.apply_symm_apply]
    exact hsystem i
  apply F.exists_initialFormalState_of_quotient_section e ω hF W hW g K bK b rows sectionMap hsection
    Sc Rc small rational kc hSRc hsys hScH hRcH hsmall hrational
    (fun i => (hlinear i).symm ▸ (k i).property) T hT C p q hbudget hsectionBound l m hm hmp hsectionGrid
  · intro z i
    exact (congrArg (fun x : Q => |b.equivFun x i|) (hSc z)).le.trans (hSbound z i)
  · intro z
    exact (congrArg (fun x : Q => b.equivFun x ∈ realDenominatorGrid l) (hRc z)).mpr (hRgrid z)
  · exact hsmallBound
  · exact hrationalGrid

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ ι κ ν L : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
  [Fintype κ] [Fintype ν] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val a))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "Wf" => F.fastPointwiseSquare e ω hF (fun _ : σ => 1) W
local notation "Uf" => F.reducedSquareFastRelativeSubmodule (fun _ : σ => 1) Wf
local notation "J" => F.realFirstCoefficientFastSubmodule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "E" => F.RealFirstCoefficientModule (fun _ : σ => 1)
local notation "Q" => (E ⧸ J)
local notation "G" => F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf
local notation "ρ" => F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Wf
local notation "Hq" => F.realFastCoefficientHorizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "Y" => (fun (g : G) i => F.realFastCoefficientDirectionMap Wf (Subtype.val g) (Pi.single i 1))

set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 670000 in
theorem exists_initialFormalState_after_removal
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule) (a g c : G)
    (K : Submodule ℚ (L ⧸ F.layer 2)) (bK : Basis κ ℚ K)
    (b : Basis ν ℝ Q) (rows : ν → FirstCoefficientIndex (fun _ : σ => 1) ω)
    (sectionMap : (ν → ℝ) →ₗ[ℝ] E)
    (hsection : ∀ y, (J).mkQ (sectionMap y) = b.equivFun.symm y)
    (S R : (K.baseChange ℝ) →ₗ[ℝ] Q) (small rational : σ → Q) (k : σ → K.baseChange ℝ)
    (hSR : S = (ρ (a * g * c)).toLinearMap.comp R)
    (hsystem : ∀ i, Y (a * g * c) i = small i + ρ (a * g * c) (rational i) + S (k i))
    (hS : (Hq).comp S = (K.baseChange ℝ).subtype)
    (hR : (Hq).comp R = (K.baseChange ℝ).subtype)
    (haH : ∀ i, Hq (Y a i) = Hq (small i)) (hcH : ∀ i, Hq (Y c i) = Hq (rational i))
    (hlinear : ∀ i, (F.layer 2).mkQ.baseChange ℝ
      (coefficients (F.realAdaptedPolynomialMap (fun _ : σ => 1) g.val.coord) (Finsupp.single i 1)) =
        (k i).val)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (D M B A C p q : ℝ) (hD : 0 ≤ D)
    (haction : ∀ x, ‖basisWeightedCoordinates b (fun i => monomialScale T (rows i).val.1) ((ρ a).symm x)‖ ≤
      D * ‖basisWeightedCoordinates b (fun i => monomialScale T (rows i).val.1) x‖)
    (hsmall : ∀ i, ‖basisWeightedCoordinates b (fun j => monomialScale T (rows j).val.1) (small i)‖ ≤ M / T i)
    (hYa : ∀ i, ‖basisWeightedCoordinates b (fun j => monomialScale T (rows j).val.1) (Y a i)‖ ≤ A / T i)
    (hSbound : ∀ z, ‖basisWeightedCoordinates b (fun i => monomialScale T (rows i).val.1)
      (S (realSubmoduleBasis K bK z))‖ ≤ B)
    (hSBudget : D * B ≤ Real.exp p) (hsmallBudget : D * (M + A) ≤ Real.exp p)
    (hsectionBudget : C * Real.exp p ≤ Real.exp q)
    (hsectionBound : ∀ N : ℝ, 0 ≤ N → ∀ y : ν → ℝ,
      (∀ i, |y i| ≤ N / monomialScale T (rows i).val.1) →
        F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T (C * N) (sectionMap y))
    (l r m : ℕ) (hm : 0 < m) (hmp : (m : ℝ) ≤ Real.exp q)
    (hsectionGrid : ∀ y : ν → ℝ, y ∈ realDenominatorGrid r →
      F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) m (sectionMap y))
    (hRgrid : ∀ z, b.equivFun (R (realSubmoduleBasis K bK z)) ∈ realDenominatorGrid l)
    (hrational : ∀ i, b.equivFun (rational i) ∈ realDenominatorGrid l)
    (hc : ∀ x, b.equivFun x ∈ realDenominatorGrid l → b.equivFun (ρ c x) ∈ realDenominatorGrid r)
    (hYc : ∀ i, b.equivFun (Y c i) ∈ realDenominatorGrid r) :
    ∃ X : F.associatedGradedFiltration.FormalInductionState (F.associatedGradedBasis e ω hF) ω
      (realificationLieSubalgebra (F.fullFastGradedDiagonal W))
      (F.fullFastGradedRelative e ω hF W) (F.gradedHorizontalKernel e ω hF K)
      (F.gradedHorizontalKernelBasis e ω hF K bK) T 2 q,
      X.P = F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g.val := by
  let N := basisWeightedCoordinates b (fun i => monomialScale T (rows i).val.1)
  let Sn := (ρ a).symm.toLinearMap.comp S
  let Rn := (ρ c).toLinearMap.comp R
  let smalln := fun i => (ρ a).symm (small i - Y a i)
  let rationaln := fun i => ρ c (rational i) - Y c i
  have hnSR : Sn = (ρ g).toLinearMap.comp Rn :=
    F.realFastCoefficient_remove_lifts (K := K.baseChange ℝ) Wf a g c S R hSR
  have hnH : (Hq).comp Sn = (K.baseChange ℝ).subtype ∧
      (Hq).comp Rn = (K.baseChange ℝ).subtype :=
    F.realFastCoefficient_remove_horizontal_lifts (K := K.baseChange ℝ) Wf e ω hF a c S R
      (K.baseChange ℝ).subtype hS hR
  have hnSystem (i : σ) := F.realFastCoefficient_remove_derivative Wf e ω hF a g c
    (Pi.single i 1) (small i) (rational i) (S (k i)) (hsystem i)
  have hnHorizontal (i : σ) : Hq (smalln i) = 0 ∧ Hq (rationaln i) = 0 :=
    horizontal_remove_zero Hq (ρ a) (ρ c)
      (F.realFastCoefficientAction_horizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Wf e ω hF a)
      (F.realFastCoefficientAction_horizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Wf e ω hF c)
      (small i) (rational i) (Y a i) (Y c i) (haH i) (hcH i)
  apply F.exists_initialFormalState_of_normalized_quotient e ω hF W hW g K bK b rows sectionMap hsection
    Sn Rn smalln rationaln k hnSR hnSystem hnH.1 hnH.2
    (fun i => (hnHorizontal i).1) (fun i => (hnHorizontal i).2) hlinear T hT C p q
    hsectionBudget hsectionBound r m hm hmp hsectionGrid
  · intro z i
    have hz : ‖N (Sn (realSubmoduleBasis K bK z))‖ ≤ Real.exp p :=
      (haction _).trans ((mul_le_mul_of_nonneg_left (hSbound z) hD).trans hSBudget)
    exact (basisWeightedCoordinates_norm_le_iff b _ (fun j => monomialScale_pos T hT _)
      (Real.exp_pos p).le _).mp hz i
  · exact fun z => hc _ (hRgrid z)
  · intro j i
    have hj : ‖N (smalln j)‖ ≤ Real.exp p / T j :=
      (norm_removed_derivative_bound N (ρ a).symm.toLinearMap (small j) (Y a j)
        D M A (T j) hD (hT j) haction (hsmall j) (hYa j)).trans
          (div_le_div_of_nonneg_right hsmallBudget (hT j).le)
    exact (basisWeightedCoordinates_norm_le_iff b _ (fun i => monomialScale_pos T hT _)
      (div_nonneg (Real.exp_pos p).le (hT j).le) _).mp hj i
  · intro i
    change b.equivFun (ρ c (rational i) - Y c i) ∈ realDenominatorGrid r
    rw [map_sub]
    exact realDenominatorGrid_sub r _ _ (hc _ (hrational i)) (hYc i)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

def ControlledInitialRemovalSpec (s aExp C : ℕ) : Prop :=
    ∀ {σ ι κ ν L : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
      [Fintype κ] [Fintype ν] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
      (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H) →
      ∀ W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded,
      let Wf := F.fastPointwiseSquare e ω hF (fun _ : σ => 1) W
      let E := F.RealFirstCoefficientModule (fun _ : σ => 1)
      let J := F.realFirstCoefficientFastSubmodule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
        (F.reducedSquareFastRelativeSubmodule (fun _ : σ => 1) Wf)
      let Q := E ⧸ J
      let G := F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf
      let ρ := F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Wf
      let Hq := F.realFastCoefficientHorizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
        (F.reducedSquareFastRelativeSubmodule (fun _ : σ => 1) Wf)
      let Y := fun (g : G) i => F.realFastCoefficientDirectionMap Wf g.val (Pi.single i 1)
      BasisGradedSubmodule
        (F.squareFiltration.quotientTop.associatedGradedBasis (F.reducedSquareBasis e ω hF)
          (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω a.val)
          (F.reducedSquareBasis_layers e ω hF))
        (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω a.val) W.toSubmodule →
      ∀ (a g c : G) (K : Submodule ℚ (L ⧸ F.layer 2)) (bK : Basis κ ℚ K)
        (b : Basis ν ℝ Q) (rows : ν → FirstCoefficientIndex (fun _ : σ => 1) ω)
        (sectionMap : (ν → ℝ) →ₗ[ℝ] E),
      (∀ y, J.mkQ (sectionMap y) = b.equivFun.symm y) →
      ∀ (T : σ → ℝ), (∀ i, 0 < T i) → ∀ Kscale : ℝ, 0 ≤ Kscale → Kscale ≤ Real.exp p →
      (∀ M, 0 ≤ M → ∀ x, F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T M x →
        ∀ i, |b.equivFun (J.mkQ x) i| ≤ Kscale * M / monomialScale T (rows i).val.1) →
      (∀ M, 0 ≤ M → ∀ y : ν → ℝ, (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
        F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T (Kscale * M) (sectionMap y)) →
      ∀ l δ : ℕ, 0 < l → 0 < δ → ((δ * l : ℕ) : ℝ) ≤ Real.exp p →
      (∀ m x, F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) m x →
        b.equivFun (J.mkQ x) ∈ realDenominatorGrid (δ * m)) →
      (∀ m (y : ν → ℝ), y ∈ realDenominatorGrid m →
        F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) (δ * m) (sectionMap y)) →
      F.RealAdaptedCoefficientBound e ω hF (fun _ : σ => 1) T
        (Real.exp ((p + 2) ^ aExp)) a.val.coord →
      F.RealAdaptedCoefficientGrid e ω hF (fun _ : σ => 1) (δ * l) c.val.coord →
      ∀ (S R : (K.baseChange ℝ) →ₗ[ℝ] Q) (small rational : σ → Q) (k : σ → K.baseChange ℝ),
      S = (ρ (a * g * c)).toLinearMap.comp R →
      (∀ i, Y (a * g * c) i = small i + ρ (a * g * c) (rational i) + S (k i)) →
      Hq.comp S = (K.baseChange ℝ).subtype → Hq.comp R = (K.baseChange ℝ).subtype →
      (∀ i, Hq (Y a i) = Hq (small i)) → (∀ i, Hq (Y c i) = Hq (rational i)) →
      (∀ i, (F.layer 2).mkQ.baseChange ℝ
        (coefficients (F.realAdaptedPolynomialMap (fun _ : σ => 1) g.val.coord) (Finsupp.single i 1)) =
          (k i).val) →
      (∀ i, ‖basisWeightedCoordinates b (fun j => monomialScale T (rows j).val.1) (small i)‖ ≤
        Real.exp p / T i) →
      (∀ z, ‖basisWeightedCoordinates b (fun i => monomialScale T (rows i).val.1)
        (S (realSubmoduleBasis K bK z))‖ ≤ Real.exp p) →
      (∀ z, b.equivFun (R (realSubmoduleBasis K bK z)) ∈ realDenominatorGrid l) →
      (∀ i, b.equivFun (rational i) ∈ realDenominatorGrid l) →
      ∃ X : F.associatedGradedFiltration.FormalInductionState (F.associatedGradedBasis e ω hF) ω
        (realificationLieSubalgebra (F.fullFastGradedDiagonal W))
        (F.fullFastGradedRelative e ω hF W) (F.gradedHorizontalKernel e ω hF K)
        (F.gradedHorizontalKernelBasis e ω hF K bK) T 2 ((p + C) ^ C),
        X.P = F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g.val

theorem exists_controlled_initialFormalState_after_removal (s aExp : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ControlledInitialRemovalSpec s aExp C := by
  have hslowExists := exists_fastCoefficient_slow_removal_bound s aExp
  obtain ⟨cS, _, hslow⟩ := hslowExists
  have hgridExists := exists_fastCoefficient_rational_removal_grid s
  obtain ⟨cR, _, hgrid⟩ := hgridExists
  obtain ⟨C, hC, hbudget⟩ := exists_initial_removal_budget cS cR
  refine ⟨C, hC, ?_⟩
  intro σ ι κ ν L _ _ _ _ _ _ _ F e ω hF H p hH hp hι hσ hHp hstructure
    W Wf E J Q G ρ Hq Y hW a g c K bK b rows sectionMap hsection T hT Kscale hKscale hKscalep
    hprojection hsectionBound l δ hl hδ hδlp hprojectionGrid hsectionGrid ha hc
    S R small rational k hSR hsystem hS hR haH hcH hlinear hsmall hSbound hRgrid hrational
  have hδp : (δ : ℝ) ≤ Real.exp p := by
    have hlone : (1 : ℝ) ≤ l := by exact_mod_cast hl
    calc
      (δ : ℝ) ≤ (δ : ℝ) * l := le_mul_of_one_le_right (Nat.cast_nonneg _) hlone
      _ = ((δ * l : ℕ) : ℝ) := (Nat.cast_mul _ _).symm
      _ ≤ Real.exp p := hδlp
  have hslowData := hslow F e ω hF H p hH hp hι hσ hHp hstructure
    Wf b sectionMap hsection rows T hT Kscale hKscale hKscalep hprojection hsectionBound a ha
  have hgridData := hgrid F e ω hF H p hH hp hι hσ hHp hstructure
    Wf b sectionMap hsection l (δ * l) δ (Nat.mul_pos hδ hl) hδlp hδ hδp
    (hsectionGrid l) hprojectionGrid
  obtain ⟨r, hr, hrp, hactionGrid⟩ := hgridData
  have hcData := hactionGrid c hc
  have hYc : ∀ i, b.equivFun (Y c i) ∈ realDenominatorGrid r := by
    intro i
    have hcast : (fun j => (((Pi.single i 1 : σ → ℤ) j) : ℝ)) =
        (Pi.single i 1 : σ → ℝ) := by
      funext j
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    have hi := hcData.2.1 (Pi.single i 1)
    rw [hcast] at hi
    exact hi
  obtain ⟨hSBudget, hsmallBudget, hsectionBudget, hgridBudget⟩ := hbudget p hp
  have hsectionFinal : Kscale * Real.exp (p + 1 + 2 * (p + cS) ^ cS) ≤
      Real.exp ((p + C) ^ C) :=
    (mul_le_mul_of_nonneg_right hKscalep (Real.exp_nonneg _)).trans hsectionBudget
  have hdenomFinal : ((δ * r : ℕ) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hδp hrp (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans hgridBudget
  exact F.exists_initialFormalState_after_removal e ω hF W hW a g c K bK b rows sectionMap hsection
    S R small rational k hSR hsystem hS hR haH hcH hlinear T hT
    (Real.exp ((p + cS) ^ cS)) (Real.exp p) (Real.exp p) (Real.exp ((p + cS) ^ cS))
    Kscale (p + 1 + 2 * (p + cS) ^ cS) ((p + C) ^ C) (Real.exp_nonneg _)
    hslowData.1 hsmall hslowData.2.1 hSbound hSBudget hsmallBudget
    hsectionFinal hsectionBound l r (δ * r) (Nat.mul_pos hδ hr) hdenomFinal
    (hsectionGrid r) hRgrid hrational hcData.1 hYc

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

universe uσ uι uκ uν uL

variable {σ : Type uσ} {ι : Type uι} {κ : Type uκ} {ν : Type uν} {L : Type uL}
  [Fintype σ] [DecidableEq σ] [Fintype ι]
  [Fintype κ] [Fintype ν] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val a))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "Wf" => F.fastPointwiseSquare e ω hF (fun _ : σ => 1) W
local notation "Uf" => F.reducedSquareFastRelativeSubmodule (fun _ : σ => 1) Wf
local notation "J" => F.realFirstCoefficientFastSubmodule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "E" => F.RealFirstCoefficientModule (fun _ : σ => 1)
local notation "Q" => (E ⧸ J)
local notation "G" => F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf
local notation "ρ" => F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Wf
local notation "Hq" => F.realFastCoefficientHorizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "Y" => (fun (g : G) i => F.realFastCoefficientDirectionMap Wf (Subtype.val g) (Pi.single i 1))
local notation "UH" => Submodule.baseChange ℝ (F.layerOneGradedSubmodule e ω hF (F.fullFastGradedDiagonal W))
local notation "cH" => Basis.equivFun (Basis.baseChange ℝ (F.layerOneBasis e ω hF))

def HorizontalInitialStateSpec (aExp C : ℕ) : Prop :=
  ∀ (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hstructure : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (_hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (g₀ : G) (_hzero : coefficients (F.realAdaptedPolynomialMap (fun _ : σ => 1) g₀.val.coord) 0 = 0)
    (K : Submodule ℚ (L ⧸ F.layer 2)) (bK : Basis κ ℚ K)
    (b : Basis ν ℝ Q) (rows : ν → FirstCoefficientIndex (fun _ : σ => 1) ω)
    (sectionMap : (ν → ℝ) →ₗ[ℝ] E)
    (_hsection : ∀ y, (J).mkQ (sectionMap y) = b.equivFun.symm y)
    (T : σ → ℝ) (_hT : ∀ i, 0 < T i)
    (Kscale : ℝ) (_hKscale : 0 ≤ Kscale) (_hKscalep : Kscale ≤ Real.exp p)
    (_hprojection : ∀ M, 0 ≤ M → ∀ x, F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T M x →
      ∀ i, |b.equivFun ((J).mkQ x) i| ≤ Kscale * M / monomialScale T (rows i).val.1)
    (_hsectionBound : ∀ M, 0 ≤ M → ∀ y : ν → ℝ,
      (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
        F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T (Kscale * M) (sectionMap y))
    (l δ : ℕ) (_hl : 0 < l) (_hδ : 0 < δ) (_hδlp : ((δ * l : ℕ) : ℝ) ≤ Real.exp p)
    (_hprojectionGrid : ∀ m x, F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) m x →
      b.equivFun ((J).mkQ x) ∈ realDenominatorGrid (δ * m))
    (_hsectionGrid : ∀ m (y : ν → ℝ), y ∈ realDenominatorGrid m →
      F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) (δ * m) (sectionMap y))
    (S R : (K.baseChange ℝ) →ₗ[ℝ] Q) (small rational : σ → Q) (k : σ → K.baseChange ℝ)
    (_hSR : S = (ρ g₀).toLinearMap.comp R)
    (_hsystem : ∀ i, Y g₀ i = small i + ρ g₀ (rational i) + S (k i))
    (_hS : (Hq).comp S = (K.baseChange ℝ).subtype)
    (_hR : (Hq).comp R = (K.baseChange ℝ).subtype)
    (_hsmallH : ∀ i, Hq (small i) ∈ UH) (_hrationalH : ∀ i, Hq (rational i) ∈ UH)
    (_hkH : ∀ i, (k i).val ∈ UH)
    (_hsmall : ∀ i, ‖basisWeightedCoordinates b (fun j => monomialScale T (rows j).val.1) (small i)‖ ≤
      Real.exp p / T i)
    (_hSbound : ∀ z, ‖basisWeightedCoordinates b (fun i => monomialScale T (rows i).val.1)
      (S (realSubmoduleBasis K bK z))‖ ≤ Real.exp p)
    (_hRgrid : ∀ z, b.equivFun (R (realSubmoduleBasis K bK z)) ∈ realDenominatorGrid l)
    (_hrational : ∀ i, b.equivFun (rational i) ∈ realDenominatorGrid l),
    ∃ a g c : G, a * g * c = g₀ ∧
      F.RealAdaptedCoefficientBound e ω hF (fun _ : σ => 1) T (Real.exp ((p + 2) ^ aExp)) a.val.coord ∧
      F.RealAdaptedCoefficientGrid e ω hF (fun _ : σ => 1) (δ * l) c.val.coord ∧
      ∃ X : F.associatedGradedFiltration.FormalInductionState (F.associatedGradedBasis e ω hF) ω
        (realificationLieSubalgebra (F.fullFastGradedDiagonal W))
        (F.fullFastGradedRelative e ω hF W) (F.gradedHorizontalKernel e ω hF K)
        (F.gradedHorizontalKernelBasis e ω hF K bK) T 2 ((p + C) ^ C),
        X.P = F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g.val

theorem exists_initialFormalState_of_horizontal_data
    (aExp C : ℕ) (haExp : 2 ≤ aExp)
    (hcontrol : ControlledInitialRemovalSpec.{uσ, uι, uκ, uν, uL} s aExp C) :
    F.HorizontalInitialStateSpec (σ := σ) (κ := κ) (ν := ν) e ω hF W aExp C := by
  intro H p hH hp hι hσ hHp hstructure hW g₀ hzero K bK b rows sectionMap hsection
    T hT Kscale hKscale hKscalep hprojection hsectionBound l δ hl hδ hδlp
    hprojectionGrid hsectionGrid S R small rational k hSR hsystem hS hR
    hsmallH hrationalH hkH hsmall hSbound hRgrid hrational
  have hraw := hcontrol (σ := σ) (ι := ι) (κ := κ) (ν := ν) (L := L)
    F e ω hF H p hH hp hι hσ hHp hstructure W
  have hraw' := hraw hW
  have hfinish (a g c : G) (hfactor : a * g * c = g₀)
      (habound : F.RealAdaptedCoefficientBound e ω hF (fun _ : σ => 1) T
        (Real.exp ((p + 2) ^ aExp)) a.val.coord)
      (hcgrid : F.RealAdaptedCoefficientGrid e ω hF (fun _ : σ => 1) (δ * l) c.val.coord)
      (hlinear : ∀ i, (F.layer 2).mkQ.baseChange ℝ
        (coefficients (F.realAdaptedPolynomialMap (fun _ : σ => 1) g.val.coord) (Finsupp.single i 1)) =
          (k i).val)
      (haH : ∀ i, Hq (Y a i) = Hq (small i))
      (hcH : ∀ i, Hq (Y c i) = Hq (rational i)) :
      ∃ X : F.associatedGradedFiltration.FormalInductionState (F.associatedGradedBasis e ω hF) ω
        (realificationLieSubalgebra (F.fullFastGradedDiagonal W))
        (F.fullFastGradedRelative e ω hF W) (F.gradedHorizontalKernel e ω hF K)
        (F.gradedHorizontalKernelBasis e ω hF K bK) T 2 ((p + C) ^ C),
        X.P = F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g.val := by
    as_aux_lemma =>
      have hSR' : S = (ρ (a * g * c)).toLinearMap.comp R := by
        simpa only [hfactor] using hSR
      have hsystem' (i : σ) : Y (a * g * c) i = small i + ρ (a * g * c) (rational i) + S (k i) := by
        simpa only [hfactor] using hsystem i
      have hresult := hraw' a g c K bK b rows sectionMap hsection T hT Kscale hKscale hKscalep
        hprojection hsectionBound l δ hl hδ hδlp hprojectionGrid hsectionGrid habound hcgrid
        S R small rational k hSR' hsystem' hS hR haH hcH hlinear hsmall hSbound hRgrid hrational
      exact hresult
  have hsize : Kscale * Real.exp p ≤ Real.exp ((p + 2) ^ aExp) := by
    calc
      _ ≤ Real.exp p * Real.exp p :=
        mul_le_mul_of_nonneg_right hKscalep (Real.exp_nonneg _)
      _ = Real.exp (2 * p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((p + 2) ^ aExp) := by
        apply Real.exp_le_exp.mpr
        exact (show 2 * p ≤ (p + 2) ^ 2 by nlinarith [sq_nonneg p]).trans
          (pow_le_pow_right₀ (by linarith) haExp)
  have hsmallHorizontalBound (i : σ) :
      ‖cH (Hq (small i))‖ ≤ Real.exp ((p + 2) ^ aExp) / T i := by
    calc
      _ ≤ Kscale * ‖basisWeightedCoordinates b (fun j => monomialScale T (rows j).val.1) (small i)‖ :=
        F.realFastCoefficientHorizontal_section_norm_bound e ω hF (fun _ => 1)
          (fun _ => Nat.zero_lt_one) Uf b sectionMap hsection rows T hT
          Kscale hKscale hsectionBound (small i)
      _ ≤ Kscale * (Real.exp p / T i) := mul_le_mul_of_nonneg_left (hsmall i) hKscale
      _ = (Kscale * Real.exp p) / T i := (mul_div_assoc _ _ _).symm
      _ ≤ _ := div_le_div_of_nonneg_right hsize (hT i).le
  have hrationalHorizontalGrid (i : σ) : cH (Hq (rational i)) ∈ realDenominatorGrid (δ * l) :=
    F.realFastCoefficientHorizontal_section_grid e ω hF (fun _ => 1)
      (fun _ => Nat.zero_lt_one) Uf b sectionMap hsection l (δ * l)
      (hsectionGrid l) (rational i) (hrational i)
  have hnorm := F.realFast_controlled_horizontal_factorization e ω hF
    (F.fullFastGradedDiagonal W) Wf
    (F.fullFastPointwise_image_le e ω hF (fun _ => 1) (fun _ => Nat.zero_lt_one) W hW)
    g₀ hzero (K.baseChange ℝ) S R hSR hS hR small rational k hsystem hsmallH hrationalH hkH
    T hT (Real.exp ((p + 2) ^ aExp)) (Real.exp_nonneg _) hsmallHorizontalBound
    (δ * l) hrationalHorizontalGrid
  obtain ⟨a, g, c, hfactor, habound, hcgrid, hlinear, haH, hcH⟩ := hnorm
  exact ⟨a, g, c, hfactor, habound, hcgrid, hfinish a g c hfactor habound hcgrid hlinear haH hcH⟩

theorem exists_horizontal_initialState_bound (s aExp : ℕ) (haExp : 2 ≤ aExp) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {σ : Type uσ} {ι : Type uι} {κ : Type uκ} {ν : Type uν} {L : Type uL}
        [Fintype σ] [DecidableEq σ] [Fintype ι]
        [Fintype κ] [Fintype ν] [LieRing L] [LieAlgebra ℚ L]
        (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
        (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded),
        F.HorizontalInitialStateSpec (σ := σ) (κ := κ) (ν := ν) e ω hF W aExp C := by
  have h := exists_controlled_initialFormalState_after_removal.{uσ, uι, uκ, uν, uL} s aExp
  obtain ⟨C, hC, hcontrol⟩ := h
  refine ⟨C, hC, ?_⟩
  intro σ ι κ ν L _ _ _ _ _ _ _ F e ω hF W
  exact F.exists_initialFormalState_of_horizontal_data e ω hF W aExp C haExp hcontrol

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

universe uσ uι uκ uν uτ uL

variable {σ : Type uσ} {ι : Type uι} {κ : Type uκ} {ν : Type uν} {τ : Type uτ} {L : Type uL}
  [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] [Fintype ν] [Fintype τ]
  [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)

local notation "ωW" => (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val a))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "Wf" => F.fastPointwiseSquare e ω hF (fun _ : σ => 1) W
local notation "Uf" => F.reducedSquareFastRelativeSubmodule (fun _ : σ => 1) Wf
local notation "J" => F.realFirstCoefficientFastSubmodule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "E" => F.RealFirstCoefficientModule (fun _ : σ => 1)
local notation "Q" => (E ⧸ J)
local notation "G" => F.realFastDiagonalSubgroup (fun _ : σ => 1) Wf
local notation "ρ" => F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Wf
local notation "Hq" => F.realFastCoefficientHorizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "Y" => (fun (g : G) i => F.realFastCoefficientDirectionMap Wf (Subtype.val g) (Pi.single i 1))
local notation "cH" => Basis.equivFun (Basis.baseChange ℝ (F.layerOneBasis e ω hF))

def AbsorbedInitialStateSpec (C : ℕ) : Prop :=
  ∀ (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hstructure : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (_hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (v : τ → F.squareFiltration.quotientTop.AssociatedGraded)
    (_hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (_hheight : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H)
    (_hsize : ((Fintype.card τ + Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ≤ p)
    (g₀ : G) (_hzero : coefficients (F.realAdaptedPolynomialMap (fun _ : σ => 1) g₀.val.coord) 0 = 0)
    (K : Submodule ℚ (L ⧸ F.layer 2)) (bK : Basis κ ℚ K)
    (_hKb : ∀ i j, RationalHeightLE ((F.layerOneBasis e ω hF).repr (bK j).val i) H)
    (b : Basis ν ℝ Q) (rows : ν → FirstCoefficientIndex (fun _ : σ => 1) ω)
    (sectionMap : (ν → ℝ) →ₗ[ℝ] E)
    (_hsection : ∀ y, (J).mkQ (sectionMap y) = b.equivFun.symm y)
    (T : σ → ℝ) (_hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    (Kscale : ℝ) (_hKscale : 0 ≤ Kscale) (_hKscalep : Kscale ≤ Real.exp p)
    (_hprojection : ∀ M, 0 ≤ M → ∀ x, F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T M x →
      ∀ i, |b.equivFun ((J).mkQ x) i| ≤ Kscale * M / monomialScale T (rows i).val.1)
    (_hsectionBound : ∀ M, 0 ≤ M → ∀ y : ν → ℝ,
      (∀ i, |y i| ≤ M / monomialScale T (rows i).val.1) →
        F.FirstCoefficientSlowBound e ω hF (fun _ : σ => 1) T (Kscale * M) (sectionMap y))
    (l δ : ℕ) (_hl : 0 < l) (_hδ : 0 < δ) (_hδlp : ((δ * l : ℕ) : ℝ) ≤ Real.exp p)
    (_hprojectionGrid : ∀ m x, F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) m x →
      b.equivFun ((J).mkQ x) ∈ realDenominatorGrid (δ * m))
    (_hsectionGrid : ∀ m (y : ν → ℝ), y ∈ realDenominatorGrid m →
      F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) (δ * m) (sectionMap y))
    (S R : (K.baseChange ℝ) →ₗ[ℝ] Q) (small rational : σ → Q) (k : σ → K.baseChange ℝ)
    (_hSR : S = (ρ g₀).toLinearMap.comp R)
    (_hsystem : ∀ i, Y g₀ i = small i + ρ g₀ (rational i) + S (k i))
    (_hS : (Hq).comp S = (K.baseChange ℝ).subtype)
    (_hR : (Hq).comp R = (K.baseChange ℝ).subtype)
    (_hsmallH : ∀ i, ‖cH (Hq (small i))‖ ≤ Real.exp p / T i)
    (_hsmall : ∀ i, ‖basisWeightedCoordinates b (fun j => monomialScale T (rows j).val.1) (small i)‖ ≤
      Real.exp p / T i)
    (_hSbound : ∀ x, ‖basisWeightedCoordinates b (fun i => monomialScale T (rows i).val.1) (S x)‖ ≤
      Real.exp p * ‖cH x.val‖)
    (_hRgrid : ∀ z, b.equivFun (R (realSubmoduleBasis K bK z)) ∈ realDenominatorGrid l)
    (_hrational : ∀ i, b.equivFun (rational i) ∈ realDenominatorGrid l),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp (absorbedInitialParameter p) ∧
      ∃ a g c : G, a * g * c = g₀ ∧
        F.RealAdaptedCoefficientBound e ω hF (fun _ : σ => 1) T
          (Real.exp ((absorbedInitialParameter p + 2) ^ 2)) a.val.coord ∧
        F.RealAdaptedCoefficientGrid e ω hF (fun _ : σ => 1) d c.val.coord ∧
        ∃ X : F.associatedGradedFiltration.FormalInductionState (F.associatedGradedBasis e ω hF) ω
          (realificationLieSubalgebra (F.fullFastGradedDiagonal W))
          (F.fullFastGradedRelative e ω hF W) (F.gradedHorizontalKernel e ω hF K)
          (F.gradedHorizontalKernelBasis e ω hF K bK) T 2 ((absorbedInitialParameter p + C) ^ C),
          X.P = F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g.val

theorem exists_initialFormalState_after_absorption (C : ℕ)
    (hinit : F.HorizontalInitialStateSpec (σ := σ) (κ := κ) (ν := ν) e ω hF W 2 C) :
    F.AbsorbedInitialStateSpec (σ := σ) (κ := κ) (ν := ν) (τ := τ) e ω hF W C := by
  intro H p hH hp hι hσ hHp hstructure hW v hv hheight hsize g₀ hzero K bK hKb
    b rows sectionMap hsection T hT Kscale hKscale hKscalep hprojection hsectionBound
    l δ hl hδ hδlp hprojectionGrid hsectionGrid S R small rational k hSR hsystem hS hR
    hsmallH hsmall hSbound hRgrid hrational
  let N := basisWeightedCoordinates b (fun i => monomialScale T (rows i).val.1)
  let A := submoduleBasisMatrix (F.layerOneBasis e ω hF) K bK
  have hAspan := realSubmoduleBasis_matrix_span (F.layerOneBasis e ω hF) K bK
  have hAcol := realSubmoduleBasis_matrix_coordinates (F.layerOneBasis e ω hF) K bK
  have hA : ∀ i j, RationalHeightLE (A i j) H := hKb
  have hTpos (i : σ) : 0 < T i := (Real.exp_pos _).trans_le (hT i)
  have hrH (i : σ) : cH (Hq (rational i)) ∈ realDenominatorGrid (δ * l) :=
    F.realFastCoefficientHorizontal_section_grid e ω hF (fun _ => 1) (fun _ => Nat.zero_lt_one)
      Uf b sectionMap hsection l (δ * l) (hsectionGrid l) (rational i) (hrational i)
  have habs := F.exists_fullFast_derivative_absorption e ω hF W hW v hv g₀ hzero
    (K.baseChange ℝ) A hAspan (realSubmoduleBasis K bK) hAcol S R hSR hS hR
    b.equivFun.toLinearMap N l l hRgrid hH (Nat.mul_pos hδ hl) hheight hA hp hsize hHp hδlp
    T hT (Real.exp p) (Real.exp p) (Real.exp_nonneg _) hSbound small rational k hsystem
    hsmallH hsmall hrH hrational
  obtain ⟨m, hm, hmp, ks, kr, habs⟩ := habs
  let small₀ := fun i => small i - S (ks i)
  let rational₀ := fun i => rational i - R (kr i)
  let k₀ := fun i => k i + ks i + kr i
  let l₀ := l * (l * m)
  have hbudget := absorbedInitialParameter_bounds hp
  have hep : Real.exp p ≤ Real.exp (absorbedInitialParameter p) := Real.exp_le_exp.mpr hbudget.1
  have hlp : (l : ℝ) ≤ Real.exp p := by
    have hd : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
    have h := le_mul_of_one_le_left (Nat.cast_nonneg l) hd
    exact h.trans (by simpa only [Nat.cast_mul] using hδlp)
  have hδp : (δ : ℝ) ≤ Real.exp p := by
    have hlone : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have h := le_mul_of_one_le_right (Nat.cast_nonneg δ) hlone
    exact h.trans (by simpa only [Nat.cast_mul] using hδlp)
  have hl₀ : 0 < l₀ := Nat.mul_pos hl (Nat.mul_pos hl hm)
  have hdenom : ((δ * l₀ : ℕ) : ℝ) ≤ Real.exp (absorbedInitialParameter p) := by
    simp only [l₀, Nat.cast_mul]
    apply le_trans _ hbudget.2.2
    gcongr
  have hRgrid₀ (z : κ) : b.equivFun (R (realSubmoduleBasis K bK z)) ∈ realDenominatorGrid l₀ :=
    realDenominatorGrid_subset_of_dvd hl (dvd_mul_right l (l * m)) (hRgrid z)
  have hsmall₀ (i : σ) : ‖N (small₀ i)‖ ≤ Real.exp (absorbedInitialParameter p) / T i := by
    have hi := (habs i).2.2.2.2.2.1
    exact hi.trans (div_le_div_of_nonneg_right hbudget.2.1 (hTpos i).le)
  have hSbasis (z : κ) : ‖N (S (realSubmoduleBasis K bK z))‖ ≤
      Real.exp (absorbedInitialParameter p) := by
    have hnorm : ‖cH (realSubmoduleBasis K bK z).val‖ ≤ (H : ℝ) := by
      rw [hAcol z]
      apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg H)).mpr
      intro i
      exact (hA i z).abs_real_le
    have htwo : 2 * p ≤ absorbedInitialParameter p := by
      unfold absorbedInitialParameter
      have h19 : 0 ≤ (p + 2) ^ 19 := by positivity
      have h36 : 0 ≤ (p + 2) ^ 36 := by positivity
      linarith
    calc
      _ ≤ Real.exp p * (H : ℝ) := (hSbound _).trans (mul_le_mul_of_nonneg_left hnorm (Real.exp_nonneg _))
      _ ≤ Real.exp p * Real.exp p := mul_le_mul_of_nonneg_left hHp (Real.exp_nonneg _)
      _ = Real.exp (2 * p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr htwo
  have hout := hinit H (absorbedInitialParameter p) hH (absorbedInitialParameter_nonneg hp)
    (hι.trans hbudget.1) (hσ.trans hbudget.1) (hHp.trans hep) hstructure hW g₀ hzero K bK
    b rows sectionMap hsection T hTpos Kscale hKscale (hKscalep.trans hep) hprojection hsectionBound
    l₀ δ hl₀ hδ hdenom hprojectionGrid hsectionGrid S R small₀ rational₀ k₀ hSR
    (fun i => (habs i).2.2.2.1) hS hR (fun i => (habs i).1)
    (fun i => (habs i).2.1) (fun i => (habs i).2.2.1)
    hsmall₀ hSbasis hRgrid₀ (fun i => (habs i).2.2.2.2.2.2.2)
  exact ⟨δ * l₀, Nat.mul_pos hδ hl₀, hdenom, hout⟩

theorem exists_absorbed_initialState_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {σ : Type uσ} {ι : Type uι} {κ : Type uκ} {ν : Type uν} {τ : Type uτ} {L : Type uL}
        [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] [Fintype ν] [Fintype τ]
        [LieRing L] [LieAlgebra ℚ L]
        (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
        (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded),
        F.AbsorbedInitialStateSpec (σ := σ) (κ := κ) (ν := ν) (τ := τ) e ω hF W C := by
  have h := exists_horizontal_initialState_bound.{uσ, uι, uκ, uν, uL} s 2 (by decide)
  obtain ⟨C, hC, hinit⟩ := h
  refine ⟨C, hC, ?_⟩
  intro σ ι κ ν τ L _ _ _ _ _ _ _ _ F e ω hF W
  exact F.exists_initialFormalState_after_absorption e ω hF W C (hinit F e ω hF W)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

universe uσ uι uτ uL

variable {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
  [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ]
  [LieRing L] [LieAlgebra ℚ L] {s a d : ℕ}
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
local notation "Hq" => F.realFastCoefficientHorizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) Uf
local notation "cH" => Basis.equivFun (Basis.baseChange ℝ (F.layerOneBasis e ω hF))

def ExtractedInitialStateSpec (C : ℕ) : Prop :=
  ∀ (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hτ : (Fintype.card τ : ℝ) ≤ p) (_hap : (a : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hstructure : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (_hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (v : τ → F.squareFiltration.quotientTop.AssociatedGraded)
    (_hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (_hheight : ∀ j i, RationalHeightLE ((bW).repr (v j) i) H)
    (g₀ : G) (_hzero : coefficients (F.realAdaptedPolynomialMap (fun _ : σ => 1) g₀.val.coord) 0 = 0)
    (b : Basis (Fin d) ℝ Q) (rows : Fin d → FirstCoefficientIndex (fun _ : σ => 1) ω)
    (ha : a ≤ d) (η : (Fin a → ℝ) ≃ₗ[ℝ] (ℝ ⊗[ℚ] (L ⧸ F.layer 2)))
    (_hη : ∀ x, η (fun i => b.equivFun x (Fin.castLE ha i)) = Hq x)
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
    (T : σ → ℝ) (_hT : ∀ i, Real.exp ((p + C) ^ C) ≤ T i)
    (B : ℝ) (_hB : 0 ≤ B) (_hBp : B ≤ Real.exp p)
    (D : CoordinateDerivativeSystem ha T
      (b.equivFun.toLinearMap.comp (F.realFastCoefficientDirectionMap Wf g₀.val))
      (b.equivFun.symm.trans ((ρ g₀).trans b.equivFun))
      (fun i => monomialScale T (rows i).val.1) B),
    D.k ≤ a ∧ ∃ (K : Submodule ℚ (L ⧸ F.layer 2)) (bK : Basis (Fin D.k) ℚ K),
      ∃ Hk : ℕ, 1 ≤ Hk ∧ (Hk : ℝ) ≤ Real.exp ((p + 2) ^ 3) ∧
        (∀ i j, RationalHeightLE ((F.layerOneBasis e ω hF).repr (bK j).val i) Hk) ∧
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∃ x g z : G, x * g * z = g₀ ∧
            F.RealAdaptedCoefficientBound e ω hF (fun _ : σ => 1) T
              (Real.exp ((p + C) ^ C)) x.val.coord ∧
            F.RealAdaptedCoefficientGrid e ω hF (fun _ : σ => 1) m z.val.coord ∧
            ∃ X : F.associatedGradedFiltration.FormalInductionState (F.associatedGradedBasis e ω hF) ω
              (realificationLieSubalgebra (F.fullFastGradedDiagonal W))
              (F.fullFastGradedRelative e ω hF W) (F.gradedHorizontalKernel e ω hF K)
              (F.gradedHorizontalKernelBasis e ω hF K bK) T 2 ((p + C) ^ C),
              X.P = F.realAdaptedGradedPolynomialHom e ω hF (fun _ : σ => 1) g.val

theorem exists_initialFormalState_from_extraction (C D : ℕ)
    (hbudget : ∀ p : ℝ, 0 ≤ p →
      separationBudget (extractedInitialParameter p) ≤ (p + D) ^ D ∧
      absorbedInitialParameter (extractedInitialParameter p) ≤ (p + D) ^ D ∧
      (absorbedInitialParameter (extractedInitialParameter p) + 2) ^ 2 ≤ (p + D) ^ D ∧
      (absorbedInitialParameter (extractedInitialParameter p) + C) ^ C ≤ (p + D) ^ D)
    (habs : ∀ r : ℕ, F.AbsorbedInitialStateSpec (σ := σ) (κ := Fin r) (ν := Fin d)
      (τ := τ) e ω hF W C) :
    F.ExtractedInitialStateSpec (σ := σ) (τ := τ) (a := a) (d := d) e ω hF W D := by
  intro H p hH hp hι hσ hτ hap hHp hstructure hW v hv hheight g₀ hzero
    b rows ha η hη sectionMap hsection Cscale hC hCp hweighted δ hδ hδp
    hprojectionGrid hsectionGrid T hT B hB hBp sys
  let q := extractedInitialParameter p
  have hq := extractedInitialParameter_controls hp
  have hqpos : 0 ≤ q := hp.trans hq.1
  have hep : Real.exp p ≤ Real.exp q := Real.exp_le_exp.mpr hq.1
  have hb := hbudget p hp
  have hTpos (i : σ) : 0 < T i := (Real.exp_pos _).trans_le (hT i)
  have hTq (i : σ) : Real.exp (separationBudget q) ≤ T i :=
    (Real.exp_le_exp.mpr hb.1).trans (hT i)
  have hgrid (y : Fin d → ℝ) (hy : y ∈ realDenominatorGrid 1) :
      F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) δ (sectionMap y) :=
    (congrArg (fun n => F.FirstCoefficientGrid e ω hF (fun _ : σ => 1) n (sectionMap y))
      (Nat.mul_one δ)).mp (hsectionGrid 1 y hy)
  have hnative := F.exists_native_coordinate_derivative_system e ω hF Wf
    b rows ha η hη sectionMap hsection Cscale hC hweighted δ hδ hgrid T hTpos
    g₀ B hB sys p hp hap hδp hCp (sys.height_le.trans hBp)
  obtain ⟨hk, K, bK, Hk, hHk, hHkp, hKheight, l, hl, hlB, S, R, hSR, hS, hR,
    hSnorm, hRgrid, small, rational, k, hsystem, hrgrid, hsmall, hsmallH⟩ := hnative
  have hcommon : ((max H Hk : ℕ) : ℝ) ≤ Real.exp q := by
    rw [Nat.cast_max]
    exact max_le (hHp.trans hep) (hHkp.trans (Real.exp_le_exp.mpr hq.2.2))
  have hkcard : (Fintype.card (Fin sys.k) : ℝ) ≤ p := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr hk).trans hap
  have hsize : ((Fintype.card τ + Fintype.card ι + Fintype.card (Fin sys.k) : ℕ) : ℝ) ≤ q := by
    rw [Nat.cast_add, Nat.cast_add]
    calc
      _ ≤ p + p + p := add_le_add (add_le_add hτ hι) hkcard
      _ ≤ q := by linarith [hq.2.1]
  have hproducts := extractedInitialParameter_products hp hB hBp hC hCp δ l hδp hlB
  have hsmallq (i : σ) :
      ‖basisWeightedCoordinates b (fun j => monomialScale T (rows j).val.1) (small i)‖ ≤
        Real.exp q / T i :=
    (hsmall i).trans (div_le_div_of_nonneg_right (hBp.trans hep) (hTpos i).le)
  have hsmallHq (i : σ) : ‖cH (Hq (small i))‖ ≤ Real.exp q / T i := by
    have hCB : Cscale * B ≤ Real.exp q := (mul_comm Cscale B).trans_le hproducts.1
    exact (hsmallH i).trans (div_le_div_of_nonneg_right hCB (hTpos i).le)
  have hSq (x : K.baseChange ℝ) :
      ‖basisWeightedCoordinates b (fun j => monomialScale T (rows j).val.1) (S x)‖ ≤
        Real.exp q * ‖cH x.val‖ :=
    (hSnorm x).trans (mul_le_mul_of_nonneg_right hproducts.1 (norm_nonneg _))
  have hout := habs sys.k (max H Hk) q (hH.trans (le_max_left _ _)) hqpos
    (hι.trans hq.1) (hσ.trans hq.1) hcommon
    (fun i j k => (hstructure i j k).mono (le_max_left _ _)) hW v hv
    (fun j i => (hheight j i).mono (le_max_left _ _)) hsize g₀ hzero K bK
    (fun i j => (hKheight i j).mono (le_max_right _ _)) b rows sectionMap hsection T hTq
    Cscale hC (hCp.trans hep) (fun M hM => (hweighted T hTpos M hM).1)
    (fun M hM => (hweighted T hTpos M hM).2) l δ hl hδ hproducts.2
    hprojectionGrid hsectionGrid S R small rational k hSR hsystem hS hR
    hsmallHq hsmallq hSq hRgrid hrgrid
  obtain ⟨m, hm, hmp, x, g, z, hfactor, hx, hz, X, hX⟩ := hout
  refine ⟨hk, K, bK, Hk, hHk, hHkp, hKheight, m, hm,
    hmp.trans (Real.exp_le_exp.mpr hb.2.1), x, g, z, hfactor, ?_, hz,
    X.enlarge hb.2.2.2 hTpos, hX⟩
  exact F.realAdaptedCoefficientBound_mono e ω hF (fun _ => 1) T hTpos
    (Real.exp_le_exp.mpr hb.2.2.1) x.val.coord hx

theorem exists_extracted_initialState_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {σ : Type uσ} {ι : Type uι} {τ : Type uτ} {L : Type uL}
        [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ] [LieRing L] [LieAlgebra ℚ L]
        (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
        (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded) (a d : ℕ),
        F.ExtractedInitialStateSpec (σ := σ) (τ := τ) (a := a) (d := d) e ω hF W C := by
  have h := exists_absorbed_initialState_bound.{uσ, uι, 0, 0, uτ, uL} s
  obtain ⟨C, _, habs⟩ := h
  obtain ⟨D, hD, hbudget⟩ := exists_extractedInitialParameter_budget C
  refine ⟨D, hD, ?_⟩
  intro σ ι τ L _ _ _ _ _ _ F e ω hF W a d
  exact F.exists_initialFormalState_from_extraction e ω hF W C D hbudget
    (fun r => habs (κ := Fin r) (ν := Fin d) F e ω hF W)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeDilationOrbit
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem realifiedDilationPairPolynomial_adapted (q : ℚ)
    (p : VectorPolynomial σ ℚ (F.ordinary.realification.dilationPairSubalgebra q))
    (hp : (F.realification.dilationPairMultidegree q).Adapted p) :
    (F.dilationPairMultidegree q).realification.Adapted
      (VectorPolynomial.map (F.ordinary.realifiedDilationPairEquiv q).symm.toLinearMap p) := by
  intro a
  rw [coefficients_map]
  exact (F.realifiedDilationPairEquiv_symm_mem_multidegree q _ _).mpr (hp a)

noncomputable def realifiedDilationPairOrbit (q : ℚ)
    (p : (F.realification.dilationPairMultidegree q).PolynomialOrbit) :
    (F.dilationPairMultidegree q).realification.PolynomialOrbit :=
  (F.dilationPairMultidegree q).realification.polynomialOrbitOfLog
    (VectorPolynomial.map (F.ordinary.realifiedDilationPairEquiv q).symm.toLinearMap
      (p.log (F.realification.dilationPairMultidegree q)))
    (F.realifiedDilationPairPolynomial_adapted q _ (p.adapted _))

theorem realifiedDilationPairOrbit_eval (q : ℚ)
    (p : (F.realification.dilationPairMultidegree q).PolynomialOrbit) (x : σ → ℤ) :
    F.ordinary.realifiedDilationPairEquiv q
      (((F.dilationPairMultidegree q).realification.polynomialOrbitEval x
        (F.realifiedDilationPairOrbit q p)).coord) =
      ((F.realification.dilationPairMultidegree q).polynomialOrbitEval x p).coord := by
  change F.ordinary.realifiedDilationPairEquiv q
    (eval (fun j => (x j : ℚ)) (VectorPolynomial.map
      (F.ordinary.realifiedDilationPairEquiv q).symm.toLinearMap
        (p.log (F.realification.dilationPairMultidegree q)))) = _
  rw [eval_map]
  exact (F.ordinary.realifiedDilationPairEquiv q).apply_symm_apply _

theorem realifiedDilationPairOrbit_zero (q : ℚ)
    (p : (F.realification.dilationPairMultidegree q).PolynomialOrbit)
    (hp : (F.realification.dilationPairMultidegree q).polynomialOrbitEval 0 p = 1) :
    (F.dilationPairMultidegree q).realification.polynomialOrbitEval 0
      (F.realifiedDilationPairOrbit q p) = 1 := by
  apply NilpotentLieBCHGroup.ext
  apply (F.ordinary.realifiedDilationPairEquiv q).injective
  rw [F.realifiedDilationPairOrbit_eval, hp]
  exact (map_zero _).symm

theorem exists_real_normalized_dilationPair_orbit (q : ℤ)
    (p : F.realification.PolynomialOrbit) (a b : F.realification.Group)
    (hp0 : F.realification.polynomialOrbitEval 0 p = a * b) :
    ∃ g : (F.dilationPairMultidegree (q : ℚ)).realification.PolynomialOrbit,
      (F.dilationPairMultidegree (q : ℚ)).realification.polynomialOrbitEval 0 g = 1 ∧
      ∀ x : σ → ℤ,
        let h := (F.dilationPairMultidegree (q : ℚ)).realification.polynomialOrbitEval x g
        F.ordinary.realDilationPairProjection (q : ℚ) 0 h =
          a⁻¹ * F.realification.polynomialOrbitEval (fun i => q * x i) p * b⁻¹ ∧
        F.ordinary.realDilationPairProjection (q : ℚ) 1 h =
          a⁻¹ * F.realification.polynomialOrbitEval x p * b⁻¹ := by
  obtain ⟨g, hg0, hg⟩ := F.realification.exists_normalized_dilationPair_orbit q p a b hp0
  refine ⟨F.realifiedDilationPairOrbit (q : ℚ) g,
    F.realifiedDilationPairOrbit_zero (q : ℚ) g hg0, ?_⟩
  intro x
  dsimp only
  have he (j : Fin 2) := F.ordinary.realDilationPairProjection_coord (q : ℚ) j
    ((F.dilationPairMultidegree (q : ℚ)).realification.polynomialOrbitEval x
      (F.realifiedDilationPairOrbit (q : ℚ) g))
  simp only [F.realifiedDilationPairOrbit_eval, hg x] at he
  exact ⟨NilpotentLieBCHGroup.ext (he 0), NilpotentLieBCHGroup.ext (he 1)⟩

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d r : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem exists_native_dilation_orbit (q : ℤ)
    (E : RationalFilteredNilmanifold (M.filtration.ordinary.dilationPairSubalgebra (q : ℚ)) s r)
    (hEF : E.filtration = M.filtration.ordinary.dilationPairFiltration (q : ℚ))
    (g : M.filtration.realification.PolynomialOrbit) (ε γ : D.RealGroup)
    (hγ : γ ∈ D.realLattice) (hfactor : M.filtration.realification.polynomialOrbitEval 0 g = ε * γ) :
    ∃ h : E.filtration.realification.PolynomialOrbit (fun _ : σ => 1),
      E.filtration.realification.polynomialOrbitEval _ 0 h = 1 ∧
      ∀ x : σ → ℤ,
        (QuotientGroup.mk (ε * M.filtration.ordinary.realDilationPairProjection (q : ℚ) 0
          (E.filtration.realification.polynomialOrbitEval _ x h)) : D.Space) =
            QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval (fun i => q * x i) g) ∧
        (QuotientGroup.mk (ε * M.filtration.ordinary.realDilationPairProjection (q : ℚ) 1
          (E.filtration.realification.polynomialOrbitEval _ x h)) : D.Space) =
            QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g) := by
  let F := M.filtration.ordinary.dilationPairFiltration (q : ℚ)
  obtain ⟨h, hh0, hh⟩ := M.filtration.exists_real_normalized_dilationPair_orbit q g ε γ hfactor
  have hF : F.realification = E.filtration.realification := by rw [hEF]
  let hE := F.realification.orbitEquivOfEq hF (fun _ : σ => 1)
    ((M.filtration.dilationPairMultidegree (q : ℚ)).realification.toOrdinaryOrbit h)
  have hhE (x : σ → ℤ) : E.filtration.realification.polynomialOrbitEval _ x hE =
      (M.filtration.dilationPairMultidegree (q : ℚ)).realification.polynomialOrbitEval x h :=
    F.realification.orbitEquivOfEq_eval hF _ _ x
  refine ⟨hE, (hhE 0).trans hh0, fun x => ?_⟩
  rw [hhE]
  constructor
  · rw [(hh x).1]
    simp only [← mul_assoc, mul_inv_cancel, one_mul]
    exact QuotientGroup.mk_mul_of_mem _ (D.realLattice.inv_mem hγ)
  · rw [(hh x).2]
    simp only [← mul_assoc, mul_inv_cancel, one_mul]
    exact QuotientGroup.mk_mul_of_mem _ (D.realLattice.inv_mem hγ)

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativeTripleProjections
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s d r : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem additiveTripleProjection_lattice (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (j : Fin 3) :
    M.additiveTripleLattice i hi c hc ≤ D.lattice.comap
      (mapOfSteps (M.filtration.additiveTripleProjection i hi c hc j)) := by
  intro x hx
  have h := (M.additiveTripleLattice_mem i hi c hc x).mp hx
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2

noncomputable def tripleSpaceProjection (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1)
    (E : RationalFilteredNilmanifold (M.filtration.additiveTripleSubalgebra i hi c hc) s r)
    (hE : E.lattice = M.additiveTripleLattice i hi c hc) (j : Fin 3) : E.Space → D.Space :=
  cosetMap E.realLattice D.realLattice (M.filtration.realAdditiveTripleProjection i hi c hc j)
    (realificationMap_subgroup (M.filtration.additiveTripleProjection i hi c hc j) _ _
      (by rw [hE]; exact M.additiveTripleProjection_lattice i hi c hc j))

theorem tripleSpaceProjection_mk (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1)
    (E : RationalFilteredNilmanifold (M.filtration.additiveTripleSubalgebra i hi c hc) s r)
    (hE : E.lattice = M.additiveTripleLattice i hi c hc) (j : Fin 3) (g : E.RealGroup) :
    M.tripleSpaceProjection i hi c hc E hE j (QuotientGroup.mk g) =
      QuotientGroup.mk (M.filtration.realAdditiveTripleProjection i hi c hc j g) := rfl

theorem tripleSpaceProjection_smul (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1)
    (E : RationalFilteredNilmanifold (M.filtration.additiveTripleSubalgebra i hi c hc) s r)
    (hE : E.lattice = M.additiveTripleLattice i hi c hc) (j : Fin 3)
    (g : E.RealGroup) (x : E.Space) :
    M.tripleSpaceProjection i hi c hc E hE j (g • x) =
      M.filtration.realAdditiveTripleProjection i hi c hc j g •
        M.tripleSpaceProjection i hi c hc E hE j x := cosetMap_smul _ _ _ _ _ _

theorem tripleSpaceProjection_lipschitz (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1)
    (E : RationalFilteredNilmanifold (M.filtration.additiveTripleSubalgebra i hi c hc) s r)
    (hEL : E.lattice = M.additiveTripleLattice i hi c hc) (j : Fin 3)
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.additiveTripleSubalgebra i hi c hc)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.additiveTripleSubalgebra i hi c hc)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.additiveTripleSubalgebra i hi c hc)]
    [T2Space (ℝ ⊗[ℚ] M.filtration.additiveTripleSubalgebra i hi c hc)]
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hheight : ∀ a k, rationalLogHeight
      (D.basis.repr (M.filtration.additiveTripleProjection i hi c hc j (E.basis a)) k) ≤ p) :
    letI := E.metricSpace
    letI := D.metricSpace
    LipschitzWith ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩
      (M.tripleSpaceProjection i hi c hc E hEL j) := by
  let := E.metricSpace
  let := D.metricSpace
  apply LipschitzWith.of_dist_le_mul
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      exact nativeMap_dist_le E D (M.filtration.additiveTripleProjection i hi c hc j)
        (by rw [hEL]; exact M.additiveTripleProjection_lattice i hi c hc j)
        hp hE hD (fun k a => hheight a k) x y

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.DilationFrequencyPhase
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem NilpotentLieFiltration.realDilationPair_frequency_phase
    {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (q : ℤ) (η : L →ₗ[ℚ] ℚ)
    (g : (F.dilationPairFiltration (q : ℚ)).realification.Group)
    (hg : g ∈ (F.dilationPairFiltration (q : ℚ)).realification.subgroup s) :
    (realifyFunctional η (F.realDilationPairProjection (q : ℚ) 0 g).coord : CircleFourier.Circle) =
      (q ^ s) • (realifyFunctional η
        (F.realDilationPairProjection (q : ℚ) 1 g).coord : CircleFourier.Circle) := by
  rw [F.realDilationPair_top_group_relation q g hg, NilpotentLieBCHGroup.coord_zpow,
    map_zsmul, AddCircle.coe_zsmul]

theorem MultidegreeLieFiltration.realDilationPair_frequency_phase
    {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)
    (q : ℤ) (η : L →ₗ[ℚ] ℚ)
    (g : (F.dilationPairMultidegree (q : ℚ)).realification.Group)
    (hg : g ∈ (F.dilationPairMultidegree (q : ℚ)).realification.subgroup bound) :
    (realifyFunctional η (F.ordinary.realDilationPairProjection (q : ℚ) 0 g).coord : CircleFourier.Circle) =
      (q ^ ∑ i, bound i) • (realifyFunctional η
        (F.ordinary.realDilationPairProjection (q : ℚ) 1 g).coord : CircleFourier.Circle) := by
  rw [F.realDilationPair_top_group_relation q g hg, NilpotentLieBCHGroup.coord_zpow,
    map_zsmul, AddCircle.coe_zsmul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FastKernelReabsorptionControl
noncomputable section
namespace OAI

section

namespace Erdos3

theorem norm_add_lift_coordinate_bound {E K V H : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup K] [Module ℝ K]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (N : E →ₗ[ℝ] V) (NK : K →ₗ[ℝ] H) (S : K →ₗ[ℝ] E)
    (small : E) (a : K) (M C A T : ℝ) (hC : 0 ≤ C) (hT : 0 < T)
    (hsmall : ‖N small‖ ≤ M / T) (ha : ‖NK a‖ ≤ A / T)
    (hS : ∀ x, ‖N (S x)‖ ≤ C * ‖NK x‖) :
    ‖N (small + S a)‖ ≤ (M + C * A) / T := by
  rw [map_add]
  calc
    _ ≤ ‖N small‖ + ‖N (S a)‖ := norm_add_le _ _
    _ ≤ M / T + C * (A / T) :=
      add_le_add hsmall ((hS a).trans (mul_le_mul_of_nonneg_left ha hC))
    _ = _ := by field_simp [hT.ne']

theorem rational_lift_reabsorption_grid {ι κ K : Type*} [Fintype κ]
    [AddCommGroup K] [Module ℝ K]
    (R : K →ₗ[ℝ] (ι → ℝ)) (v : κ → K) (c : κ → ℝ) (r : ι → ℝ) (l m n : ℕ)
    (hc : c ∈ realDenominatorGrid l) (hR : ∀ k, R (v k) ∈ realDenominatorGrid m)
    (hr : r ∈ realDenominatorGrid n) :
    r + R (∑ k, c k • v k) ∈ realDenominatorGrid (n * (m * l)) := by
  have hgrid := linear_lift_grid_of_coefficients R v c l m hc hR
  have h := realDenominatorGrid_sub_product n (m * l) r (-R (∑ k, c k • v k)) hr
    (realDenominatorGrid_neg (m * l) hgrid)
  simpa only [sub_neg_eq_add] using h

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {σ ι ν τ K L V H : Type*} [Fintype σ] [DecidableEq σ] [Fintype ν]
  [AddCommGroup K] [Module ℝ K] [LieRing L] [LieAlgebra ℚ L]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1))
  (U : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol (fun _ : σ => 1)))
  (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

local notation "𝓔" => F.RealFastCoefficientModule (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) U
local notation "𝓖" => F.realFastDiagonalSubgroup (fun _ : σ => 1) U
local notation "ρ" => F.realFastCoefficientAction (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) U
local notation "P" => F.realFastCoefficientHorizontal (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
  (F.reducedSquareFastRelativeSubmodule (fun _ => 1) U)
local notation "Y" => (fun (g : 𝓖) i => F.realFastCoefficientDirectionMap U (Subtype.val g) (Pi.single i 1))

include e ω hF

theorem realFast_kernel_reabsorption_controlled
    (a b c : 𝓖) (S R : K →ₗ[ℝ] 𝓔)
    (hSR : S = (ρ (a * b * c)).toLinearMap.comp R)
    (I : K →ₗ[ℝ] (ℝ ⊗[ℚ] (L ⧸ F.layer 2))) (hS : (P).comp S = I) (hR : (P).comp R = I)
    (small rational : σ → 𝓔) (k A B : σ → K)
    (hsystem : ∀ i, Y (a * b * c) i = small i + ρ (a * b * c) (rational i) + S (k i))
    (N : 𝓔 →ₗ[ℝ] V) (NK : K →ₗ[ℝ] H) (coord : 𝓔 →ₗ[ℝ] (τ → ℝ))
    (C M D J A₀ : ℝ) (hC : 0 ≤ C) (hJ : 0 ≤ J) (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (haction : ∀ x, ‖N ((ρ a).symm x)‖ ≤ C * ‖N x‖)
    (hsmall : ∀ i, ‖N (small i)‖ ≤ M / T i) (hYa : ∀ i, ‖N (Y a i)‖ ≤ D / T i)
    (hSbound : ∀ x, ‖N (S x)‖ ≤ J * ‖NK x‖) (hA : ∀ i, ‖NK (A i)‖ ≤ A₀ / T i)
    (v : ν → K) (l q rden : ℕ) (hRgrid : ∀ j, coord (R (v j)) ∈ realDenominatorGrid l)
    (hrational : ∀ i, coord (rational i) ∈ realDenominatorGrid l)
    (hc : ∀ x, coord x ∈ realDenominatorGrid l → coord (ρ c x) ∈ realDenominatorGrid q)
    (hYc : ∀ i, coord (Y c i) ∈ realDenominatorGrid q)
    (β : σ → ν → ℝ) (hB : ∀ i, B i = ∑ j, β i j • v j)
    (hβ : ∀ i, β i ∈ realDenominatorGrid rden) :
    let S' := (ρ a).symm.toLinearMap.comp S
    let R' := (ρ c).toLinearMap.comp R
    let small' := fun i => (ρ a).symm (small i - Y a i) + S' (A i)
    let rational' := fun i => ρ c (rational i) - Y c i + R' (B i)
    S' = (ρ b).toLinearMap.comp R' ∧ (P).comp S' = I ∧ (P).comp R' = I ∧
      (∀ x, ‖N (S' x)‖ ≤ (C * J) * ‖NK x‖) ∧
      (∀ j, coord (R' (v j)) ∈ realDenominatorGrid q) ∧
      ∀ i, Y b i = small' i + ρ b (rational' i) + S' (k i - A i - B i) ∧
        ‖N (small' i)‖ ≤ (C * (M + D) + (C * J) * A₀) / T i ∧
        coord (rational' i) ∈ realDenominatorGrid (q * (q * rden)) := by
  intro S' R' small' rational'
  have hdata := F.realFast_derivative_removal_controlled U e ω hF a b c S R hSR I hS hR
    small rational k hsystem N coord C M D hC T hT haction hsmall hYa
    (fun x => J * ‖NK x‖) hSbound v l q hRgrid hrational hc hYc
  obtain ⟨hfactor, hhorS, hhorR, hS', hR', hderiv⟩ := hdata
  have hSbound' (x : K) : ‖N (S' x)‖ ≤ (C * J) * ‖NK x‖ := by
    simpa only [mul_assoc] using hS' x
  refine ⟨hfactor, hhorS, hhorR, hSbound', hR', fun i => ?_⟩
  obtain ⟨hraw, hrawNorm, hrawGrid⟩ := hderiv i
  refine ⟨?_, ?_, ?_⟩
  · have h := linear_derivative_absorb (ρ b).toLinearMap S' R' hfactor (Y b i)
      ((ρ a).symm (small i - Y a i)) (ρ c (rational i) - Y c i) (k i) (-A i) (-B i) hraw
    simp only [map_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h
    exact h
  · exact norm_add_lift_coordinate_bound N NK S' _ (A i) (C * (M + D)) (C * J) A₀
      (T i) (mul_nonneg hC hJ) (hT i) hrawNorm (hA i) hSbound'
  · change coord (ρ c (rational i) - Y c i + R' (B i)) ∈ _
    rw [map_add, hB i]
    exact rational_lift_reabsorption_grid (coord.comp R') v (β i) _ rden q q (hβ i) hR' hrawGrid

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.DilationBudgets
noncomputable section
namespace OAI

section

namespace Erdos3.DilationBudget

open RationalFilteredNilmanifold
open scoped NNReal

noncomputable def height (q : ℤ) : ℕ := ⌈rationalLogHeight (q : ℚ)⌉₊

noncomputable def shift (q : ℤ) (p : ℝ) : ℝ := p + height q

noncomputable def ambient (t : ℕ) (q : ℤ) (p : ℝ) : ℝ :=
  shift q p + dilationPairGeometryBudget t (shift q p) + 2 * (shift q p + 1)

noncomputable def quotient (t : ℕ) (q : ℤ) (p : ℝ) : ℝ := (ambient t q p + 3) ^ 11

noncomputable def common (t : ℕ) (q : ℤ) (C : ℕ) (p : ℝ) : ℝ :=
  ambient t q p + quotient t q p + (p + C) ^ C + 4

noncomputable def reconstruction (t : ℕ) (q : ℤ) (p : ℝ) : ℝ :=
  3 * p + (p + 3) ^ 2 + (q ^ t).natAbs + 6

noncomputable def total (t : ℕ) (q : ℤ) (N : ℕ) (p : ℝ) : ℝ :=
  p + (reconstruction t q p + N) ^ N + 4

theorem shift_bounds (q : ℤ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ shift q p ∧ p ≤ shift q p ∧ rationalLogHeight (q : ℚ) ≤ shift q p := by
  have hh : rationalLogHeight (q : ℚ) ≤ (height q : ℝ) := Nat.le_ceil _
  exact ⟨add_nonneg hp (Nat.cast_nonneg _), le_add_of_nonneg_right (Nat.cast_nonneg _),
    hh.trans (le_add_of_nonneg_left hp)⟩

theorem ambient_bounds (t : ℕ) (q : ℤ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ ambient t q p ∧ shift q p ≤ ambient t q p ∧
      dilationPairGeometryBudget t (shift q p) ≤ ambient t q p ∧
      2 * (shift q p + 1) ≤ ambient t q p := by
  have hr := (shift_bounds q hp).1
  have hG : 0 ≤ dilationPairGeometryBudget t (shift q p) := by
    unfold dilationPairGeometryBudget
    positivity
  have hc : 0 ≤ 2 * (shift q p + 1) := by positivity
  unfold ambient
  exact ⟨by positivity, by linarith, by linarith, by linarith⟩

theorem quotient_bounds (t : ℕ) (q : ℤ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ quotient t q p ∧ ambient t q p ≤ quotient t q p ∧
      (ambient t q p + 3) ^ 5 ≤ quotient t q p := by
  have hA := (ambient_bounds t q hp).1
  have hb : 1 ≤ ambient t q p + 3 := by linarith
  have hpow : ambient t q p + 3 ≤ (ambient t q p + 3) ^ 11 := by
    simpa only [pow_one] using pow_le_pow_right₀ hb (by decide : 1 ≤ 11)
  exact ⟨by unfold quotient; positivity, (by linarith : ambient t q p ≤ ambient t q p + 3).trans hpow,
    pow_le_pow_right₀ hb (by decide : 5 ≤ 11)⟩

theorem common_bounds (t : ℕ) (q : ℤ) (C : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ common t q C p ∧ p ≤ common t q C p ∧
      ambient t q p ≤ common t q C p ∧ quotient t q p ≤ common t q C p ∧
      (p + C) ^ C ≤ common t q C p := by
  have hA := (ambient_bounds t q hp).1
  have hQ := (quotient_bounds t q hp).1
  have hN : 0 ≤ (p + C) ^ C := by positivity
  have hpA := (shift_bounds q hp).2.1.trans (ambient_bounds t q hp).2.1
  unfold common
  exact ⟨by positivity, by linarith, by linarith, by linarith, by linarith⟩

theorem reconstruction_bounds (t : ℕ) (q : ℤ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ reconstruction t q p ∧ p + 1 ≤ reconstruction t q p := by
  have hn : 0 ≤ ((q ^ t).natAbs : ℝ) := Nat.cast_nonneg _
  unfold reconstruction
  constructor <;> nlinarith only [hp, hn, sq_nonneg (p + 3)]

theorem observable_bound (t : ℕ) (q : ℤ) {p : ℝ} (hp : 0 ≤ p) (K A : ℝ≥0)
    (hK : (K : ℝ) ≤ Real.exp p) (hA : (A : ℝ) ≤ Real.exp p) :
    (((q ^ t).natAbs : ℝ) + 1) * (K * (A * Real.exp ((p + 3) ^ 2))) ≤
      Real.exp (reconstruction t q p) := by
  have hn : ((q ^ t).natAbs : ℝ) + 1 ≤ Real.exp ((q ^ t).natAbs : ℝ) := Real.add_one_le_exp _
  have hP : 0 ≤ Real.exp ((p + 3) ^ 2) := (Real.exp_pos _).le
  have h := mul_le_mul hn
    (mul_le_mul hK (mul_le_mul_of_nonneg_right hA hP)
      (mul_nonneg A.coe_nonneg hP) (Real.exp_pos p).le)
    (mul_nonneg K.coe_nonneg (mul_nonneg A.coe_nonneg hP)) (Real.exp_pos _).le
  have he : Real.exp ((q ^ t).natAbs : ℝ) *
      (Real.exp p * (Real.exp p * Real.exp ((p + 3) ^ 2))) =
      Real.exp (2 * p + (p + 3) ^ 2 + (q ^ t).natAbs) := by
    rw [show 2 * p = p + p by ring]
    simp only [Real.exp_add]
    ring
  rw [he] at h
  exact h.trans (Real.exp_le_exp.mpr (by unfold reconstruction; linarith))

theorem total_bounds (t : ℕ) (q : ℤ) (N : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p ≤ total t q N p ∧ (reconstruction t q p + N) ^ N + 4 ≤ total t q N p := by
  have hr := (reconstruction_bounds t q hp).1
  have hpow : 0 ≤ (reconstruction t q p + N) ^ N := by positivity
  unfold total
  exact ⟨by linarith, by linarith⟩

theorem exists_full_bound (t : ℕ) (q : ℤ) (C N : ℕ) :
    ∃ Z : ℕ, 2 ≤ Z ∧ ∀ p : ℝ, 0 ≤ p →
      total t q N (common t q C p) ≤ (p + Z) ^ Z ∧
        ((q ^ t).natAbs + 1 : ℝ) * p ≤ (p + Z) ^ Z := by
  let X : Polynomial ℕ := Polynomial.X
  let r := X + Polynomial.C (height q)
  let G := ((r + 4) ^ 2 + Polynomial.C (t + 2) * (r + 1) + 6) ^ 11
  let A := r + G + 2 * (r + 1)
  let B := A + (A + 3) ^ 11 + (X + Polynomial.C C) ^ C + 4
  let R := 3 * B + (B + 3) ^ 2 + Polynomial.C (q ^ t).natAbs + 6
  let P := B + (R + Polynomial.C N) ^ N + 4
  obtain ⟨Z, hZ, hz⟩ := exists_natPolynomial_eval_budget
    (P + Polynomial.C ((q ^ t).natAbs + 1) * X)
  refine ⟨Z, hZ, fun p hp => ?_⟩
  have h : total t q N (common t q C p) + ((q ^ t).natAbs + 1 : ℝ) * p ≤ (p + Z) ^ Z := by
    simpa [total, reconstruction, common, quotient, ambient, shift, dilationPairGeometryBudget,
      X, r, G, A, B, R, P, Polynomial.eval₂_pow, Nat.cast_add] using hz p hp
  have ht : 0 ≤ total t q N (common t q C p) :=
    (common_bounds t q C hp).1.trans (total_bounds t q N (common_bounds t q C hp).1).1
  have hn : 0 ≤ ((q ^ t).natAbs + 1 : ℝ) * p := by positivity
  exact ⟨by linarith, by linarith⟩

end Erdos3.DilationBudget

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.MultilinearityBudgets
noncomputable section
namespace OAI

section

namespace Erdos3.MultilinearityBudget

open RationalFilteredNilmanifold.MultidegreeStructure
open scoped NNReal

noncomputable def coordinates (p : ℝ) : ℝ := ((p + 4) ^ 2 + 2) ^ 63 + 3

noncomputable def ambient (p : ℝ) : ℝ := p + additiveTripleGeometryBudget p + coordinates p

noncomputable def quotient (p : ℝ) : ℝ := (ambient p + 3) ^ 11

noncomputable def observable (C : ℕ) (p : ℝ) : ℝ := p + (p + C) ^ C + (ambient p + 3) ^ 2 + 2

noncomputable def reconstruction (C : ℕ) (p : ℝ) : ℝ := ambient p + quotient p + observable C p + 1

noncomputable def total (C N : ℕ) (p : ℝ) : ℝ := quotient p + (reconstruction C p + N) ^ N + 4

theorem ambient_bounds {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ ambient p ∧ p ≤ ambient p ∧ additiveTripleGeometryBudget p ≤ ambient p ∧
      coordinates p ≤ ambient p := by
  have hG : 0 ≤ additiveTripleGeometryBudget p := by unfold additiveTripleGeometryBudget; positivity
  have hC : 0 ≤ coordinates p := by unfold coordinates; positivity
  refine ⟨add_nonneg (add_nonneg hp hG) hC, ?_, ?_, ?_⟩
  · exact (le_add_of_nonneg_right hG).trans (le_add_of_nonneg_right hC)
  · exact (le_add_of_nonneg_left hp).trans (le_add_of_nonneg_right hC)
  · exact le_add_of_nonneg_left (add_nonneg hp hG)

theorem quotient_bounds {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ quotient p ∧ ambient p ≤ quotient p ∧ (ambient p + 3) ^ 5 ≤ quotient p := by
  have hR := (ambient_bounds hp).1
  have hbase : 1 ≤ ambient p + 3 :=
    (by norm_num : (1 : ℝ) ≤ 3).trans (le_add_of_nonneg_left hR)
  have hpow : ambient p + 3 ≤ (ambient p + 3) ^ 11 := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase (by decide : 1 ≤ 11)
  exact ⟨pow_nonneg (add_nonneg hR (by norm_num)) _,
    (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3)).trans hpow,
    pow_le_pow_right₀ hbase (by decide : 5 ≤ 11)⟩

theorem observable_nonneg (C : ℕ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ observable C p := by
  unfold observable
  positivity

theorem reconstruction_bounds (C : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ reconstruction C p ∧ ambient p ≤ reconstruction C p ∧
      quotient p + 1 ≤ reconstruction C p ∧ observable C p ≤ reconstruction C p := by
  have hR := (ambient_bounds hp).1
  have hQ := (quotient_bounds hp).1
  have hO := observable_nonneg C hp
  refine ⟨add_nonneg (add_nonneg (add_nonneg hR hQ) hO) zero_le_one, ?_, ?_, ?_⟩
  · exact ((le_add_of_nonneg_right hQ).trans (le_add_of_nonneg_right hO)).trans
      (le_add_of_nonneg_right zero_le_one)
  · have h : quotient p ≤ ambient p + quotient p + observable C p :=
      (le_add_of_nonneg_left hR).trans (le_add_of_nonneg_right hO)
    exact add_le_add h (le_refl 1)
  · exact (le_add_of_nonneg_left (add_nonneg hR hQ)).trans (le_add_of_nonneg_right zero_le_one)

theorem total_bounds (C N : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    quotient p ≤ total C N p ∧ (reconstruction C p + N) ^ N + 4 ≤ total C N p := by
  have hQ := (quotient_bounds hp).1
  have hB := (reconstruction_bounds C hp).1
  have hN : 0 ≤ (reconstruction C p + N) ^ N := pow_nonneg (add_nonneg hB (Nat.cast_nonneg N)) _
  refine ⟨(le_add_of_nonneg_right hN).trans (le_add_of_nonneg_right (by norm_num)), ?_⟩
  exact add_le_add (show (reconstruction C p + N) ^ N ≤ quotient p + (reconstruction C p + N) ^ N
    from le_add_of_nonneg_left hQ) (le_refl 4)

theorem observable_bound (C : ℕ) (p : ℝ) (K A : ℝ≥0)
    (hK : (K : ℝ) ≤ Real.exp p) (hA : (A : ℝ) ≤ Real.exp ((p + C) ^ C)) :
    (3 : ℝ) * (K * (A * Real.exp ((ambient p + 3) ^ 2))) ≤ Real.exp (observable C p) := by
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hP : 0 ≤ Real.exp ((ambient p + 3) ^ 2) := (Real.exp_pos _).le
  have h := mul_le_mul h3
    (mul_le_mul hK (mul_le_mul_of_nonneg_right hA hP)
      (mul_nonneg A.coe_nonneg hP) (Real.exp_pos p).le)
    (mul_nonneg K.coe_nonneg (mul_nonneg A.coe_nonneg hP)) (Real.exp_pos 2).le
  simpa only [observable, Real.exp_add, mul_assoc, mul_comm, mul_left_comm] using h

theorem exists_total_bound (C N : ℕ) :
    ∃ Z : ℕ, 2 ≤ Z ∧ ∀ p : ℝ, 0 ≤ p → total C N p ≤ (p + Z) ^ Z := by
  let X : Polynomial ℕ := Polynomial.X
  let co : Polynomial ℕ := ((X + 4) ^ 2 + 2) ^ 63 + 3
  let geom : Polynomial ℕ := ((X + 6) ^ 2 + ((X + 4) ^ 2 + 2) ^ 63 + 6) ^ 11
  let R := X + geom + co
  let Q := (R + 3) ^ 11
  let O := X + (X + Polynomial.C C) ^ C + (R + 3) ^ 2 + 2
  let B := R + Q + O + 1
  obtain ⟨Z, hZ, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (B + Polynomial.C N) ^ N + 4)
  refine ⟨Z, hZ, fun p hp => ?_⟩
  simpa [total, reconstruction, observable, quotient, ambient, coordinates,
    additiveTripleGeometryBudget, X, co, geom, R, Q, O, B, Polynomial.eval₂_pow] using hbudget p hp

end Erdos3.MultilinearityBudget

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FormalLinearLiftReabsorption
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

namespace VectorPolynomial

variable {σ κ ι K L : Type*} [Fintype κ] [AddCommGroup K] [Module ℝ K]
  [LieRing L] [LieAlgebra ℚ L]

theorem basisPolynomialLift_bound_of_coordinate_bound (b : Basis κ ℝ K)
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (e : Basis ι ℝ (ℝ ⊗[ℚ] L))
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (M A τ : ℝ) (hM : 0 ≤ M)
    (hS : ∀ k, CoefficientBound e T M (S k)) (x : K)
    (hx : ‖b.equivFun x‖ ≤ A / τ) :
    CoefficientBound e T ((Fintype.card κ : ℝ) * M * A / τ)
      (basisPolynomialLift b S x) := by
  apply (basisPolynomialLift_coefficientBound b S e T M hS x).mono e T hT
  calc
    (Fintype.card κ : ℝ) * M * ‖b.equivFun x‖ ≤
        (Fintype.card κ : ℝ) * M * (A / τ) :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg (Nat.cast_nonneg _) hM)
    _ = _ := by ring

theorem basisPolynomialLift_reabsorption_bound (b : Basis κ ℝ K)
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (e : Basis ι ℝ (ℝ ⊗[ℚ] L))
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (M N A τ : ℝ) (hM : 0 ≤ M)
    (hS : ∀ k, CoefficientBound e T M (S k))
    (small : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hsmall : CoefficientBound e T (N / τ) small)
    (x : K) (hx : ‖b.equivFun x‖ ≤ A / τ) :
    CoefficientBound e T ((N + (Fintype.card κ : ℝ) * M * A) / τ)
      (small + basisPolynomialLift b S x) := by
  have h := basisPolynomialLift_bound_of_coordinate_bound b S e T hT M A τ hM hS x hx
  have hsum := hsmall.sub e T (h.neg e T)
  rw [sub_neg_eq_add] at hsum
  convert hsum using 1
  ring

theorem basisPolynomialLift_reabsorption_grid (b : Basis κ ℝ K)
    (R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (e : Basis ι ℝ (ℝ ⊗[ℚ] L))
    (l m n : ℕ) (hR : ∀ k, CoefficientGrid e m (R k))
    (rational : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hrational : CoefficientGrid e n rational)
    (x : K) (hx : b.equivFun x ∈ realDenominatorGrid l) :
    CoefficientGrid e (n * (m * l)) (rational + basisPolynomialLift b R x) := by
  have h := basisPolynomialLift_coefficientGrid b R e l m hR x hx
  intro α
  have hsum := realDenominatorGrid_sub_product n (m * l)
    (fun i => e.repr (coefficients rational α) i)
    (-(fun i => e.repr (coefficients (basisPolynomialLift b R x) α) i))
    (hrational α) (realDenominatorGrid_neg (m * l) (h α))
  simp only [sub_neg_eq_add] at hsum
  simp only [map_add, Finsupp.add_apply]
  exact hsum

end VectorPolynomial

namespace NilpotentLieBCHGroup

variable {σ κ ι K L : Type*} [Fintype κ] [AddCommGroup K] [Module ℝ K]
  [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) s = ⊥}

theorem formal_basis_lift_reabsorption_control (b : Basis κ ℝ K)
    (V : Submodule ℝ (ℝ ⊗[ℚ] L)) (P : PolynomialGroup σ hnil)
    (S R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (small rational : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (k a c : σ → K)
    (hSR : PolynomialLiftSystemMod (V.restrictScalars ℚ) P S R)
    (hsystem : PolynomialDerivativeSystemMod (V.restrictScalars ℚ) P small rational
      (fun i => basisPolynomialLift b S (k i)))
    (e : Basis ι ℝ (ℝ ⊗[ℚ] L)) (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (M N A : ℝ) (hM : 0 ≤ M)
    (hS : ∀ z, CoefficientBound e T M (S z))
    (hsmall : ∀ i, CoefficientBound e T (N / T i) (small i))
    (ha : ∀ i, ‖b.equivFun (a i)‖ ≤ A / T i)
    (l m n : ℕ) (hR : ∀ z, CoefficientGrid e m (R z))
    (hrational : ∀ i, CoefficientGrid e n (rational i))
    (hc : ∀ i, b.equivFun (c i) ∈ realDenominatorGrid l) :
    let S' := basisPolynomialLift b S
    let R' := basisPolynomialLift b R
    let small' := fun i => small i + S' (a i)
    let rational' := fun i => rational i + R' (c i)
    PolynomialLiftSystemMod (V.restrictScalars ℚ) P S' R' ∧
      PolynomialDerivativeSystemMod (V.restrictScalars ℚ) P small' rational'
        (fun i => S' (k i - a i - c i)) ∧
      (∀ i, CoefficientBound e T ((N + (Fintype.card κ : ℝ) * M * A) / T i) (small' i)) ∧
      ∀ i, CoefficientGrid e (n * (m * l)) (rational' i) := by
  intro S' R' small' rational'
  have hSR' := hSR.extend_basis b V P S R
  refine ⟨hSR', ?_, ?_, ?_⟩
  · exact PolynomialDerivativeSystemMod.absorb (V.restrictScalars ℚ) P
      S'.toAddMonoidHom R'.toAddMonoidHom small rational k a c hSR' hsystem
  · intro i
    exact basisPolynomialLift_reabsorption_bound b S e T hT M N A (T i) hM hS
      (small i) (hsmall i) (a i) (ha i)
  · intro i
    exact basisPolynomialLift_reabsorption_grid b R e l m n hR
      (rational i) (hrational i) (c i) (hc i)

end NilpotentLieBCHGroup

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NiltestOrbitOne
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def oneOnOrbit (T : D.Niltest w) : D.Niltest w where
  orbit := T.orbit
  observable := fun _ => 1
  normBound := 1
  lipBound := 0
  norm_le _ := by simp
  lipschitz := by
    let := D.metricSpace
    exact LipschitzWith.const 1

theorem oneOnOrbit_orbit (T : D.Niltest w) : T.oneOnOrbit.orbit = T.orbit := rfl

theorem oneOnOrbit_eval (T : D.Niltest w) (x : σ → ℤ) : T.oneOnOrbit.eval x = 1 := rfl

theorem oneOnOrbit_complexity (T : D.Niltest w) {p : ℝ} (hp : 2 ≤ p)
    (hD : D.GeometryComplexityLE p) : T.oneOnOrbit.ComplexityLE p := by
  refine ⟨hD, ?_⟩
  change Real.log (2 + 1 + 0) ≤ p
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  norm_num at h ⊢
  linarith

theorem oneOnOrbit_vertical (T : D.Niltest w) (z : D.RealGroup) (x : D.Space) :
    T.oneOnOrbit.observable (z • x) =
      CircleFourier.character ((realifyFunctional (0 : L →ₗ[ℚ] ℚ) z.coord : ℝ) : CircleFourier.Circle) *
        T.oneOnOrbit.observable x := by
  simp only [oneOnOrbit, realifyFunctional_zero, AddCircle.coe_zero,
    CircleFourier.character_zero, mul_one]

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialKernelDirectionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial
open scoped Matrix TensorProduct

variable {L μ κ σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype μ] [Fintype κ] {E : Submodule ℚ L}

noncomputable def polynomialKernelDirection (b : Basis μ ℚ L) (Q : Matrix κ μ ℚ)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (i : σ) : κ → ℝ :=
  realSubspaceCoordinateMap b Q (coefficients P (Finsupp.single i 1))

theorem polynomialKernelDirection_lift [DecidableEq κ] (b : Basis μ ℚ L) (e : Basis κ ℚ E)
    (Q : Matrix κ μ ℚ) (hQ : Q * bracketLiftMatrix b e = 1)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (hP : ∀ α, coefficients P α ∈ E.baseChange ℝ)
    (i : σ) :
    bracketSystemLift e (polynomialKernelDirection b Q P i) = coefficients P (Finsupp.single i 1) :=
  lift_realSubspaceCoordinateMap b e Q hQ _ (hP _)

theorem polynomialKernelDirection_norm (b : Basis μ ℚ L) (Q : Matrix κ μ ℚ)
    {H : ℕ} (hQ : ∀ i j, RationalHeightLE (Q i j) H)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (M : ℝ) (hM : 0 ≤ M) (hP : CoefficientBound (b.baseChange ℝ) T M P) (i : σ) :
    ‖polynomialKernelDirection b Q P i‖ ≤
      (((Fintype.card μ : ℝ) + 1) * (H + 1)) * M / T i := by
  have hp := (coefficientBound_iff_norm (b.baseChange ℝ) T hT hM P).mp hP (Finsupp.single i 1)
  have hs : monomialScale T (Finsupp.single i 1) = T i := by
    simp only [monomialScale, Finsupp.prod_single_index, pow_zero, pow_one]
  rw [hs] at hp
  apply (realSubspaceCoordinateMap_norm b Q hQ _).trans
  calc
    (((Fintype.card μ : ℝ) + 1) * (H + 1)) * ‖(b.baseChange ℝ).equivFun
        (coefficients P (Finsupp.single i 1))‖ ≤
        (((Fintype.card μ : ℝ) + 1) * (H + 1)) * (M / T i) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

theorem polynomialKernelDirection_grid (b : Basis μ ℚ L) (Q : Matrix κ μ ℚ)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (l : ℕ)
    (hP : CoefficientGrid (b.baseChange ℝ) l P) (i : σ) :
    polynomialKernelDirection b Q P i ∈ realDenominatorGrid (matrixDenominator Q * l) :=
  realSubspaceCoordinateMap_grid b Q l _ (hP _)

theorem polynomialKernelDirection_reconstruct [Fintype σ] [DecidableEq κ]
    (b : Basis μ ℚ L) (e : Basis κ ℚ E) (Q : Matrix κ μ ℚ)
    (hQ : Q * bracketLiftMatrix b e = 1)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hP : ∀ α, coefficients P α ∈ E.baseChange ℝ)
    (hhom : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ 1 → coefficients P α = 0) :
    P = linearPolynomial (fun i => bracketSystemLift e (polynomialKernelDirection b Q P i)) := by
  have heq : (fun i => bracketSystemLift e (polynomialKernelDirection b Q P i)) =
      fun i => coefficients P (Finsupp.single i 1) :=
    funext (polynomialKernelDirection_lift b e Q hQ P hP)
  rw [heq]
  exact homogeneous_one_eq_linearPolynomial P hhom

theorem exists_controlled_polynomial_kernel_directions
    (b : Basis μ ℚ L) (e : Basis κ ℚ E) {H l : ℕ}
    (hH : 1 ≤ H) (he : ∀ i j, RationalHeightLE (b.repr (e j : L) i) H)
    (hl : 0 < l) (A B : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hA : ∀ α, coefficients A α ∈ E.baseChange ℝ)
    (hB : ∀ α, coefficients B α ∈ E.baseChange ℝ)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (M : ℝ) (hM : 0 ≤ M)
    (hAbound : CoefficientBound (b.baseChange ℝ) T M A)
    (hBgrid : CoefficientGrid (b.baseChange ℝ) l B) :
    ∃ (a c : σ → κ → ℝ) (d : ℕ),
      0 < d ∧ d ≤ rationalSolveHeight (Fintype.card κ) H ^
        (Fintype.card κ * Fintype.card μ) * l ∧
      ∀ i,
        bracketSystemLift e (a i) = coefficients A (Finsupp.single i 1) ∧
        bracketSystemLift e (c i) = coefficients B (Finsupp.single i 1) ∧
        ‖a i‖ ≤ (((Fintype.card μ : ℝ) + 1) *
          ((rationalSolveHeight (Fintype.card κ) H : ℝ) + 1)) * M / T i ∧
        c i ∈ realDenominatorGrid d := by
  classical
  obtain ⟨Q, hQ, hQheight⟩ := exists_bracketLiftMatrix_leftInverse b e hH he
  refine ⟨polynomialKernelDirection b Q A, polynomialKernelDirection b Q B,
    matrixDenominator Q * l, Nat.mul_pos (matrixDenominator_pos Q) hl,
    Nat.mul_le_mul_right l (matrixDenominator_le Q hQheight), fun i => ?_⟩
  exact ⟨polynomialKernelDirection_lift b e Q hQ A hA i,
    polynomialKernelDirection_lift b e Q hQ B hB i,
    polynomialKernelDirection_norm b Q hQheight A T hT M hM hAbound i,
    polynomialKernelDirection_grid b Q B l hBgrid i⟩

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {L μ κ σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype μ] [Fintype κ] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
  {E : Submodule ℚ L}

include hF in
theorem exists_controlled_formal_degree_two_reabsorption (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ (ℝ ⊗[ℚ] L)) (V : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (hV : BasisGradedSubmodule (b.baseChange ℝ) w V)
    (e : Basis κ ℚ E)
    (hE : ∀ x ∈ E.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w 1 x = x)
    {H l m : ℕ} (hH : 1 ≤ H)
    (he : ∀ i z, RationalHeightLE (b.repr (e z : L) i) H) (hl : 0 < l)
    (P A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hAU : ∀ α, coefficients A.coord α ∈ U)
    (hAE : ∀ α, coefficients A.coord α ∈ E.baseChange ℝ)
    (hBE : ∀ α, coefficients B.coord α ∈ E.baseChange ℝ)
    (hAhom : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ 1 → coefficients A.coord α = 0)
    (hBhom : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ 1 → coefficients B.coord α = 0)
    (S R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (small rational : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (k : σ → κ → ℝ)
    (hSR : PolynomialLiftSystemMod (V.restrictScalars ℚ) P S R)
    (hsystem : PolynomialDerivativeSystemMod (V.restrictScalars ℚ) P small rational
      (fun i => basisPolynomialLift (Pi.basisFun ℝ κ) S (k i)))
    (hsmall : ∀ i α, coefficients (small i) α ∈ V ⊔ (F.realLayer 2).toSubmodule)
    (hrational : ∀ i α, coefficients (rational i) α ∈ V ⊔ (F.realLayer 2).toSubmodule)
    (hS : ∀ z α, coefficients (dualAdjoint A⁻¹ (S z) - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] (e z : L))) α ∈
      V ⊔ (F.realLayer 3).toSubmodule)
    (hR : ∀ z α, coefficients (dualAdjoint B (R z) - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] (e z : L))) α ∈
      V ⊔ (F.realLayer 3).toSubmodule)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (M N C : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hAbound : CoefficientBound (b.baseChange ℝ) T C A.coord)
    (hBgrid : CoefficientGrid (b.baseChange ℝ) l B.coord)
    (hSbound : ∀ z, CoefficientBound (b.baseChange ℝ) T M (dualAdjoint A⁻¹ (S z)))
    (hRgrid : ∀ z, CoefficientGrid (b.baseChange ℝ) m (dualAdjoint B (R z)))
    (hsmallBound : ∀ i, CoefficientBound (b.baseChange ℝ) T (N / T i)
      (dualAdjoint A⁻¹ (small i - formalLogDerivative i A)))
    (hrationalGrid : ∀ i, CoefficientGrid (b.baseChange ℝ) m
      (dualAdjoint B (rational i) - formalLogDerivative i B)) :
    let S₀ := basisPolynomialLift (Pi.basisFun ℝ κ) S
    let R₀ := basisPolynomialLift (Pi.basisFun ℝ κ) R
    let S' := (dualAdjointAddEquiv A⁻¹).toAddMonoidHom.comp S₀.toAddMonoidHom
    let R' := (dualAdjointAddEquiv B).toAddMonoidHom.comp R₀.toAddMonoidHom
    let Kbound := (((Fintype.card μ : ℝ) + 1) *
      ((rationalSolveHeight (Fintype.card κ) H : ℝ) + 1)) * C
    ∃ (a c : σ → κ → ℝ) (d : ℕ),
      0 < d ∧ d ≤ rationalSolveHeight (Fintype.card κ) H ^
        (Fintype.card κ * Fintype.card μ) * l ∧
      (∀ i, bracketSystemLift e (a i) = coefficients A.coord (Finsupp.single i 1) ∧
        bracketSystemLift e (c i) = coefficients B.coord (Finsupp.single i 1) ∧
        ‖a i‖ ≤ Kbound / T i ∧ c i ∈ realDenominatorGrid d) ∧
      let P' := A⁻¹ * P * B⁻¹
      let small' := fun i => dualAdjoint A⁻¹ (small i - formalLogDerivative i A) + S' (a i)
      let rational' := fun i => dualAdjoint B (rational i) - formalLogDerivative i B + R' (c i)
      let extra' := fun i => S' (k i - a i - c i)
      PolynomialLiftSystemMod (V.restrictScalars ℚ) P' S' R' ∧
        PolynomialDerivativeSystemMod (V.restrictScalars ℚ) P' small' rational' extra' ∧
        (∀ i α, coefficients (small' i) α ∈ V ⊔ (F.realLayer 2).toSubmodule ∧
          coefficients (rational' i) α ∈ V ⊔ (F.realLayer 2).toSubmodule) ∧
        (∀ i α, coefficients (extra' i - VectorPolynomial.map
          ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
          ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P'.coord)) α ∈
            V ⊔ (F.realLayer 3).toSubmodule) ∧
        (∀ i, CoefficientBound (b.baseChange ℝ) T
          ((N + (Fintype.card κ : ℝ) * M * Kbound) / T i) (small' i)) ∧
        ∀ i, CoefficientGrid (b.baseChange ℝ) (m * (m * d)) (rational' i) := by
  classical
  intro S₀ R₀ S' R' Kbound
  obtain ⟨a, c, d, hd, hdbound, hdirs⟩ := exists_controlled_polynomial_kernel_directions
    b e hH he hl A.coord B.coord hAE hBE T hT C hC hAbound hBgrid
  refine ⟨a, c, d, hd, hdbound, hdirs, ?_⟩
  intro P' small' rational' extra'
  let I := bracketSystemLift e
  have hI : ∀ x, basisGradeProjection (b.baseChange ℝ) w 1 (I x) = I x :=
    fun x => hE _ (bracketSystemLift_mem e x)
  have hSR₀ : PolynomialLiftSystemMod (V.restrictScalars ℚ) P S₀ R₀ :=
    hSR.extend_basis (Pi.basisFun ℝ κ) V P S R
  have hSall : ∀ x α, coefficients (dualAdjoint A⁻¹ (S₀ x) - monomial 0 (I x)) α ∈
      V ⊔ (F.realLayer 3).toSubmodule := by
    apply basisPolynomialLift_adjoint_residual (Pi.basisFun ℝ κ) A⁻¹ S I
      (V ⊔ (F.realLayer 3).toSubmodule)
    intro z α
    simpa only [I, Pi.basisFun_apply, bracketSystemLift_single] using hS z α
  have hRall : ∀ x α, coefficients (dualAdjoint B (R₀ x) - monomial 0 (I x)) α ∈
      V ⊔ (F.realLayer 3).toSubmodule := by
    apply basisPolynomialLift_adjoint_residual (Pi.basisFun ℝ κ) B R I
      (V ⊔ (F.realLayer 3).toSubmodule)
    intro z α
    simpa only [I, Pi.basisFun_apply, bracketSystemLift_single] using hR z α
  have hgeometry := F.formal_degree_two_reabsorption b w hF hs U V hUV hV
    I.toAddMonoidHom hI P A B hAU hAhom hBhom S₀.toAddMonoidHom R₀.toAddMonoidHom
    small rational k a c (fun i => (hdirs i).1) (fun i => (hdirs i).2.1)
    hSR₀ hsystem hsmall hrational hSall hRall
  refine ⟨hgeometry.1, hgeometry.2.1, hgeometry.2.2.1, hgeometry.2.2.2, ?_, ?_⟩
  · intro i
    have ha : ‖(Pi.basisFun ℝ κ).equivFun (a i)‖ ≤ Kbound / T i := by
      rw [Pi.basisFun_equivFun]
      exact (hdirs i).2.2.1
    have h := basisPolynomialLift_reabsorption_bound (Pi.basisFun ℝ κ)
      (fun z => dualAdjoint A⁻¹ (S z)) (b.baseChange ℝ) T hT M N Kbound (T i)
      hM hSbound _ (hsmallBound i) (a i) ha
    rw [basisPolynomialLift_adjoint (hnil := F.realification.lowerCentralSeries_eq_bot)
      (Pi.basisFun ℝ κ) A⁻¹ S] at h
    exact h
  · intro i
    have hc : (Pi.basisFun ℝ κ).equivFun (c i) ∈ realDenominatorGrid d := by
      rw [Pi.basisFun_equivFun]
      exact (hdirs i).2.2.2
    have h := basisPolynomialLift_reabsorption_grid (Pi.basisFun ℝ κ)
      (fun z => dualAdjoint B (R z)) (b.baseChange ℝ) d m m hRgrid
      _ (hrationalGrid i) (c i) hc
    rw [basisPolynomialLift_adjoint (hnil := F.realification.lowerCentralSeries_eq_bot)
      (Pi.basisFun ℝ κ) B R] at h
    exact h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

theorem polynomial_kernel_direction_budget (n k H l : ℕ) {p M : ℝ}
    (hp : 0 ≤ p) (hM : 0 ≤ M) (hH : 1 ≤ H)
    (hn : (n : ℝ) ≤ p) (hk : (k : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) (hMp : M ≤ Real.exp p) :
    ((n : ℝ) + 1) * ((rationalSolveHeight k H : ℝ) + 1) * M ≤ Real.exp ((p + 2) ^ 8) ∧
      ((rationalSolveHeight k H ^ (k * n) * l : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 9) := by
  let B := (p + 2) ^ 5
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := one_le_pow₀ (by linarith : (1 : ℝ) ≤ p + 2)
  have hpB : p ≤ B := le_power_budget hp (by decide : 1 ≤ 5)
  have hq : 0 ≤ p + B := add_nonneg hp hB
  have hheight : (rationalSolveHeight k H : ℝ) ≤ Real.exp (p + B) :=
    (rationalSolveHeight_le_budget k H hp hk hHp).trans
      (Real.exp_le_exp.mpr (by dsimp [B]; linarith))
  have hfactor := current_layer_coordinate_factor_bound hq n (rationalSolveHeight k H)
    (hn.trans (le_add_of_nonneg_right hB)) hheight
  have h8 : (8 : ℝ) ≤ (p + 2) ^ 3 := by
    calc
      (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (p + 2) ^ 3 :=
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ p + 2) 3
  have hlog : 2 * (p + B) + 1 + p ≤ (p + 2) ^ 8 := by
    calc
      _ ≤ 6 * B := by linarith
      _ ≤ (p + 2) ^ 3 * B := mul_le_mul_of_nonneg_right (by linarith) hB
      _ = _ := by dsimp [B]; ring
  constructor
  · calc
      _ ≤ Real.exp (2 * (p + B) + 1) * Real.exp p :=
        mul_le_mul hfactor hMp hM (Real.exp_nonneg _)
      _ = Real.exp (2 * (p + B) + 1 + p) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlog
  · have hHpow : (1 : ℕ) ≤ H ^ (n * k) := one_le_pow₀ hH
    have hnat := Nat.mul_le_mul_right (rationalSolveHeight k H ^ (k * n)) hHpow
    simp only [one_mul] at hnat
    have hK : ((rationalSolveHeight k H ^ (k * n) : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 8) :=
      (Nat.cast_le.mpr hnat).trans (rational_grid_height_le_exp n k H hp hn hk hHp)
    have hd := grid_allowance_mul_le_exp hp hl hK
    simpa only [Nat.mul_comm] using hd

theorem exists_uniform_polynomial_kernel_directions
    {L μ κ σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype μ] [Fintype κ]
    {E : Submodule ℚ L} (b : Basis μ ℚ L) (e : Basis κ ℚ E)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (he : ∀ i j, RationalHeightLE (b.repr (e j : L) i) H)
    {p M : ℝ} (hp : 0 ≤ p) (hM : 0 ≤ M)
    (hambient : (Fintype.card μ : ℝ) ≤ p) (hkernel : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) (hMp : M ≤ Real.exp p)
    (A B : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hA : ∀ α, coefficients A α ∈ E.baseChange ℝ)
    (hB : ∀ α, coefficients B α ∈ E.baseChange ℝ)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (hAbound : CoefficientBound (b.baseChange ℝ) T M A)
    (hBgrid : CoefficientGrid (b.baseChange ℝ) l B) :
    ∃ (a c : σ → κ → ℝ) (d : ℕ),
      0 < d ∧ (d : ℝ) ≤ Real.exp ((p + 2) ^ 9) ∧
      ∀ i,
        bracketSystemLift e (a i) = coefficients A (Finsupp.single i 1) ∧
        bracketSystemLift e (c i) = coefficients B (Finsupp.single i 1) ∧
        ‖a i‖ ≤ Real.exp ((p + 2) ^ 8) / T i ∧ c i ∈ realDenominatorGrid d := by
  obtain ⟨a, c, d, hd, hdbound, hdirs⟩ := exists_controlled_polynomial_kernel_directions
    b e hH he hl A B hA hB T hT M hM hAbound hBgrid
  have hbudget := polynomial_kernel_direction_budget (Fintype.card μ) (Fintype.card κ) H l
    hp hM hH hambient hkernel hHp hlp hMp
  refine ⟨a, c, d, hd, (Nat.cast_le.mpr hdbound).trans hbudget.2, fun i => ?_⟩
  exact ⟨(hdirs i).1, (hdirs i).2.1,
    (hdirs i).2.2.1.trans (div_le_div_of_nonneg_right hbudget.1 (hT i).le), (hdirs i).2.2.2⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeSampleModelFamily
noncomputable section
namespace OAI

section

open scoped TensorProduct BigOperators

namespace Erdos3.RationalFilteredNilmanifold

variable {ι σ : Type*} {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  {D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)} {w : σ → ℕ}

noncomputable def selectedOrbitFactors (base T : ∀ i, (D i).Niltest w)
    (active : Finset ι) (i : ι) : (D i).Niltest w := by
  classical
  exact if i ∈ active then T i else (base i).oneOnOrbit

noncomputable def selectedOrbitFrequencies (eta : ∀ i, L i →ₗ[ℚ] ℚ)
    (active : Finset ι) (i : ι) : L i →ₗ[ℚ] ℚ := by
  classical
  exact if i ∈ active then eta i else 0

theorem selectedOrbitFactors_orbit (base T : ∀ i, (D i).Niltest w) (active : Finset ι)
    (horbit : ∀ i ∈ active, (T i).orbit = (base i).orbit) (i : ι) :
    (selectedOrbitFactors base T active i).orbit = (base i).orbit := by
  classical
  by_cases hi : i ∈ active
  · simpa only [selectedOrbitFactors, hi, ite_true] using horbit i hi
  · simp only [selectedOrbitFactors, hi, ite_false, Niltest.oneOnOrbit_orbit]

theorem selectedOrbitFactors_eval [Fintype ι] (base T : ∀ i, (D i).Niltest w)
    (active : Finset ι) (x : σ → ℤ) :
    (∏ i, (selectedOrbitFactors base T active i).eval x) = ∏ i ∈ active, (T i).eval x := by
  classical
  have heval (i : ι) : (selectedOrbitFactors base T active i).eval x =
      if i ∈ active then (T i).eval x else 1 := by
    by_cases hi : i ∈ active <;>
      simp only [selectedOrbitFactors, hi, ite_true, ite_false, Niltest.oneOnOrbit_eval]
  simp only [heval, Finset.prod_ite_mem_eq]

theorem selectedOrbitFactors_normBound (base T : ∀ i, (D i).Niltest w) (active : Finset ι)
    (hcap : ∀ i ∈ active, (T i).normBound ≤ 1) (i : ι) :
    (selectedOrbitFactors base T active i).normBound ≤ 1 := by
  classical
  by_cases hi : i ∈ active
  · simpa only [selectedOrbitFactors, hi, ite_true] using hcap i hi
  · simp only [selectedOrbitFactors, hi, ite_false, Niltest.oneOnOrbit, le_refl]

theorem selectedOrbitFactors_complexity (base T : ∀ i, (D i).Niltest w)
    (active : Finset ι) {p : ℝ} (hp : 2 ≤ p) (hD : ∀ i, (D i).GeometryComplexityLE p)
    (hT : ∀ i ∈ active, (T i).ComplexityLE p) (i : ι) :
    (selectedOrbitFactors base T active i).ComplexityLE p := by
  classical
  by_cases hi : i ∈ active
  · simpa only [selectedOrbitFactors, hi, ite_true] using hT i hi
  · simpa only [selectedOrbitFactors, hi, ite_false] using
      (base i).oneOnOrbit_complexity hp (hD i)

omit [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)] in
theorem selectedOrbitFrequencies_logHeight (eta : ∀ i, L i →ₗ[ℚ] ℚ)
    (active : Finset ι) {p : ℝ} (hp : 0 ≤ p)
    (hheight : ∀ i ∈ active, ∀ k, rationalLogHeight (eta i ((D i).basis k)) ≤ p)
    (i : ι) (k : Fin (d i)) :
    rationalLogHeight (selectedOrbitFrequencies eta active i ((D i).basis k)) ≤ p := by
  classical
  by_cases hi : i ∈ active
  · simpa only [selectedOrbitFrequencies, hi, ite_true] using hheight i hi k
  · simpa [selectedOrbitFrequencies, hi, rationalLogHeight] using hp

theorem selectedOrbitFactors_vertical (base T : ∀ i, (D i).Niltest w)
    (eta : ∀ i, L i →ₗ[ℚ] ℚ) (active : Finset ι)
    (hvert : ∀ i ∈ active, ∀ z, z ∈ (D i).filtration.realification.subgroup s → ∀ x,
      (T i).observable (z • x) =
        CircleFourier.character ((realifyFunctional (eta i) z.coord : ℝ) : CircleFourier.Circle) *
          (T i).observable x)
    (i : ι) (z : (D i).RealGroup) (hz : z ∈ (D i).filtration.realification.subgroup s)
    (x : (D i).Space) :
    (selectedOrbitFactors base T active i).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (selectedOrbitFrequencies eta active i) z.coord : ℝ) : CircleFourier.Circle) *
          (selectedOrbitFactors base T active i).observable x := by
  classical
  by_cases hi : i ∈ active
  · simpa only [selectedOrbitFactors, selectedOrbitFrequencies, hi, ite_true] using hvert i hi z hz x
  · simpa only [selectedOrbitFactors, selectedOrbitFrequencies, hi, ite_false] using
      (base i).oneOnOrbit_vertical z x

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

structure NativeSampleModelFamily {ι σ X : Type*} (w : σ → ℕ) (degree : ℕ) (p : ℝ)
    (sample : X → σ → ℤ) (g : ι → X → ℂ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L degree dim
  test : ι → model.Niltest w
  norm : ∀ i, (test i).normBound ≤ 1
  complexity : ∀ i, (test i).ComplexityLE p
  eval : ∀ i x, g i x = (test i).eval (sample x)

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff
  NativeSampleModelFamily.lie NativeSampleModelFamily.algebra
  NativeSampleModelFamily.topology NativeSampleModelFamily.topologicalAdd
  NativeSampleModelFamily.continuousSMul NativeSampleModelFamily.hausdorff

namespace NativeSampleModelFamily

variable {ι σ X : Type*} {w : σ → ℕ} {degree : ℕ} {p : ℝ}
  {sample : X → σ → ℤ} {g : ι → X → ℂ}

def toSampleModel (V : NativeSampleModelFamily w degree p sample g) (i : ι) :
    NativeSampleModel w degree p sample (g i) where
  L := V.L
  dim := V.dim
  model := V.model
  test := V.test i
  norm := V.norm i
  complexity := V.complexity i
  eval := V.eval i

noncomputable def mono (V : NativeSampleModelFamily w degree p sample g)
    {q : ℝ} (hpq : p ≤ q) : NativeSampleModelFamily w degree q sample g :=
  { V with complexity := fun i => (V.complexity i).mono hpq }

noncomputable def ofModels {ι : Type} [Fintype ι] {g : ι → X → ℂ}
    (V : ∀ i, NativeSampleModel w degree p sample (g i))
    (hp : 2 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) :
    NativeSampleModelFamily w degree (productNiltestBudget p) sample g := by
  classical
  let D := fun i => (V i).model
  let base := fun i => (V i).test
  let : FiniteDimensional ℚ (∀ i, (V i).L) :=
    (RationalFilteredNilmanifold.productFinBasis D).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, (V i).L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, (V i).L)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ i, (V i).L)) :=
    realification_moduleTopology_t2 (RationalFilteredNilmanifold.productFinBasis D)
  let factors := fun j => RationalFilteredNilmanifold.selectedOrbitFactors base base {j}
  have hD : ∀ i, (D i).GeometryComplexityLE p := fun i => (V i).complexity.1
  have hcomp : ∀ j i, (factors j i).ComplexityLE p := fun j =>
    RationalFilteredNilmanifold.selectedOrbitFactors_complexity base base {j} hp hD
      (fun i _ => (V i).complexity)
  have hcap : ∀ j i, (factors j i).normBound ≤ 1 := fun j =>
    RationalFilteredNilmanifold.selectedOrbitFactors_normBound base base {j}
      (fun i _ => (V i).norm)
  have hp0 : 0 ≤ p := by linarith
  let tests := fun j => RationalFilteredNilmanifold.unitBoundedPiNiltest
    D (factors j) hp0 hι (hcomp j) (hcap j)
  refine {
    L := ∀ i, (V i).L
    dim := Fintype.card (Σ i, Fin (V i).dim)
    model := RationalFilteredNilmanifold.pi D
    test := tests
    norm := fun _ => le_rfl
    complexity := fun j => RationalFilteredNilmanifold.unitBoundedPiNiltest_complexity
      D (factors j) hp0 hι (hcomp j) (hcap j)
    eval := ?_ }
  intro j x
  change g j x = (RationalFilteredNilmanifold.unitBoundedPiNiltest
    D (factors j) hp0 hι (hcomp j) (hcap j)).eval (sample x)
  rw [RationalFilteredNilmanifold.unitBoundedPiNiltest_eval]
  change g j x = ∏ i, (RationalFilteredNilmanifold.selectedOrbitFactors base base {j} i).eval
    (sample x)
  rw [RationalFilteredNilmanifold.selectedOrbitFactors_eval]
  simpa only [Finset.prod_singleton] using (V j).eval x

end NativeSampleModelFamily

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.ControlledBracketToCurrentLayer
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {μ σ κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
  (hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))

theorem formal_invariant_correction_preserves_derivative_remainder
    (U : LieSubalgebra ℚ (ℝ ⊗[ℚ] L)) (V : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) (j : ℕ)
    (A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hAU : ∀ α, coefficients A.coord α ∈ U) (hBU : ∀ α, coefficients B.coord α ∈ U)
    (hAV : ∀ α, coefficients A.coord α ∈ V) (hBV : ∀ α, coefficients B.coord α ∈ V)
    (small rational : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hsmall : ∀ i α, coefficients (small i) α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hrational : ∀ i α, coefficients (rational i) α ∈ V ⊔ (F.realLayer j).toSubmodule) :
    ∀ i α, coefficients (dualAdjoint A⁻¹ (small i - formalLogDerivative i A)) α ∈
        V ⊔ (F.realLayer j).toSubmodule ∧
      coefficients (dualAdjoint B (rational i) - formalLogDerivative i B) α ∈
        V ⊔ (F.realLayer j).toSubmodule := by
  let W := V.restrictScalars ℚ ⊔ F.realification.layer j
  have hWiff (x : ℝ ⊗[ℚ] L) : x ∈ W ↔ x ∈ V ⊔ (F.realLayer j).toSubmodule := by
    change x ∈ V.restrictScalars ℚ ⊔ (F.realLayer j).toSubmodule.restrictScalars ℚ ↔ _
    rw [← Submodule.restrictScalars_sup]
    rfl
  intro i α
  have h := polynomial_derivative_removal_preserves_coefficients U W
    (F.realification.invariant_sup_layer U (V.restrictScalars ℚ) hUV j)
    i A B (small i) (rational i) hAU hBU
    (fun β => Submodule.mem_sup_left (hAV β)) (fun β => Submodule.mem_sup_left (hBV β))
    (fun β => (hWiff _).mpr (hsmall i β)) (fun β => (hWiff _).mpr (hrational i β))
  exact ⟨(hWiff _).mp (h.1 α), (hWiff _).mp (h.2 α)⟩

include hF in
theorem formal_invariant_bracket_derivative_step (hs : 2 ≤ s)
    (U : LieSubalgebra ℚ (ℝ ⊗[ℚ] L)) (V : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) (hV : BasisGradedSubmodule (b.baseChange ℝ) w V)
    {j : ℕ} (hj : 2 ≤ j)
    (P A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hAU : ∀ α, coefficients A.coord α ∈ U) (hBU : ∀ α, coefficients B.coord α ∈ U)
    (hAV : ∀ α, coefficients A.coord α ∈ V) (hBV : ∀ α, coefficients B.coord α ∈ V)
    (S : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (k : σ → κ) (I : κ → ℝ ⊗[ℚ] L)
    (hI : ∀ x, basisGradeProjection (b.baseChange ℝ) w 1 (I x) = I x)
    (small rational : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hsystem : PolynomialDerivativeSystemMod (V.restrictScalars ℚ) P small rational (fun i => S (k i)))
    (hsmall : ∀ i α, coefficients (small i) α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hrational : ∀ i α, coefficients (rational i) α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hS : ∀ x α, coefficients (dualAdjoint A⁻¹ (S x) - monomial 0 (I x)) α ∈
      V ⊔ (F.realLayer (j + 1)).toSubmodule) :
    let P' := A⁻¹ * P * B⁻¹
    let small' := fun i => dualAdjoint A⁻¹ (small i - formalLogDerivative i A)
    let rational' := fun i => dualAdjoint B (rational i) - formalLogDerivative i B
    let extra' := fun i => dualAdjoint A⁻¹ (S (k i))
    PolynomialDerivativeSystemMod (V.restrictScalars ℚ) P' small' rational' extra' ∧
      (∀ i α, coefficients (small' i) α ∈ V ⊔ (F.realLayer j).toSubmodule ∧
        coefficients (rational' i) α ∈ V ⊔ (F.realLayer j).toSubmodule) ∧
      ∀ i α, coefficients (extra' i - VectorPolynomial.map
        ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
        ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P'.coord)) α ∈
          V ⊔ (F.realLayer (j + 1)).toSubmodule := by
  intro P' small' rational' extra'
  have hnew := PolynomialDerivativeSystemMod.remove U (V.restrictScalars ℚ) hUV P A B hAU
    small rational (fun i => S (k i)) hsystem
  have hrem := F.formal_invariant_correction_preserves_derivative_remainder U V hUV j A B
    hAU hBU hAV hBV small rational hsmall hrational
  have hmono : V ⊔ (F.realLayer j).toSubmodule ≤ V ⊔ (F.realLayer 2).toSubmodule := by
    apply sup_le_sup_left _ V
    intro x hx
    exact F.realification.antitone hj hx
  refine ⟨hnew, hrem, ?_⟩
  apply F.formal_extra_horizontal_equation b w hF hs V hV j P' small' rational' extra'
    hnew (fun i α => hmono (hrem i α).1) (fun i α => hmono (hrem i α).2)
  intro i
  exact F.formal_lift_nonhorizontal_remainder b w hF V hV (by omega : 1 ≤ j)
    (extra' i) (I (k i)) (hI _) (hS _)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {μ σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
  (hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))

include hF in
theorem formal_bracket_correction_preserves_log_conditions
    (V K : Submodule ℝ (ℝ ⊗[ℚ] L)) {j : ℕ} (hj : 2 ≤ j)
    (P A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hA : ∀ α, basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients A.coord α) = coefficients A.coord α)
    (hB : ∀ α, basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients B.coord α) = coefficients B.coord α)
    (hAK : j = 2 → ∀ α, coefficients A.coord α ∈ K)
    (hBK : j = 2 → ∀ α, coefficients B.coord α ∈ K)
    (hAV : 2 < j → ∀ α, coefficients A.coord α ∈ V)
    (hBV : 2 < j → ∀ α, coefficients B.coord α ∈ V)
    (hK : ∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P.coord α) ∈ K)
    (hlower : ∀ α d, 2 ≤ d → d < j →
      basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α) ∈ V) :
    (∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients (A⁻¹ * P * B⁻¹).coord α) ∈ K) ∧
      ∀ α d, 2 ≤ d → d < j →
        basisGradeProjection (b.baseChange ℝ) w d (coefficients (A⁻¹ * P * B⁻¹).coord α) ∈ V := by
  let E := LinearMap.ker (basisGradeProjection (b.baseChange ℝ) w (j - 1) - LinearMap.id)
  have hE : ∀ x ∈ E, basisGradeProjection (b.baseChange ℝ) w (j - 1) x = x :=
    fun _ hx => sub_eq_zero.mp hx
  have hgrades := F.polynomial_bchRemove_grades b w hF E (j - 1) hE A.coord P.coord B.coord
    (fun α => sub_eq_zero.mpr (hA α)) (fun α => sub_eq_zero.mpr (hB α))
  have hcurrent (α : σ →₀ ℕ) :
      basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients (A⁻¹ * P * B⁻¹).coord α) =
        basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients P.coord α) -
          coefficients A.coord α - coefficients B.coord α := by
    have h := congrArg (fun Q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) => coefficients Q α) hgrades.1
    simp only [coefficients_map, map_sub, Finsupp.sub_apply, LinearMap.restrictScalars_apply] at h
    exact h
  have hbelow (d : ℕ) (hd : d < j - 1) (α : σ →₀ ℕ) :
      basisGradeProjection (b.baseChange ℝ) w d (coefficients (A⁻¹ * P * B⁻¹).coord α) =
        basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α) := by
    have h := congrArg (fun Q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) => coefficients Q α) (hgrades.2 d hd)
    simp only [coefficients_map, LinearMap.restrictScalars_apply] at h
    exact h
  constructor
  · intro α
    by_cases hj2 : j = 2
    · have h := hcurrent α
      rw [hj2] at h
      change basisGradeProjection (b.baseChange ℝ) w 1 (coefficients (A⁻¹ * P * B⁻¹).coord α) = _ at h
      rw [h]
      exact K.sub_mem (K.sub_mem (hK α) (hAK hj2 α)) (hBK hj2 α)
    · rw [hbelow 1 (by omega)]
      exact hK α
  · intro α d hd hdj
    rcases lt_or_eq_of_le (show d ≤ j - 1 by omega) with hlt | rfl
    · rw [hbelow d hlt]
      exact hlower α d hd hdj
    · rw [hcurrent]
      exact V.sub_mem (V.sub_mem (hlower α (j - 1) hd hdj) (hAV (by omega) α)) (hBV (by omega) α)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {μ σ K L : Type*} [AddCommGroup K] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
  (hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))

include hF in
theorem formal_bracket_to_current_layer (hs : 2 ≤ s)
    (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)) (V H : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) (hV : BasisGradedSubmodule (b.baseChange ℝ) w V)
    (I : K →+ ℝ ⊗[ℚ] L) (hI : ∀ x, basisGradeProjection (b.baseChange ℝ) w 1 (I x) = I x)
    {j : ℕ} (hj : 2 ≤ j)
    (P A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hPU : ∀ α, coefficients P.coord α ∈ U)
    (hAU : ∀ α, coefficients A.coord α ∈ U) (hBU : ∀ α, coefficients B.coord α ∈ U)
    (hA : ∀ α, basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients A.coord α) = coefficients A.coord α)
    (hB : ∀ α, basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients B.coord α) = coefficients B.coord α)
    (hAhom : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j - 1 → coefficients A.coord α = 0)
    (hBhom : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j - 1 → coefficients B.coord α = 0)
    (hAH : j = 2 → ∀ α, coefficients A.coord α ∈ H)
    (hBH : j = 2 → ∀ α, coefficients B.coord α ∈ H)
    (hAV : 2 < j → ∀ α, coefficients A.coord α ∈ V)
    (hBV : 2 < j → ∀ α, coefficients B.coord α ∈ V)
    (hH : ∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P.coord α) ∈ H)
    (hlower : ∀ α d, 2 ≤ d → d < j →
      basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α) ∈ V)
    (S R : K →+ VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (small rational : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (k a c : σ → K)
    (ha : j = 2 → ∀ i, I (a i) = coefficients A.coord (Finsupp.single i 1))
    (hc : j = 2 → ∀ i, I (c i) = coefficients B.coord (Finsupp.single i 1))
    (hSR : PolynomialLiftSystemMod (V.restrictScalars ℚ) P S R)
    (hsystem : PolynomialDerivativeSystemMod (V.restrictScalars ℚ) P small rational (fun i => S (k i)))
    (hsmall : ∀ i α, coefficients (small i) α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hrational : ∀ i α, coefficients (rational i) α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hS : ∀ x α, coefficients (dualAdjoint A⁻¹ (S x) - monomial 0 (I x)) α ∈
      V ⊔ (F.realLayer (j + 1)).toSubmodule)
    (hR : ∀ x α, coefficients (dualAdjoint B (R x) - monomial 0 (I x)) α ∈
      V ⊔ (F.realLayer (j + 1)).toSubmodule)
    (hbracket : ∀ α x, x ∈ H → ⁅coefficients (A⁻¹ * P * B⁻¹).coord α, x⁆ ∈
      V ⊔ (F.realLayer (j + 1)).toSubmodule) :
    let P' := A⁻¹ * P * B⁻¹
    let S' := (dualAdjointAddEquiv A⁻¹).toAddMonoidHom.comp S
    let R' := (dualAdjointAddEquiv B).toAddMonoidHom.comp R
    let small' := fun i => dualAdjoint A⁻¹ (small i - formalLogDerivative i A) + if j = 2 then S' (a i) else 0
    let rational' := fun i => dualAdjoint B (rational i) - formalLogDerivative i B + if j = 2 then R' (c i) else 0
    let k' := fun i => if j = 2 then k i - a i - c i else k i
    let extra' := fun i => S' (k' i)
    (∀ α, coefficients P'.coord α ∈ U) ∧
      (∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P'.coord α) ∈ H) ∧
      (∀ α d, 2 ≤ d → d < j → basisGradeProjection (b.baseChange ℝ) w d (coefficients P'.coord α) ∈ V) ∧
      PolynomialLiftSystemMod (V.restrictScalars ℚ) P' S' R' ∧
      PolynomialDerivativeSystemMod (V.restrictScalars ℚ) P' small' rational' extra' ∧
      (∀ i α, coefficients (small' i) α ∈ V ⊔ (F.realLayer j).toSubmodule ∧
        coefficients (rational' i) α ∈ V ⊔ (F.realLayer j).toSubmodule) ∧
      (∀ i α, coefficients (extra' i - VectorPolynomial.map
        ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
        ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P'.coord)) α ∈
          V ⊔ (F.realLayer (j + 1)).toSubmodule) ∧
      ∀ i α, coefficients
        ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L)
          (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) P'.coord) -
          VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (small' i) -
          VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (rational' i)) α ∈ V := by
  intro P' S' R' small' rational' k' extra'
  let Uq : LieSubalgebra ℚ (ℝ ⊗[ℚ] L) :=
    { U.toSubmodule.restrictScalars ℚ with lie_mem' := fun hx hy => U.lie_mem hx hy }
  have hnewU : ∀ α, coefficients P'.coord α ∈ U :=
    bchRemove_coefficients_mem Uq s A.coord P.coord B.coord hAU hPU hBU
  have hlogs := F.formal_bracket_correction_preserves_log_conditions b w hF V H hj P A B
    hA hB hAH hBH hAV hBV hH hlower
  have hlifts : PolynomialLiftSystemMod (V.restrictScalars ℚ) P' S' R' :=
    PolynomialLiftSystemMod.remove Uq (V.restrictScalars ℚ) hUV P A B hAU S R hSR
  have hderivatives :
      PolynomialDerivativeSystemMod (V.restrictScalars ℚ) P' small' rational' extra' ∧
      (∀ i α, coefficients (small' i) α ∈ V ⊔ (F.realLayer j).toSubmodule ∧
        coefficients (rational' i) α ∈ V ⊔ (F.realLayer j).toSubmodule) ∧
      ∀ i α, coefficients (extra' i - VectorPolynomial.map
        ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
        ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P'.coord)) α ∈
          V ⊔ (F.realLayer (j + 1)).toSubmodule := by
    by_cases hj2 : j = 2
    · subst j
      have h := F.formal_degree_two_reabsorption b w hF hs Uq V hUV hV I hI P A B hAU
        hAhom hBhom S R small rational k a c (ha rfl) (hc rfl) hSR hsystem hsmall hrational hS hR
      simp only [P', S', R', small', rational', k', extra', ite_true]
      exact h.2
    · have h := F.formal_invariant_bracket_derivative_step b w hF hs Uq V hUV hV hj P A B
        hAU hBU (hAV (by omega)) (hBV (by omega)) S k I hI small rational hsystem hsmall hrational hS
      simp only [P', S', small', rational', k', extra', ite_eq_right hj2, add_zero]
      exact h
  refine ⟨hnewU, hlogs.1, hlogs.2, hlifts, hderivatives.1, hderivatives.2.1, hderivatives.2.2, ?_⟩
  exact F.formal_current_layer_derivative_equation_mod b w hF hs U V H hUV hV hj P'
    hnewU hlogs.1 hlogs.2 hbracket small' rational' extra'
    (fun i α => (hderivatives.2.1 i α).2) hderivatives.2.2 hderivatives.1

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

def bracketTransitionBudget (p : ℝ) : ℝ :=
  4 * p + (p + 2) ^ 8 + (p + 2) ^ 9 + 1

theorem bracket_transition_budget_bounds {p : ℝ} (hp : 0 ≤ p)
    (k m d : ℕ) (hk : (k : ℝ) ≤ p) (hm : (m : ℝ) ≤ Real.exp p)
    (hd : (d : ℝ) ≤ Real.exp ((p + 2) ^ 9)) :
    Real.exp p ≤ Real.exp (bracketTransitionBudget p) ∧
      Real.exp p + (k : ℝ) * Real.exp p * Real.exp ((p + 2) ^ 8) ≤
        Real.exp (bracketTransitionBudget p) ∧
      ((m * (m * d) : ℕ) : ℝ) ≤ Real.exp (bracketTransitionBudget p) := by
  have h8 : 0 ≤ (p + 2) ^ 8 := by positivity
  have h9 : 0 ≤ (p + 2) ^ 9 := by positivity
  have hpE : p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have hterm : (k : ℝ) * Real.exp p * Real.exp ((p + 2) ^ 8) ≤
      Real.exp (2 * p + (p + 2) ^ 8) := by
    calc
      _ ≤ Real.exp p * Real.exp p * Real.exp ((p + 2) ^ 8) := by
        gcongr
        exact hk.trans hpE
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  refine ⟨Real.exp_le_exp.mpr (by unfold bracketTransitionBudget; linarith), ?_, ?_⟩
  · calc
      _ ≤ Real.exp (2 * p + (p + 2) ^ 8) + Real.exp (2 * p + (p + 2) ^ 8) :=
        add_le_add (Real.exp_le_exp.mpr (by linarith)) hterm
      _ = Real.exp (2 * p + (p + 2) ^ 8) * 2 := by ring
      _ ≤ Real.exp (2 * p + (p + 2) ^ 8) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
      _ = Real.exp (2 * p + (p + 2) ^ 8 + 1) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by unfold bracketTransitionBudget; linarith)
  · calc
      _ = (m : ℝ) * ((m : ℝ) * (d : ℝ)) := by simp only [Nat.cast_mul]
      _ ≤ Real.exp p * (Real.exp p * Real.exp ((p + 2) ^ 9)) :=
        mul_le_mul hm (mul_le_mul hm hd (Nat.cast_nonneg _) (Real.exp_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.exp_nonneg _)
      _ = Real.exp (2 * p + (p + 2) ^ 9) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by unfold bracketTransitionBudget; linarith)

theorem exists_bracket_transition_uniform_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → bracketTransitionBudget p ≤ (p + C) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget
    (4 * Polynomial.X + (Polynomial.X + 2) ^ 8 + (Polynomial.X + 2) ^ 9 + 1)
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [bracketTransitionBudget, Polynomial.eval₂_pow] using hbound p hp

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {L μ κ σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype μ] [Fintype κ] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis μ ℚ L) (w : μ → ℕ)
  (hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ w i}))
  {K : Submodule ℚ L}

include hF in
theorem exists_controlled_bracket_to_current_layer (hs : 2 ≤ s)
    (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L)) (V : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V) (hV : BasisGradedSubmodule (b.baseChange ℝ) w V)
    (e : Basis κ ℚ K)
    (hK : ∀ x ∈ K.baseChange ℝ, basisGradeProjection (b.baseChange ℝ) w 1 x = x)
    {j H m : ℕ} (hj : 2 ≤ j) (hH : 1 ≤ H) (hm : 0 < m)
    (he : ∀ i z, RationalHeightLE (b.repr (e z : L) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hambient : (Fintype.card μ : ℝ) ≤ p)
    (hkernel : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hmp : (m : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (P A B : PolynomialGroup σ F.realification.lowerCentralSeries_eq_bot)
    (hPU : ∀ α, coefficients P.coord α ∈ U)
    (hAU : ∀ α, coefficients A.coord α ∈ U) (hBU : ∀ α, coefficients B.coord α ∈ U)
    (hA : ∀ α, basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients A.coord α) = coefficients A.coord α)
    (hB : ∀ α, basisGradeProjection (b.baseChange ℝ) w (j - 1) (coefficients B.coord α) = coefficients B.coord α)
    (hAhom : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j - 1 → coefficients A.coord α = 0)
    (hBhom : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ j - 1 → coefficients B.coord α = 0)
    (hAK : j = 2 → ∀ α, coefficients A.coord α ∈ K.baseChange ℝ)
    (hBK : j = 2 → ∀ α, coefficients B.coord α ∈ K.baseChange ℝ)
    (hAV : 2 < j → ∀ α, coefficients A.coord α ∈ V)
    (hBV : 2 < j → ∀ α, coefficients B.coord α ∈ V)
    (hPK : ∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P.coord α) ∈ K.baseChange ℝ)
    (hlower : ∀ α d, 2 ≤ d → d < j → basisGradeProjection (b.baseChange ℝ) w d (coefficients P.coord α) ∈ V)
    (S R : κ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (small rational : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (k : σ → κ → ℝ)
    (hSR : PolynomialLiftSystemMod (V.restrictScalars ℚ) P S R)
    (hsystem : PolynomialDerivativeSystemMod (V.restrictScalars ℚ) P small rational
      (fun i => basisPolynomialLift (Pi.basisFun ℝ κ) S (k i)))
    (hsmall : ∀ i α, coefficients (small i) α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hrational : ∀ i α, coefficients (rational i) α ∈ V ⊔ (F.realLayer j).toSubmodule)
    (hS : ∀ z α, coefficients (dualAdjoint A⁻¹ (S z) - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] (e z : L))) α ∈
      V ⊔ (F.realLayer (j + 1)).toSubmodule)
    (hR : ∀ z α, coefficients (dualAdjoint B (R z) - monomial 0 ((1 : ℝ) ⊗ₜ[ℚ] (e z : L))) α ∈
      V ⊔ (F.realLayer (j + 1)).toSubmodule)
    (hbracket : ∀ z α, ⁅coefficients (A⁻¹ * P * B⁻¹).coord α, (1 : ℝ) ⊗ₜ[ℚ] (e z : L)⁆ ∈
      V ⊔ (F.realLayer (j + 1)).toSubmodule)
    (hAbound : CoefficientBound (b.baseChange ℝ) T (Real.exp p) A.coord)
    (hBgrid : CoefficientGrid (b.baseChange ℝ) m B.coord)
    (hSbound : ∀ z, CoefficientBound (b.baseChange ℝ) T (Real.exp p) (dualAdjoint A⁻¹ (S z)))
    (hRgrid : ∀ z, CoefficientGrid (b.baseChange ℝ) m (dualAdjoint B (R z)))
    (hsmallBound : ∀ i, CoefficientBound (b.baseChange ℝ) T (Real.exp p / T i)
      (dualAdjoint A⁻¹ (small i - formalLogDerivative i A)))
    (hrationalGrid : ∀ i, CoefficientGrid (b.baseChange ℝ) m
      (dualAdjoint B (rational i) - formalLogDerivative i B))
    (hSshift : ∀ z, dualAdjoint A⁻¹ (S z) ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (hRshift : ∀ z, dualAdjoint B (R z) ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (hsmallShift : ∀ i, dualAdjoint A⁻¹ (small i - formalLogDerivative i A) ∈
      shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1)
    (hrationalShift : ∀ i, dualAdjoint B (rational i) - formalLogDerivative i B ∈
      shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1) :
    let S₀ := basisPolynomialLift (Pi.basisFun ℝ κ) S
    let R₀ := basisPolynomialLift (Pi.basisFun ℝ κ) R
    let S' := (dualAdjointAddEquiv A⁻¹).toAddMonoidHom.comp S₀.toAddMonoidHom
    let R' := (dualAdjointAddEquiv B).toAddMonoidHom.comp R₀.toAddMonoidHom
    ∃ (a c : σ → κ → ℝ) (n : ℕ),
      0 < n ∧ (n : ℝ) ≤ Real.exp (bracketTransitionBudget p) ∧
      let P' := A⁻¹ * P * B⁻¹
      let small' := fun i => dualAdjoint A⁻¹ (small i - formalLogDerivative i A) + if j = 2 then S' (a i) else 0
      let rational' := fun i => dualAdjoint B (rational i) - formalLogDerivative i B + if j = 2 then R' (c i) else 0
      let k' := fun i => if j = 2 then k i - a i - c i else k i
      let extra' := fun i => S' (k' i)
      (∀ α, coefficients P'.coord α ∈ U) ∧
        (∀ α, basisGradeProjection (b.baseChange ℝ) w 1 (coefficients P'.coord α) ∈ K.baseChange ℝ) ∧
        (∀ α d, 2 ≤ d → d < j → basisGradeProjection (b.baseChange ℝ) w d (coefficients P'.coord α) ∈ V) ∧
        PolynomialLiftSystemMod (V.restrictScalars ℚ) P' S' R' ∧
        PolynomialDerivativeSystemMod (V.restrictScalars ℚ) P' small' rational' extra' ∧
        (∀ i α, coefficients (small' i) α ∈ V ⊔ (F.realLayer j).toSubmodule ∧
          coefficients (rational' i) α ∈ V ⊔ (F.realLayer j).toSubmodule) ∧
        (∀ i α, coefficients (extra' i - VectorPolynomial.map
          ((basisGradeProjection (b.baseChange ℝ) w 1).restrictScalars ℚ)
          ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P'.coord)) α ∈
            V ⊔ (F.realLayer (j + 1)).toSubmodule) ∧
        (∀ i α, coefficients
          ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L)
            (VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) P'.coord) -
            VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (small' i) -
            VectorPolynomial.map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (rational' i)) α ∈ V) ∧
        (∀ α x, x ∈ K.baseChange ℝ → ⁅coefficients P'.coord α, x⁆ ∈
          V ⊔ (F.realLayer (j + 1)).toSubmodule) ∧
        (∀ i, CoefficientBound (b.baseChange ℝ) T (Real.exp (bracketTransitionBudget p) / T i) (small' i) ∧
          CoefficientGrid (b.baseChange ℝ) n (rational' i) ∧
          small' i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1 ∧
          rational' i ∈ shiftedGradedPolynomialSubmodule (b.baseChange ℝ) w (fun _ : σ => 1) 1) ∧
        ∀ z, CoefficientBound (b.baseChange ℝ) T (Real.exp (bracketTransitionBudget p)) (dualAdjoint A⁻¹ (S z)) ∧
          CoefficientGrid (b.baseChange ℝ) n (dualAdjoint B (R z)) := by
  classical
  intro S₀ R₀ S' R'
  let I := bracketSystemLift e
  have hchoice : ∃ (a c : σ → κ → ℝ) (d : ℕ), 0 < d ∧
      (d : ℝ) ≤ Real.exp ((p + 2) ^ 9) ∧
      (j = 2 → ∀ i, I (a i) = coefficients A.coord (Finsupp.single i 1) ∧
        I (c i) = coefficients B.coord (Finsupp.single i 1)) ∧
      ∀ i, ‖a i‖ ≤ Real.exp ((p + 2) ^ 8) / T i ∧ c i ∈ realDenominatorGrid d := by
    by_cases hj2 : j = 2
    · obtain ⟨a, c, d, hd, hdp, hdirs⟩ := exists_uniform_polynomial_kernel_directions b e hH hm he hp
        (Real.exp_nonneg p) hambient hkernel hHp hmp le_rfl A.coord B.coord (hAK hj2) (hBK hj2)
        T hT hAbound hBgrid
      exact ⟨a, c, d, hd, hdp, fun _ i => ⟨(hdirs i).1, (hdirs i).2.1⟩,
        fun i => ⟨(hdirs i).2.2.1, (hdirs i).2.2.2⟩⟩
    · refine ⟨0, 0, 1, by decide, ?_, fun h => (hj2 h).elim, fun i => ?_⟩
      · simpa only [Nat.cast_one] using Real.one_le_exp (by positivity : 0 ≤ (p + 2) ^ 9)
      · constructor
        · simp only [Pi.zero_apply, norm_zero]
          exact div_nonneg (Real.exp_nonneg _) (hT i).le
        · exact ⟨0, by ext z; simp⟩
  obtain ⟨a, c, d, hd, hdp, hdirs, hcoordinates⟩ := hchoice
  let n := m * (m * d)
  have hn : 0 < n := Nat.mul_pos hm (Nat.mul_pos hm hd)
  have hmdiv : m ∣ n := dvd_mul_right m (m * d)
  obtain ⟨hbase, habsorb, hnbound⟩ := bracket_transition_budget_bounds hp (Fintype.card κ) m d hkernel hmp hdp
  refine ⟨a, c, n, hn, hnbound, ?_⟩
  intro P' small' rational' k' extra'
  have hI : ∀ x, basisGradeProjection (b.baseChange ℝ) w 1 (I x) = I x :=
    fun x => hK _ (bracketSystemLift_mem e x)
  have hSR₀ : PolynomialLiftSystemMod (V.restrictScalars ℚ) P S₀ R₀ :=
    hSR.extend_basis (Pi.basisFun ℝ κ) V P S R
  have hSall : ∀ x α, coefficients (dualAdjoint A⁻¹ (S₀ x) - monomial 0 (I x)) α ∈
      V ⊔ (F.realLayer (j + 1)).toSubmodule := by
    apply basisPolynomialLift_adjoint_residual (Pi.basisFun ℝ κ) A⁻¹ S I
      (V ⊔ (F.realLayer (j + 1)).toSubmodule)
    intro z α
    simpa only [I, Pi.basisFun_apply, bracketSystemLift_single] using hS z α
  have hRall : ∀ x α, coefficients (dualAdjoint B (R₀ x) - monomial 0 (I x)) α ∈
      V ⊔ (F.realLayer (j + 1)).toSubmodule := by
    apply basisPolynomialLift_adjoint_residual (Pi.basisFun ℝ κ) B R I
      (V ⊔ (F.realLayer (j + 1)).toSubmodule)
    intro z α
    simpa only [I, Pi.basisFun_apply, bracketSystemLift_single] using hR z α
  have hbracketall : ∀ α x, x ∈ K.baseChange ℝ → ⁅coefficients P'.coord α, x⁆ ∈
      V ⊔ (F.realLayer (j + 1)).toSubmodule := by
    intro α x hx
    obtain ⟨v, rfl⟩ := exists_subspace_basis_coordinates e x hx
    apply real_bracket_mem_of_basis (Pi.basisFun ℝ κ) I
      (V ⊔ (F.realLayer (j + 1)).toSubmodule) (coefficients P'.coord α) _ v
    intro z
    simpa only [I, Pi.basisFun_apply, bracketSystemLift_single] using hbracket z α
  have hgeometry := F.formal_bracket_to_current_layer b w hF hs U V (K.baseChange ℝ) hUV hV
    I.toAddMonoidHom hI hj P A B hPU hAU hBU hA hB hAhom hBhom hAK hBK hAV hBV hPK hlower
    S₀.toAddMonoidHom R₀.toAddMonoidHom small rational k a c
    (fun h i => (hdirs h i).1) (fun h i => (hdirs h i).2)
    hSR₀ hsystem hsmall hrational hSall hRall hbracketall
  refine ⟨hgeometry.1, hgeometry.2.1, hgeometry.2.2.1, hgeometry.2.2.2.1,
    hgeometry.2.2.2.2.1, hgeometry.2.2.2.2.2.1, hgeometry.2.2.2.2.2.2.1,
    hgeometry.2.2.2.2.2.2.2, hbracketall, ?_, ?_⟩
  · intro i
    by_cases hj2 : j = 2
    · have ha : ‖(Pi.basisFun ℝ κ).equivFun (a i)‖ ≤ Real.exp ((p + 2) ^ 8) / T i := by
        rw [Pi.basisFun_equivFun]
        exact (hcoordinates i).1
      have hc : (Pi.basisFun ℝ κ).equivFun (c i) ∈ realDenominatorGrid d := by
        rw [Pi.basisFun_equivFun]
        exact (hcoordinates i).2
      have hbound := basisPolynomialLift_reabsorption_bound (Pi.basisFun ℝ κ)
        (fun z => dualAdjoint A⁻¹ (S z)) (b.baseChange ℝ) T hT (Real.exp p) (Real.exp p)
        (Real.exp ((p + 2) ^ 8)) (T i) (Real.exp_nonneg p) hSbound _ (hsmallBound i) (a i) ha
      have hgrid := basisPolynomialLift_reabsorption_grid (Pi.basisFun ℝ κ)
        (fun z => dualAdjoint B (R z)) (b.baseChange ℝ) d m m hRgrid _ (hrationalGrid i) (c i) hc
      have hSsh := basisPolynomialLift_shiftedGraded (Pi.basisFun ℝ κ)
        (fun z => dualAdjoint A⁻¹ (S z)) (b.baseChange ℝ) w (fun _ : σ => 1) 1 hSshift (a i)
      have hRsh := basisPolynomialLift_shiftedGraded (Pi.basisFun ℝ κ)
        (fun z => dualAdjoint B (R z)) (b.baseChange ℝ) w (fun _ : σ => 1) 1 hRshift (c i)
      rw [basisPolynomialLift_adjoint (hnil := F.realification.lowerCentralSeries_eq_bot)
        (Pi.basisFun ℝ κ) A⁻¹ S] at hbound hSsh
      rw [basisPolynomialLift_adjoint (hnil := F.realification.lowerCentralSeries_eq_bot)
        (Pi.basisFun ℝ κ) B R] at hgrid hRsh
      simp only [small', rational', ite_eq_left hj2]
      exact ⟨hbound.mono _ T hT (div_le_div_of_nonneg_right habsorb (hT i).le), hgrid,
        (shiftedGradedPolynomialSubmodule _ _ _ _).add_mem (hsmallShift i) hSsh,
        (shiftedGradedPolynomialSubmodule _ _ _ _).add_mem (hrationalShift i) hRsh⟩
    · simp only [small', rational', ite_eq_right hj2, add_zero]
      exact ⟨(hsmallBound i).mono _ T hT (div_le_div_of_nonneg_right hbase (hT i).le),
        fun α => realDenominatorGrid_subset_of_dvd hm hmdiv (hrationalGrid i α),
        hsmallShift i, hrationalShift i⟩
  · intro z
    exact ⟨(hSbound z).mono _ T hT hbase,
      fun α => realDenominatorGrid_subset_of_dvd hm hmdiv (hRgrid z α)⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.FormalStageBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem bracketTransitionBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ bracketTransitionBudget p := by unfold bracketTransitionBudget; positivity

theorem le_bracketTransitionBudget {p : ℝ} (hp : 0 ≤ p) :
    p ≤ bracketTransitionBudget p := by
  have h8 : 0 ≤ (p + 2) ^ 8 := by positivity
  have h9 : 0 ≤ (p + 2) ^ 9 := by positivity
  unfold bracketTransitionBudget
  linarith

theorem exists_formal_stage_budget (D E : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let d := (p + D) ^ D
      let u := bracketTransitionBudget (p + d)
      let q := u + bracketConstructionBudget u
      d + (q + E) ^ E + 1 ≤ (p + C) ^ C := by
  let Pd : Polynomial ℕ := (Polynomial.X + Polynomial.C D) ^ D
  let Pt : Polynomial ℕ := Polynomial.X + Pd
  let Pu : Polynomial ℕ := 4 * Pt + (Pt + 2) ^ 8 + (Pt + 2) ^ 9 + 1
  let Pq : Polynomial ℕ := Pu + ((Pu + 2) ^ 3 + 3 * Pu + 2)
  let P : Polynomial ℕ := Pd + (Pq + Polynomial.C E) ^ E + 1
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [P, Pd, Pt, Pu, Pq, bracketTransitionBudget, bracketConstructionBudget,
    Polynomial.eval₂_pow] using hbound p hp

end Erdos3

end

end OAI
end

