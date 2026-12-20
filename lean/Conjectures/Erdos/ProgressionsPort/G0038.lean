import Conjectures.Erdos.ProgressionsPort.G0032
import Conjectures.Erdos.ProgressionsPort.G0034

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.PetalComparisonTree
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def realificationLieSubalgebra (K : LieSubalgebra ℚ L) :
    LieSubalgebra ℝ (ℝ ⊗[ℚ] L) := (realificationLieHom K.incl).range

theorem realificationLieSubalgebra_toSubmodule (K : LieSubalgebra ℚ L) :
    (realificationLieSubalgebra K).toSubmodule = K.toSubmodule.baseChange ℝ := rfl

theorem realificationLieHom_incl_injective (K : LieSubalgebra ℚ L) :
    Function.Injective (realificationLieHom K.incl) := by
  let : Module.Free ℚ ℝ := Module.Free.of_divisionRing ℚ ℝ
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) K.incl.toLinearMap
    (fun _ _ h => Subtype.ext h)

theorem rational_inclusion_mem_realificationLieSubalgebra_iff (K : LieSubalgebra ℚ L) (a : L) :
    rationalLieInclusion a ∈ realificationLieSubalgebra K ↔ a ∈ K :=
  one_tmul_mem_real_baseChange_iff K.toSubmodule a

namespace NilpotentLieBCHGroup

variable {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def realificationSubgroup (K : LieSubalgebra ℚ L) :
    Subgroup (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) :=
  realLieSubgroup (realificationLieSubalgebra K)

theorem realificationMap_incl_injective (K : LieSubalgebra ℚ L) :
    Function.Injective (realificationMap (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K)
      (hM := hnil) K.incl) := by
  intro x y hxy
  apply ext
  apply realificationLieHom_incl_injective K
  exact congrArg coord hxy

theorem realificationMap_incl_mem (K : LieSubalgebra ℚ L)
    (x : NilpotentLieBCHGroup (ℝ ⊗[ℚ] K) s
      (realification_lowerCentralSeries_eq_bot (lie_subalgebra_lowerCentralSeries_eq_bot hnil K))) :
    realificationMap (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) (hM := hnil) K.incl x ∈
      realificationSubgroup (hnil := hnil) K :=
  ⟨x.coord, rfl⟩

theorem realificationMap_incl_range (K : LieSubalgebra ℚ L) :
    (realificationMap (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) (hM := hnil) K.incl).range =
      realificationSubgroup (hnil := hnil) K := by
  ext g
  change (∃ x, realificationMap (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K)
    (hM := hnil) K.incl x = g) ↔ ∃ y, realificationLieHom K.incl y = g.coord
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.coord, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨⟨y⟩, ext hy⟩

theorem realification_subgroup_comap_incl (K : LieSubalgebra ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) :
    (Γ.map realificationHom).comap
      (realificationMap (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) (hM := hnil) K.incl) =
      (Γ.comap (map (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) K.incl)).map
        (realificationHom (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨g, hg, heq⟩ := Subgroup.mem_map.mp hx
    have hgK : g.coord ∈ K := by
      apply (rational_inclusion_mem_realificationLieSubalgebra_iff K g.coord).mp
      have hm := realificationMap_incl_mem (hnil := hnil) K x
      rw [← heq] at hm
      exact hm
    let a : NilpotentLieBCHGroup K s (lie_subalgebra_lowerCentralSeries_eq_bot hnil K) :=
      ⟨⟨g.coord, hgK⟩⟩
    have hag : map K.incl a = g := ext rfl
    refine Subgroup.mem_map.mpr ⟨a, ?_, ?_⟩
    · change map K.incl a ∈ Γ
      rwa [hag]
    · apply realificationMap_incl_injective (hnil := hnil) K
      rw [realificationMap_realificationHom, hag]
      exact heq
  · rintro ⟨a, ha, rfl⟩
    change realificationMap (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K)
      (hM := hnil) K.incl (realificationHom a) ∈ Γ.map realificationHom
    rw [realificationMap_realificationHom]
    exact Subgroup.mem_map.mpr ⟨map K.incl a, ha, rfl⟩

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

theorem lieSubalgebra_mem_iInf {η R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (U : η → LieSubalgebra R L) (x : L) : x ∈ (⨅ j, U j) ↔ ∀ j, x ∈ U j := by
  change x ∈ ((sInf (Set.range U) : LieSubalgebra R L) : Set L) ↔ _
  rw [LieSubalgebra.coe_sInf]
  simp

theorem real_baseChange_ker {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℚ V] [Module ℚ W] (f : V →ₗ[ℚ] W) :
    (LinearMap.ker f).baseChange ℝ = LinearMap.ker (f.baseChange ℝ) := by
  let : Module.Free ℚ ℝ := Module.Free.of_divisionRing ℚ ℝ
  exact (Module.Flat.ker_lTensor_eq ℝ ℝ f).symm

theorem real_baseChange_pi {η V : Type*} {W : η → Type*}
    [AddCommGroup V] [Module ℚ V] [∀ j, AddCommGroup (W j)] [∀ j, Module ℚ (W j)]
    (f : ∀ j, V →ₗ[ℚ] W j) :
    (TensorProduct.piRightHom ℚ ℝ ℝ W).comp ((LinearMap.pi f).baseChange ℝ) =
      LinearMap.pi (fun j => (f j).baseChange ℝ) := by
  ext a v
  rfl

theorem real_baseChange_iInf {η V : Type*} [Fintype η] [AddCommGroup V] [Module ℚ V]
    (U : η → Submodule ℚ V) :
    (⨅ j, U j).baseChange ℝ = ⨅ j, (U j).baseChange ℝ := by
  classical
  let f := LinearMap.pi (fun j => (U j).mkQ)
  let e := TensorProduct.piRight ℚ ℝ ℝ (fun j => V ⧸ U j)
  have hker : LinearMap.ker f = ⨅ j, U j := by
    simp only [f, LinearMap.ker_pi, Submodule.ker_mkQ]
  have hsingle (j : η) : (U j).baseChange ℝ = LinearMap.ker ((U j).mkQ.baseChange ℝ) := by
    simpa only [Submodule.ker_mkQ] using real_baseChange_ker (U j).mkQ
  rw [← hker, real_baseChange_ker]
  simp_rw [hsingle]
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_iInf]
  have heq : e (f.baseChange ℝ x) = fun j => (U j).mkQ.baseChange ℝ x :=
    congrArg (fun g => g x) (real_baseChange_pi (fun j => (U j).mkQ))
  constructor
  · intro hx
    have hz : e (f.baseChange ℝ x) = 0 := by rw [hx, map_zero]
    rw [heq] at hz
    exact fun j => congrFun hz j
  · intro hx
    apply e.injective
    rw [map_zero, heq]
    funext j
    exact hx j

theorem realificationLieSubalgebra_iInf {η L : Type*} [Fintype η]
    [LieRing L] [LieAlgebra ℚ L] (U : η → LieSubalgebra ℚ L) :
    realificationLieSubalgebra (⨅ j, U j) = ⨅ j, realificationLieSubalgebra (U j) := by
  have hsub : (⨅ j, U j).toSubmodule = ⨅ j, (U j).toSubmodule := by
    ext x
    change x ∈ (⨅ j, U j) ↔ x ∈ (⨅ j, (U j).toSubmodule)
    rw [Submodule.mem_iInf]
    exact lieSubalgebra_mem_iInf U x
  ext x
  change x ∈ (⨅ j, U j).toSubmodule.baseChange ℝ ↔ _
  rw [hsub, real_baseChange_iInf]
  simp only [Submodule.mem_iInf, lieSubalgebra_mem_iInf]
  rfl

end Erdos3

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def realWeightedGroupInclusion (c : σ → ℕ) :
    (F.weightedFiltration c).realification.Group →* F.realification.Group :=
  NilpotentLieBCHGroup.realificationMap
    (hnil := (F.weightedFiltration c).lowerCentralSeries_eq_bot)
    (hM := F.ordinary.lowerCentralSeries_eq_bot) (F.weightedSubalgebra c).incl

theorem realWeightedGroupInclusion_injective (c : σ → ℕ) :
    Function.Injective (F.realWeightedGroupInclusion c) := by
  intro x y hxy
  apply NilpotentLieBCHGroup.ext
  exact realificationLieHom_incl_injective (F.weightedSubalgebra c)
    (congrArg NilpotentLieBCHGroup.coord hxy)

noncomputable def realifiedWeightedOrbit {τ : Type*} (c : σ → ℕ) {v : τ → ℕ}
    (q : (F.realification.weightedFiltration c).PolynomialOrbit v) :
    (F.weightedFiltration c).realification.PolynomialOrbit v :=
  NilpotentLieFiltration.polynomialOrbitOfLog
    (VectorPolynomial.map (F.realifiedWeightedEquiv c).symm.toLinearMap q.log)
    ((F.realification.weightedFiltration c).adapted_map (F.weightedFiltration c).realification
      (F.realifiedWeightedEquiv c).symm.toLinearMap
      (fun n x hx => (F.realifiedWeightedEquiv_symm_mem_layer c n x).mpr hx) v q.adapted)

theorem realifiedWeightedOrbit_eval {τ : Type*} (c : σ → ℕ) {v : τ → ℕ}
    (q : (F.realification.weightedFiltration c).PolynomialOrbit v) (x : τ → ℤ) :
    F.realWeightedGroupInclusion c
      ((F.weightedFiltration c).realification.polynomialOrbitEval v x (F.realifiedWeightedOrbit c q)) =
        F.realification.weightedGroupInclusion c
          ((F.realification.weightedFiltration c).polynomialOrbitEval v x q) := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (F.weightedSubalgebra c).incl
    (eval (fun i => (x i : ℚ))
      (VectorPolynomial.map (F.realifiedWeightedEquiv c).symm.toLinearMap q.log)) = _
  rw [eval_map, ← F.realifiedWeightedEquiv_coe]
  exact congrArg (fun z : F.realification.weightedSubalgebra c => (z : ℝ ⊗[ℚ] L))
    ((F.realifiedWeightedEquiv c).apply_symm_apply _)

theorem exists_real_normalized_frozen_orbit [DecidableEq σ] (S : Finset σ) (b : σ → ℤ)
    (p : F.realification.PolynomialOrbit) (a γ : F.realification.Group)
    (hzero : F.realification.polynomialOrbitEval (freezeCoordinates S b 0) p = a * γ) :
    ∃ q : (F.weightedFiltration (retainedCoordinateWeight S)).realification.PolynomialOrbit
        (fun _ : S => 1),
      (F.weightedFiltration (retainedCoordinateWeight S)).realification.polynomialOrbitEval _ 0 q = 1 ∧
      ∀ x : S → ℤ, F.realWeightedGroupInclusion (retainedCoordinateWeight S)
        ((F.weightedFiltration (retainedCoordinateWeight S)).realification.polynomialOrbitEval _ x q) =
          a⁻¹ * F.realification.polynomialOrbitEval (freezeCoordinates S b x) p * γ⁻¹ := by
  obtain ⟨q, hq, hval⟩ := F.realification.exists_normalized_frozen_orbit S b p a γ hzero
  refine ⟨F.realifiedWeightedOrbit _ q, ?_, ?_⟩
  · apply F.realWeightedGroupInclusion_injective (retainedCoordinateWeight S)
    rw [F.realifiedWeightedOrbit_eval, hq, map_one, map_one]
  · intro x
    rw [F.realifiedWeightedOrbit_eval, hval]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3

open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem realification_sup (P Q : Submodule ℚ V) :
    (P ⊔ Q).baseChange ℝ = P.baseChange ℝ ⊔ Q.baseChange ℝ := by
  apply le_antisymm
  · rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    change (1 : ℝ) ⊗ₜ[ℚ] (a + b) ∈ _
    rw [TensorProduct.tmul_add]
    exact Submodule.add_mem_sup (Submodule.tmul_mem_baseChange_of_mem _ ha)
      (Submodule.tmul_mem_baseChange_of_mem _ hb)
  · exact sup_le (Submodule.baseChange_mono ℝ le_sup_left)
      (Submodule.baseChange_mono ℝ le_sup_right)

theorem real_four_projection (x : ℝ ⊗[ℚ] (Fin 4 → V)) (k : Fin 4) :
    (LinearMap.proj k).baseChange ℝ x =
      (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)) x k := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem real_four_single (k : Fin 4) (x : ℝ ⊗[ℚ] V) :
    (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V))
        ((LinearMap.single ℚ (fun _ : Fin 4 => V) k).baseChange ℝ x) =
      LinearMap.single ℝ (fun _ : Fin 4 => ℝ ⊗[ℚ] V) k x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    ext j
    change a ⊗ₜ[ℚ] ((Pi.single k x : Fin 4 → V) j) =
      (Pi.single k (a ⊗ₜ[ℚ] x) : Fin 4 → ℝ ⊗[ℚ] V) j
    rw [TensorProduct.tmul_single]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem real_four_alternating (x : ℝ ⊗[ℚ] (Fin 4 → V)) :
    (fourAlternatingMap (R := ℚ)).baseChange ℝ x =
      fourAlternatingMap (R := ℝ) ((TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)) x) := by
  simp only [fourAlternatingMap, LinearMap.baseChange_sub, LinearMap.baseChange_add,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.proj_apply, real_four_projection]

theorem mem_realified_four_product_iff (D : Submodule ℚ V)
    (x : ℝ ⊗[ℚ] (Fin 4 → V)) :
    x ∈ (Submodule.pi Set.univ (fun _ : Fin 4 => D)).baseChange ℝ ↔
      ∀ k, (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)) x k ∈ D.baseChange ℝ := by
  have heq : Submodule.pi Set.univ (fun _ : Fin 4 => D) =
      ⨅ k : Fin 4, D.comap (LinearMap.proj k) := by
    ext v
    simp [Submodule.mem_pi]
  rw [heq, real_baseChange_iInf]
  simp only [Submodule.mem_iInf, realification_comap, Submodule.mem_comap, real_four_projection]

theorem realification_fourCommonModulo (C D : Submodule ℚ V) :
    ((fourCommonModulo C D).baseChange ℝ).map
        (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).toLinearMap =
      fourCommonModulo (C.baseChange ℝ) (D.baseChange ℝ) := by
  let e := TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)
  have hmem (x : ℝ ⊗[ℚ] (Fin 4 → V)) :
      x ∈ (fourCommonModulo C D).baseChange ℝ ↔
        e x ∈ fourCommonModulo (C.baseChange ℝ) (D.baseChange ℝ) := by
    rw [fourCommonModulo, realification_inf, Submodule.mem_inf,
      mem_realified_four_product_iff, real_baseChange_iInf, mem_fourCommonModulo]
    simp only [e, Submodule.mem_iInf, realification_comap, Submodule.mem_comap,
      LinearMap.baseChange_sub, LinearMap.sub_apply, real_four_projection]
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).mp hx
  · intro hv
    refine ⟨e.symm v, (hmem _).mpr ?_, e.apply_symm_apply v⟩
    simpa only [e.apply_symm_apply] using hv

theorem realification_fourBalancedDependent (D : Submodule ℚ V) :
    ((fourBalancedDependent D).baseChange ℝ).map
        (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).toLinearMap =
      fourBalancedDependent (D.baseChange ℝ) := by
  let e := TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)
  have hmem (x : ℝ ⊗[ℚ] (Fin 4 → V)) :
      x ∈ (fourBalancedDependent D).baseChange ℝ ↔
        e x ∈ fourBalancedDependent (D.baseChange ℝ) := by
    rw [fourBalancedDependent, realification_inf, realification_ker, Submodule.mem_inf,
      mem_realified_four_product_iff, LinearMap.mem_ker, real_four_alternating,
      mem_fourBalancedDependent, fourAlternatingMap_apply]
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).mp hx
  · intro hv
    refine ⟨e.symm v, (hmem _).mpr ?_, e.apply_symm_apply v⟩
    simpa only [e.apply_symm_apply] using hv

theorem realification_fourRefinedRelation (C D : Submodule ℚ V)
    (K : Submodule ℚ (Fin 4 → V)) :
    ((fourRefinedRelation C D K).baseChange ℝ).map
        (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).toLinearMap =
      fourRefinedRelation (C.baseChange ℝ) (D.baseChange ℝ)
        ((K.baseChange ℝ).map (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).toLinearMap) := by
  rw [fourRefinedRelation, realification_sup, realification_inf, Submodule.map_sup,
    Submodule.map_inf _ (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).injective,
    realification_fourCommonModulo, realification_fourBalancedDependent]
  rfl

theorem realification_fourPetalSpace (D : Submodule ℚ V)
    (K : Submodule ℚ (Fin 4 → V)) :
    (fourPetalSpace D K).baseChange ℝ =
      fourPetalSpace (D.baseChange ℝ)
        ((K.baseChange ℝ).map (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).toLinearMap) := by
  rw [fourPetalSpace, realification_inf, realification_comap]
  ext x
  change (x ∈ D.baseChange ℝ ∧
      (LinearMap.single ℚ (fun _ : Fin 4 => V) 0).baseChange ℝ x ∈ K.baseChange ℝ) ↔
    (x ∈ D.baseChange ℝ ∧ LinearMap.single ℝ (fun _ : Fin 4 => ℝ ⊗[ℚ] V) 0 x ∈
      (K.baseChange ℝ).map (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).toLinearMap)
  apply and_congr_right
  intro _
  rw [← real_four_single]
  constructor
  · intro hx
    exact ⟨_, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    have h := (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).injective he
    rwa [← h]

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

noncomputable def symbolPointwiseSubalgebra (U : LieSubalgebra ℚ F.AssociatedGraded) :
    LieSubalgebra ℚ (F.PolynomialSymbol w) :=
  (coefficientLieSubalgebra U).comap (F.gradedSymbolPolynomialLie b ω hlayers w)

theorem mem_symbolPointwiseSubalgebra_iff (U : LieSubalgebra ℚ F.AssociatedGraded)
    (x : F.PolynomialSymbol w) :
    x ∈ F.symbolPointwiseSubalgebra b ω hlayers w U ↔
      ∀ α, coefficients (F.gradedSymbolPolynomial b ω hlayers w x) α ∈ U := Iff.rfl

theorem mem_symbolPointwiseSubalgebra_iff_values (U : LieSubalgebra ℚ F.AssociatedGraded)
    (x : F.PolynomialSymbol w) :
    x ∈ F.symbolPointwiseSubalgebra b ω hlayers w U ↔
      ∀ t : σ → ℚ, eval t (F.gradedSymbolPolynomial b ω hlayers w x) ∈ U := by
  rw [F.mem_symbolPointwiseSubalgebra_iff]
  exact (eval_mem_iff_coefficients U.toSubmodule _).symm

theorem gradedSymbolPolynomial_block_coefficient [DecidableEq σ]
    (α β : σ →₀ ℕ) (x : F.PolynomialSymbol w) :
    coefficients (F.gradedSymbolPolynomial b ω hlayers w
      (basisCoordinateProjection (F.polynomialSymbolBasis b ω hlayers w)
        {z | z.val.1 = α} x)) β =
      if β = α then coefficients (F.gradedSymbolPolynomial b ω hlayers w x) β else 0 := by
  classical
  apply (F.associatedGradedBasis b ω hlayers).repr.injective
  ext i
  by_cases hβ : β = α
  · rw [ite_eq_left hβ]
    by_cases hd : Finsupp.weight w β = ω i
    · rw [F.gradedSymbolPolynomial_coefficient b ω hlayers w _ ⟨(β, i), hd⟩,
        F.gradedSymbolPolynomial_coefficient b ω hlayers w x ⟨(β, i), hd⟩,
        basisCoordinateProjection_repr]
      exact ite_eq_left hβ
    · rw [F.gradedSymbolPolynomial_coefficient_of_ne b ω hlayers w _ β i hd,
        F.gradedSymbolPolynomial_coefficient_of_ne b ω hlayers w x β i hd]
  · rw [ite_eq_right hβ, map_zero, Finsupp.zero_apply]
    by_cases hd : Finsupp.weight w β = ω i
    · rw [F.gradedSymbolPolynomial_coefficient b ω hlayers w _ ⟨(β, i), hd⟩,
        basisCoordinateProjection_repr]
      exact ite_eq_right hβ
    · exact F.gradedSymbolPolynomial_coefficient_of_ne b ω hlayers w _ β i hd

theorem symbolPointwiseSubalgebra_blockInvariant (U : LieSubalgebra ℚ F.AssociatedGraded) :
    BasisBlockInvariant (F.polynomialSymbolBasis b ω hlayers w) (fun z => z.val.1)
      (F.symbolPointwiseSubalgebra b ω hlayers w U).toSubmodule := by
  classical
  intro α x hx
  apply (F.mem_symbolPointwiseSubalgebra_iff b ω hlayers w U _).mpr
  intro β
  rw [F.gradedSymbolPolynomial_block_coefficient]
  split_ifs
  · exact (F.mem_symbolPointwiseSubalgebra_iff b ω hlayers w U x).mp hx β
  · exact U.zero_mem

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

section Algebra

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def petalComparisonSpace (C P K : Submodule R V) : Submodule R (Fin 2 → V) :=
  (C ⊔ K).comap (LinearMap.proj (1 : Fin 2) : (Fin 2 → V) →ₗ[R] V) ⊓
    (P ⊔ K).comap ((LinearMap.proj (0 : Fin 2) : (Fin 2 → V) →ₗ[R] V) -
      (LinearMap.proj (1 : Fin 2) : (Fin 2 → V) →ₗ[R] V))

theorem mem_petalComparisonSpace (C P K : Submodule R V) (x : Fin 2 → V) :
    x ∈ petalComparisonSpace C P K ↔ x 1 ∈ C ⊔ K ∧ x 0 - x 1 ∈ P ⊔ K := Iff.rfl

theorem petalComparisonSpace_decompose (C P K : Submodule R V) (x : Fin 2 → V)
    (hx : x ∈ petalComparisonSpace C P K) :
    ∃ c ∈ C, ∃ p ∈ P, ∃ k₀ ∈ K, ∃ k₁ ∈ K,
      x 0 = c + p + k₀ ∧ x 1 = c + k₁ := by
  obtain ⟨c, hc, k₁, hk₁, h₁⟩ := Submodule.mem_sup.mp hx.1
  obtain ⟨p, hp, k₀, hk₀, h₀⟩ := Submodule.mem_sup.mp hx.2
  change c + k₁ = x 1 at h₁
  change p + k₀ = x 0 - x 1 at h₀
  refine ⟨c, hc, p, hp, k₁ + k₀, K.add_mem hk₁ hk₀, k₁, hk₁, ?_, h₁.symm⟩
  calc
    x 0 = (x 0 - x 1) + x 1 := (sub_add_cancel _ _).symm
    _ = (p + k₀) + (c + k₁) := by rw [← h₀, ← h₁]
    _ = c + p + (k₁ + k₀) := by abel

theorem petalComparisonSpace_le_pi (C P K U : Submodule R V)
    (hC : C ≤ U) (hP : P ≤ U) (hK : K ≤ U) :
    petalComparisonSpace C P K ≤ Submodule.pi Set.univ (fun _ : Fin 2 => U) := by
  intro x hx
  obtain ⟨c, hc, p, hp, k₀, hk₀, k₁, hk₁, h₀, h₁⟩ := petalComparisonSpace_decompose C P K x hx
  apply Submodule.mem_pi.mpr
  intro i _
  fin_cases i
  · change x 0 ∈ U
    rw [h₀]
    exact U.add_mem (U.add_mem (hC hc) (hP hp)) (hK hk₀)
  · change x 1 ∈ U
    rw [h₁]
    exact U.add_mem (hC hc) (hK hk₁)

end Algebra

open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem real_pair_projection (x : ℝ ⊗[ℚ] (Fin 2 → V)) (k : Fin 2) :
    (LinearMap.proj k).baseChange ℝ x =
      (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 2 => V)) x k := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem realification_petalComparisonSpace (C P K : Submodule ℚ V) :
    ((petalComparisonSpace C P K).baseChange ℝ).map
        (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 2 => V)).toLinearMap =
      petalComparisonSpace (C.baseChange ℝ) (P.baseChange ℝ) (K.baseChange ℝ) := by
  let e := TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 2 => V)
  have hmem (x : ℝ ⊗[ℚ] (Fin 2 → V)) :
      x ∈ (petalComparisonSpace C P K).baseChange ℝ ↔
        e x ∈ petalComparisonSpace (C.baseChange ℝ) (P.baseChange ℝ) (K.baseChange ℝ) := by
    simp only [petalComparisonSpace, realification_inf, realification_comap, realification_sup,
      Submodule.mem_inf, Submodule.mem_comap, LinearMap.baseChange_sub, LinearMap.sub_apply,
      LinearMap.proj_apply, real_pair_projection, e]
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).mp hx
  · intro hv
    refine ⟨e.symm v, (hmem _).mpr ?_, e.apply_symm_apply v⟩
    simpa only [e.apply_symm_apply] using hv

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix TensorProduct

theorem realification_map {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (U : Submodule ℚ V) (f : V →ₗ[ℚ] W) :
    (U.map f).baseChange ℝ = (U.baseChange ℝ).map (f.baseChange ℝ) := by
  rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span]
  apply congrArg (Submodule.span ℝ)
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(1 : ℝ) ⊗ₜ[ℚ] x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩

theorem realificationLieSubalgebra_map {L M : Type*}
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    (U : LieSubalgebra ℚ L) (f : L →ₗ⁅ℚ⁆ M) :
    realificationLieSubalgebra (U.map f) =
      (realificationLieSubalgebra U).map (realificationLieHom f) := by
  apply LieSubalgebra.toSubmodule_injective
  exact realification_map U.toSubmodule f.toLinearMap

theorem toLin_baseChange_coordinates {ι κ L M : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    (e : Basis ι ℚ L) (f : Basis κ ℚ M) (T : Matrix ι κ ℚ) (y : ℝ ⊗[ℚ] M) :
    (e.baseChange ℝ).equivFun ((Matrix.toLin f e T).baseChange ℝ y) =
      (fun i j => (T i j : ℝ)) *ᵥ (f.baseChange ℝ).equivFun y := by
  classical
  simpa only [LinearMap.toMatrix_toLin] using
    (baseChange_matrix_apply f e (Matrix.toLin f e T) y).symm

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

noncomputable def symbolSubalgebraQuotientMap (U : LieSubalgebra ℚ F.AssociatedGraded) :
    F.PolynomialSymbol w →ₗ[ℚ] VectorPolynomial σ ℚ (F.AssociatedGraded ⧸ U.toSubmodule) :=
  (VectorPolynomial.map U.toSubmodule.mkQ).comp (F.gradedSymbolPolynomial b ω hlayers w)

theorem symbolPointwiseSubalgebra_eq_ker (U : LieSubalgebra ℚ F.AssociatedGraded) :
    (F.symbolPointwiseSubalgebra b ω hlayers w U).toSubmodule =
      LinearMap.ker (F.symbolSubalgebraQuotientMap b ω hlayers w U) := by
  ext x
  change x ∈ F.symbolPointwiseSubalgebra b ω hlayers w U ↔
    F.symbolSubalgebraQuotientMap b ω hlayers w U x = 0
  rw [F.mem_symbolPointwiseSubalgebra_iff]
  constructor
  · intro hx
    apply coefficients.injective
    ext α
    change coefficients (VectorPolynomial.map U.toSubmodule.mkQ
      (F.gradedSymbolPolynomial b ω hlayers w x)) α = _
    rw [coefficients_map, map_zero, Finsupp.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero U.toSubmodule).mpr (hx α)
  · intro hx α
    have hc := congrArg (fun p => coefficients p α) hx
    change coefficients (VectorPolynomial.map U.toSubmodule.mkQ
      (F.gradedSymbolPolynomial b ω hlayers w x)) α = _ at hc
    rw [coefficients_map, map_zero, Finsupp.zero_apply] at hc
    exact (Submodule.Quotient.mk_eq_zero U.toSubmodule).mp hc

theorem symbolSubalgebraQuotientMap_real_coefficient
    (U : LieSubalgebra ℚ F.AssociatedGraded) (x : F.RealPolynomialSymbol w) (α : σ →₀ ℕ) :
    coefficients (VectorPolynomial.realificationLinearEquiv
      ((F.symbolSubalgebraQuotientMap b ω hlayers w U).baseChange ℝ x)) α =
      U.toSubmodule.mkQ.baseChange ℝ
        (coefficients (F.realGradedSymbolPolynomial b ω hlayers w x) α) := by
  unfold symbolSubalgebraQuotientMap
  exact F.realGradedSymbolPolynomial_map_coefficient b ω hlayers w U.toSubmodule.mkQ x α

theorem mem_real_symbolPointwiseSubalgebra_iff_coefficients
    (U : LieSubalgebra ℚ F.AssociatedGraded) (x : F.RealPolynomialSymbol w) :
    x ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hlayers w U) ↔
      ∀ α, coefficients (F.realGradedSymbolPolynomial b ω hlayers w x) α ∈
        realificationLieSubalgebra U := by
  change x ∈ (F.symbolPointwiseSubalgebra b ω hlayers w U).toSubmodule.baseChange ℝ ↔ _
  rw [F.symbolPointwiseSubalgebra_eq_ker, real_baseChange_ker]
  change (F.symbolSubalgebraQuotientMap b ω hlayers w U).baseChange ℝ x = 0 ↔ _
  rw [VectorPolynomial.realificationLinearEquiv_eq_zero_iff]
  have hker : U.toSubmodule.baseChange ℝ = LinearMap.ker (U.toSubmodule.mkQ.baseChange ℝ) := by
    simpa only [Submodule.ker_mkQ] using real_baseChange_ker U.toSubmodule.mkQ
  constructor
  · intro hx α
    change coefficients (F.realGradedSymbolPolynomial b ω hlayers w x) α ∈ U.toSubmodule.baseChange ℝ
    rw [hker]
    change U.toSubmodule.mkQ.baseChange ℝ
      (coefficients (F.realGradedSymbolPolynomial b ω hlayers w x) α) = 0
    exact (F.symbolSubalgebraQuotientMap_real_coefficient b ω hlayers w U x α).symm.trans (hx α)
  · intro hx α
    have h := hx α
    change coefficients (F.realGradedSymbolPolynomial b ω hlayers w x) α ∈ U.toSubmodule.baseChange ℝ at h
    rw [hker] at h
    exact (F.symbolSubalgebraQuotientMap_real_coefficient b ω hlayers w U x α).trans h

theorem mem_real_symbolPointwiseSubalgebra_iff_values
    (U : LieSubalgebra ℚ F.AssociatedGraded) (x : F.RealPolynomialSymbol w) :
    x ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hlayers w U) ↔
      ∀ t : σ → ℝ, eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w x) ∈
        realificationLieSubalgebra U := by
  rw [F.mem_real_symbolPointwiseSubalgebra_iff_coefficients]
  exact (eval₂_mem_iff_coefficients (realificationLieSubalgebra U).toSubmodule _).symm

theorem symbolPointwiseSubalgebra_iInf {η : Type*} (U : η → LieSubalgebra ℚ F.AssociatedGraded) :
    F.symbolPointwiseSubalgebra b ω hlayers w (⨅ j, U j) =
      ⨅ j, F.symbolPointwiseSubalgebra b ω hlayers w (U j) := by
  ext x
  rw [lieSubalgebra_mem_iInf, F.mem_symbolPointwiseSubalgebra_iff]
  simp only [F.mem_symbolPointwiseSubalgebra_iff, lieSubalgebra_mem_iInf]
  exact forall_comm

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

section Functional

variable {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M]

def pairDifferenceFunctional (η : L →ₗ[R] M) : (Fin 2 → L) →ₗ[R] M :=
  η.comp (LinearMap.proj (0 : Fin 2)) - η.comp (LinearMap.proj (1 : Fin 2))

theorem pairDifferenceFunctional_apply (η : L →ₗ[R] M) (z : Fin 2 → L) :
    pairDifferenceFunctional η z = η (z 0) - η (z 1) := rfl

end Functional

theorem petalComparisonSpace_top_tree
    {I L M : Type*} [LieRing L] [LieAlgebra ℚ L] [AddCommGroup M] [Module ℚ M]
    {s r : ℕ} (F : DegreeRankLieFiltration L s r) (d : I → ℕ)
    (C P : I → Submodule ℚ L) (hC : ∀ i, C i ≤ F.layer (d i) 1)
    (hP : ∀ i, P i ≤ F.layer (d i) 1)
    (η : L →ₗ[ℚ] M) (a : FreeMagma I)
    (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (hinvariant : ∀ c p : I → L, (∀ i, c i ∈ C i) → (∀ i, p i ∈ P i) →
      η (lieTreeEval (c + p) a) = η (lieTreeEval c a))
    (z : I → Fin 2 → L)
    (hz : ∀ i, z i ∈ petalComparisonSpace (C i) (P i) (F.layer (d i) 2)) :
    pairDifferenceFunctional η (lieTreeEval z a) = 0 := by
  classical
  choose c hc p hp k₀ hk₀ k₁ hk₁ h₀ h₁ using
    (fun i => petalComparisonSpace_decompose (C i) (P i) (F.layer (d i) 2) (z i) (hz i))
  have hle (i : I) : F.layer (d i) 2 ≤ F.layer (d i) 1 :=
    F.lex_antitone (Or.inr ⟨rfl, by omega⟩)
  have hz₀ (i : I) : z i 0 ∈ F.layer (d i) 1 := by
    rw [h₀]
    exact (F.layer (d i) 1).add_mem ((F.layer (d i) 1).add_mem (hC i (hc i)) (hP i (hp i)))
      (hle i (hk₀ i))
  have hz₁ (i : I) : z i 1 ∈ F.layer (d i) 1 := by
    rw [h₁]
    exact (F.layer (d i) 1).add_mem (hC i (hc i)) (hle i (hk₁ i))
  have hdiff₀ (i : I) : z i 0 - (c i + p i) ∈ F.layer (d i) 2 := by
    rw [h₀]
    simpa only [add_sub_cancel_left] using hk₀ i
  have hdiff₁ (i : I) : z i 1 - c i ∈ F.layer (d i) 2 := by
    rw [h₁]
    simpa only [add_sub_cancel_left] using hk₁ i
  have heq₀ := F.top_lieTreeEval_congr (fun i => z i 0) (c + p) d hz₀
    (fun i => (F.layer (d i) 1).add_mem (hC i (hc i)) (hP i (hp i))) hdiff₀ a hd hr
  have heq₁ := F.top_lieTreeEval_congr (fun i => z i 1) c d hz₁
    (fun i => hC i (hc i)) hdiff₁ a hd hr
  change η ((liePiEval (0 : Fin 2)) (lieTreeEval z a)) -
    η ((liePiEval (1 : Fin 2)) (lieTreeEval z a)) = 0
  rw [map_lieTreeEval, map_lieTreeEval]
  change η (lieTreeEval (fun i => z i 0) a) - η (lieTreeEval (fun i => z i 1) a) = 0
  rw [heq₀, heq₁, hinvariant c p hc hp, sub_self]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealDualRationalBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]

noncomputable def realDualBasis (b : Basis ι ℝ L) : Basis (ι ⊕ ι) ℝ (DualLieAlgebra L) :=
  (b.prod b).map dualRealCoordinates.symm

@[simp] theorem realDualBasis_inl (b : Basis ι ℝ L) (i : ι) :
    realDualBasis b (Sum.inl i) = dualConstantLie (b i) := by
  simp [realDualBasis, Basis.map_apply]

@[simp] theorem realDualBasis_inr (b : Basis ι ℝ L) (i : ι) :
    realDualBasis b (Sum.inr i) = dualInfinitesimal (b i) := by
  simp [realDualBasis, Basis.map_apply]

@[simp] theorem realDualBasis_repr_inl (b : Basis ι ℝ L) (x : DualLieAlgebra L) (i : ι) :
    (realDualBasis b).repr x (Sum.inl i) = b.repr (dualBaseLinear x) i := by
  simp [realDualBasis, Basis.map_repr]

@[simp] theorem realDualBasis_repr_inr (b : Basis ι ℝ L) (x : DualLieAlgebra L) (i : ι) :
    (realDualBasis b).repr x (Sum.inr i) = b.repr (dualTangentLinear x) i := by
  simp [realDualBasis, Basis.map_repr]

def dualStructureConstants (c : ι → ι → ι → ℚ) : (ι ⊕ ι) → (ι ⊕ ι) → (ι ⊕ ι) → ℚ
  | Sum.inl i, Sum.inl j, Sum.inl k => c i j k
  | Sum.inl i, Sum.inr j, Sum.inr k => c i j k
  | Sum.inr i, Sum.inl j, Sum.inr k => c i j k
  | _, _, _ => 0

theorem realDualBasis_structure (b : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hc : ∀ i j k, algebraMap ℚ ℝ (c i j k) = b.repr ⁅b i, b j⁆ k)
    (i j k : ι ⊕ ι) :
    algebraMap ℚ ℝ (dualStructureConstants c i j k) =
      (realDualBasis b).repr ⁅realDualBasis b i, realDualBasis b j⁆ k := by
  cases i <;> cases j <;> cases k <;>
    simp [dualStructureConstants, dualBaseLinear_lie, dualTangentLinear_lie, ← hc]

theorem dualStructureConstants_height (c : ι → ι → ι → ℚ) {H : ℕ} (hH : 1 ≤ H)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H) (i j k : ι ⊕ ι) :
    RationalHeightLE (dualStructureConstants c i j k) H := by
  cases i <;> cases j <;> cases k <;>
    first | exact hc _ _ _ | exact rationalHeightLE_zero hH

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup

private theorem dual_basis_bound {ι L : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L] (e : Basis ι ℝ L)
    (z : DualLieAlgebra L) (M : ℝ)
    (hb : ∀ i, |e.repr (dualBaseLinear z) i| ≤ M)
    (ht : ∀ i, |e.repr (dualTangentLinear z) i| ≤ M) :
    ∀ i, |(realDualBasis e).repr z i| ≤ M := by
  intro i
  cases i with
  | inl i => simpa only [realDualBasis_repr_inl] using hb i
  | inr i => simpa only [realDualBasis_repr_inr] using ht i

set_option maxHeartbeats 670000 in
theorem exists_dual_coordinate_operation_bound (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L]
      [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥),
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      1 ≤ H → 0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      (∀ z : DualGroup hnil,
        (∀ i, |e.repr (dualBaseLinear z.coord) i| ≤ Real.exp ((p + 2) ^ a)) →
        (∀ i, |e.repr (dualTangentLinear z.coord) i| ≤ Real.exp ((p + 2) ^ a)) →
        ∀ i, |e.repr (dualLogDerivative z) i| ≤ Real.exp ((p + C) ^ C)) ∧
      (∀ (g : NilpotentLieBCHGroup L s hnil) (x : L),
        (∀ i, |e.repr g.coord i| ≤ Real.exp ((p + 2) ^ a)) →
        (∀ i, |e.repr x i| ≤ Real.exp ((p + 2) ^ a)) →
        ∀ i, |e.repr (dualAdjoint g x) i| ≤ Real.exp ((p + C) ^ C)) := by
  have hproductExists := exists_bch_fixed_product_exp_bound s a 3
  obtain ⟨K, _, hproduct⟩ := hproductExists
  let B : Polynomial ℕ := (2 * Polynomial.X + Polynomial.C K) ^ K
  have hboundExists := exists_natPolynomial_eval_budget B
  obtain ⟨C, hC, hbound⟩ := hboundExists
  refine ⟨C, hC, ?_⟩
  intro ι L _ _ _ _ _ e c H p hnil hstructure hH hp hd hHp hc
  have hfinal : (2 * p + K) ^ K ≤ (p + C) ^ C := by
    simpa [B, Polynomial.eval₂_pow] using hbound p hp
  have hinput : Real.exp ((p + 2) ^ a) ≤ Real.exp ((2 * p + 2) ^ a) :=
    Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by linarith) a)
  have hdim : (Fintype.card (ι ⊕ ι) : ℝ) ≤ 2 * p := by
    rw [Fintype.card_sum, Nat.cast_add]
    linarith
  have hproducts (rs : List (DualGroup hnil)) (hlen : rs.length ≤ 3)
      (hrs : ∀ r ∈ rs, ∀ i,
        |(realDualBasis e).repr r.coord i| ≤ Real.exp ((p + 2) ^ a)) :
      ∀ i, |(realDualBasis e).repr rs.prod.coord i| ≤ Real.exp ((p + C) ^ C) := by
    have hb := hproduct (realDualBasis e) (dualStructureConstants c) H (2 * p)
      (dualLie_lowerCentralSeries_eq_bot hnil) rs (realDualBasis_structure e c hstructure)
      (by positivity) hdim hlen (hHp.trans (Real.exp_le_exp.mpr (by linarith)))
      (dualStructureConstants_height c hH hc) (fun r hr i => (hrs r hr i).trans hinput)
    exact fun i => (hb i).trans (Real.exp_le_exp.mpr hfinal)
  constructor
  · intro z hbase htangent i
    have hconst : ∀ j, |(realDualBasis e).repr
        ((dualConstantHom (dualBaseHom z))⁻¹).coord j| ≤ Real.exp ((p + 2) ^ a) := by
      apply dual_basis_bound
      · intro j
        change |e.repr (dualBaseLinear (-dualConstantLie (dualBaseLinear z.coord))) j| ≤ _
        simpa only [map_neg, dualBaseLinear_constant, Finsupp.neg_apply, abs_neg] using hbase j
      · intro j
        change |e.repr (dualTangentLinear (-dualConstantLie (dualBaseLinear z.coord))) j| ≤ _
        simp only [map_neg, dualTangentLinear_constant, neg_zero, map_zero, Finsupp.zero_apply, abs_zero]
        exact Real.exp_nonneg _
    have hinputs : ∀ r ∈ [z, (dualConstantHom (dualBaseHom z))⁻¹],
        ∀ j, |(realDualBasis e).repr r.coord j| ≤ Real.exp ((p + 2) ^ a) := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact dual_basis_bound e _ _ hbase htangent
      · exact hconst
    have hh := hproducts [z, (dualConstantHom (dualBaseHom z))⁻¹] (by simp) hinputs (Sum.inr i)
    simpa only [List.prod_cons, List.prod_nil, mul_one, realDualBasis_repr_inr, dualLogDerivative] using hh
  · intro g x hg hx i
    have hleft : ∀ j, |(realDualBasis e).repr (dualConstantHom g).coord j| ≤
        Real.exp ((p + 2) ^ a) := by
      apply dual_basis_bound
      · intro j
        change |e.repr (dualBaseLinear (dualConstantLie g.coord)) j| ≤ _
        simpa only [dualBaseLinear_constant] using hg j
      · intro j
        change |e.repr (dualTangentLinear (dualConstantLie g.coord)) j| ≤ _
        simp only [dualTangentLinear_constant, map_zero, Finsupp.zero_apply, abs_zero]
        exact Real.exp_nonneg _
    have hmiddle : ∀ j, |(realDualBasis e).repr (dualTangentElement (hnil := hnil) x).coord j| ≤
        Real.exp ((p + 2) ^ a) := by
      apply dual_basis_bound
      · intro j
        change |e.repr (dualBaseLinear (dualInfinitesimal x)) j| ≤ _
        simp only [dualBaseLinear_infinitesimal, map_zero, Finsupp.zero_apply, abs_zero]
        exact Real.exp_nonneg _
      · intro j
        change |e.repr (dualTangentLinear (dualInfinitesimal x)) j| ≤ _
        simpa only [dualTangentLinear_infinitesimal] using hx j
    have hright : ∀ j, |(realDualBasis e).repr ((dualConstantHom g)⁻¹).coord j| ≤
        Real.exp ((p + 2) ^ a) := by
      intro j
      simpa only [coord_inv, map_neg, Finsupp.neg_apply, abs_neg] using hleft j
    have hinputs : ∀ r ∈ [dualConstantHom g, dualTangentElement x, (dualConstantHom g)⁻¹],
        ∀ j, |(realDualBasis e).repr r.coord j| ≤ Real.exp ((p + 2) ^ a) := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hleft
      · exact hmiddle
      · exact hright
    have hh := hproducts [dualConstantHom g, dualTangentElement x, (dualConstantHom g)⁻¹]
      (by simp) hinputs (Sum.inr i)
    simpa only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, realDualBasis_repr_inr, dualAdjoint] using hh

end Erdos3

end

section

namespace Erdos3

open Module

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def rationalDualBasis (b : Basis ι ℚ L) : Basis (ι ⊕ ι) ℚ (DualLieAlgebra L) :=
  (b.prod b).map dualCoordinates.symm

@[simp] theorem rationalDualBasis_inl (b : Basis ι ℚ L) (i : ι) :
    rationalDualBasis b (Sum.inl i) = dualConstantLie (b i) := by
  simp [rationalDualBasis, Basis.map_apply]

@[simp] theorem rationalDualBasis_inr (b : Basis ι ℚ L) (i : ι) :
    rationalDualBasis b (Sum.inr i) = dualInfinitesimal (b i) := by
  simp [rationalDualBasis, Basis.map_apply]

@[simp] theorem rationalDualBasis_repr_inl (b : Basis ι ℚ L) (x : DualLieAlgebra L) (i : ι) :
    (rationalDualBasis b).repr x (Sum.inl i) = b.repr (dualBaseLinear x) i := by
  simp [rationalDualBasis, Basis.map_repr]

@[simp] theorem rationalDualBasis_repr_inr (b : Basis ι ℚ L) (x : DualLieAlgebra L) (i : ι) :
    (rationalDualBasis b).repr x (Sum.inr i) = b.repr (dualTangentLinear x) i := by
  simp [rationalDualBasis, Basis.map_repr]

theorem rationalDualBasis_structure (b : Basis ι ℚ L) (i j k : ι ⊕ ι) :
    lieStructureConstants (L := DualLieAlgebra L) (rationalDualBasis b) i j k =
      dualStructureConstants (lieStructureConstants b) i j k := by
  cases i <;> cases j <;> cases k <;>
    simp [lieStructureConstants, dualStructureConstants, dualBaseLinear_lie, dualTangentLinear_lie]

theorem rationalDualBasis_structure_height (b : Basis ι ℚ L) {H : ℕ} (hH : 1 ≤ H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H) (i j k : ι ⊕ ι) :
    RationalHeightLE (lieStructureConstants (L := DualLieAlgebra L) (rationalDualBasis b) i j k) H := by
  rw [rationalDualBasis_structure]
  exact dualStructureConstants_height _ hH hc i j k

theorem rationalDualBasis_grid_iff [Fintype ι] (b : Basis ι ℚ L) (l : ℕ) (x : DualLieAlgebra L) :
    (rationalDualBasis b).equivFun x ∈ denominatorGrid l ↔
      b.equivFun (dualBaseLinear x) ∈ denominatorGrid l ∧
      b.equivFun (dualTangentLinear x) ∈ denominatorGrid l := by
  constructor
  · rintro ⟨a, ha⟩
    constructor
    · exact ⟨fun i => a (Sum.inl i), fun i => by
        simpa only [Basis.equivFun_apply, Pi.smul_apply, rationalDualBasis_repr_inl] using ha (Sum.inl i)⟩
    · exact ⟨fun i => a (Sum.inr i), fun i => by
        simpa only [Basis.equivFun_apply, Pi.smul_apply, rationalDualBasis_repr_inr] using ha (Sum.inr i)⟩
  · rintro ⟨⟨a, ha⟩, ⟨b', hb'⟩⟩
    refine ⟨Sum.elim a b', ?_⟩
    intro i
    cases i with
    | inl i => simpa only [Sum.elim_inl, Basis.equivFun_apply, Pi.smul_apply, rationalDualBasis_repr_inl] using ha i
    | inr i => simpa only [Sum.elim_inr, Basis.equivFun_apply, Pi.smul_apply, rationalDualBasis_repr_inr] using hb' i

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup

theorem exists_rational_dual_operation_grid (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥),
      1 ≤ H → 0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        (∀ z : DualGroup hnil,
          e.equivFun (dualBaseLinear z.coord) ∈ denominatorGrid l →
          e.equivFun (dualTangentLinear z.coord) ∈ denominatorGrid l →
          e.equivFun (dualLogDerivative z) ∈ denominatorGrid m) ∧
        (∀ (g : NilpotentLieBCHGroup L s hnil) (x : L),
          e.equivFun g.coord ∈ denominatorGrid l → e.equivFun x ∈ denominatorGrid l →
          e.equivFun (dualAdjoint g x) ∈ denominatorGrid m) := by
  have hproductsExists := exists_bch_rational_product_bound s 3
  obtain ⟨D, _, hproducts⟩ := hproductsExists
  let B : Polynomial ℕ := (2 * Polynomial.X + Polynomial.C D) ^ D
  have hboundExists := exists_natPolynomial_eval_budget B
  obtain ⟨C, hC, hbound⟩ := hboundExists
  refine ⟨C, hC, ?_⟩
  intro ι L _ _ _ e H p hnil hH hp hd hHp hc l hl hlp
  have hp2 : p ≤ 2 * p := by linarith
  have hdim : (Fintype.card (ι ⊕ ι) : ℝ) ≤ 2 * p := by
    rw [Fintype.card_sum, Nat.cast_add]
    linarith
  have hdata := hproducts (rationalDualBasis e) H (2 * p) (dualLie_lowerCentralSeries_eq_bot hnil)
    (by positivity) hdim (hHp.trans (Real.exp_le_exp.mpr hp2))
    (rationalDualBasis_structure_height e hH hc) l hl (hlp.trans (Real.exp_le_exp.mpr hp2))
  obtain ⟨m, hm, hmp, hlm, hprod⟩ := hdata
  have hfinal : (2 * p + D) ^ D ≤ (p + C) ^ C := by
    simpa [B, Polynomial.eval₂_pow] using hbound p hp
  have hzero : (0 : ι → ℚ) ∈ denominatorGrid l := ⟨0, by intro i; simp⟩
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hfinal), hlm, ?_, ?_⟩
  · intro z hb ht
    have hz := (rationalDualBasis_grid_iff e l z.coord).mpr ⟨hb, ht⟩
    have hconst : (rationalDualBasis e).equivFun (dualConstantHom (dualBaseHom z)).coord ∈
        denominatorGrid l := by
      apply (rationalDualBasis_grid_iff e l _).mpr
      change e.equivFun (dualBaseLinear (dualConstantLie (dualBaseLinear z.coord))) ∈ _ ∧
        e.equivFun (dualTangentLinear (dualConstantLie (dualBaseLinear z.coord))) ∈ _
      simpa only [dualBaseLinear_constant, dualTangentLinear_constant, map_zero] using And.intro hb hzero
    have hinv : (rationalDualBasis e).equivFun ((dualConstantHom (dualBaseHom z))⁻¹).coord ∈
        denominatorGrid l := by
      simpa only [coord_inv, map_neg] using denominatorGrid_neg l hconst
    have hinputs : ∀ r ∈ [z, (dualConstantHom (dualBaseHom z))⁻¹],
        (rationalDualBasis e).equivFun r.coord ∈ denominatorGrid l := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hz
      · exact hinv
    have hout := (rationalDualBasis_grid_iff e m _).mp
      (hprod [z, (dualConstantHom (dualBaseHom z))⁻¹] (by simp) hinputs)
    simpa only [List.prod_cons, List.prod_nil, mul_one, dualLogDerivative] using hout.2
  · intro g x hg hx
    have hleft : (rationalDualBasis e).equivFun (dualConstantHom g).coord ∈ denominatorGrid l := by
      apply (rationalDualBasis_grid_iff e l _).mpr
      change e.equivFun (dualBaseLinear (dualConstantLie g.coord)) ∈ _ ∧
        e.equivFun (dualTangentLinear (dualConstantLie g.coord)) ∈ _
      simpa only [dualBaseLinear_constant, dualTangentLinear_constant, map_zero] using And.intro hg hzero
    have hmiddle : (rationalDualBasis e).equivFun (dualTangentElement (hnil := hnil) x).coord ∈
        denominatorGrid l := by
      apply (rationalDualBasis_grid_iff e l _).mpr
      change e.equivFun (dualBaseLinear (dualInfinitesimal x)) ∈ _ ∧
        e.equivFun (dualTangentLinear (dualInfinitesimal x)) ∈ _
      simpa only [dualBaseLinear_infinitesimal, dualTangentLinear_infinitesimal, map_zero] using And.intro hzero hx
    have hright : (rationalDualBasis e).equivFun ((dualConstantHom g)⁻¹).coord ∈ denominatorGrid l := by
      simpa only [coord_inv, map_neg] using denominatorGrid_neg l hleft
    have hinputs : ∀ r ∈ [dualConstantHom g, dualTangentElement x, (dualConstantHom g)⁻¹],
        (rationalDualBasis e).equivFun r.coord ∈ denominatorGrid l := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hleft
      · exact hmiddle
      · exact hright
    have hout := (rationalDualBasis_grid_iff e m _).mp
      (hprod [dualConstantHom g, dualTangentElement x, (dualConstantHom g)⁻¹] (by simp) hinputs)
    simpa only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, dualAdjoint] using hout.2

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem real_dual_log_grid_of_rational (e : Basis ι ℚ L) (l m : ℕ) (hl : 0 < l)
    (hlog : ∀ z : DualGroup hnil,
      e.equivFun (dualBaseLinear z.coord) ∈ denominatorGrid l →
      e.equivFun (dualTangentLinear z.coord) ∈ denominatorGrid l →
      e.equivFun (dualLogDerivative z) ∈ denominatorGrid m)
    (z : DualGroup (realification_lowerCentralSeries_eq_bot hnil))
    (hb : (e.baseChange ℝ).equivFun (dualBaseLinear z.coord) ∈ realDenominatorGrid l)
    (ht : (e.baseChange ℝ).equivFun (dualTangentLinear z.coord) ∈ realDenominatorGrid l) :
    (e.baseChange ℝ).equivFun (dualLogDerivative z) ∈ realDenominatorGrid m := by
  obtain ⟨a, ha, hea⟩ := real_grid_exists_rationalLieInclusion e l hl _ hb
  obtain ⟨b, hb, heb⟩ := real_grid_exists_rationalLieInclusion e l hl _ ht
  let q : DualGroup hnil := ⟨dualConstantLie a + dualInfinitesimal b⟩
  have hqa : dualBaseLinear q.coord = a := by
    change dualBaseLinear (dualConstantLie a + dualInfinitesimal b) = a
    simp only [map_add, dualBaseLinear_constant, dualBaseLinear_infinitesimal, add_zero]
  have hqb : dualTangentLinear q.coord = b := by
    change dualTangentLinear (dualConstantLie a + dualInfinitesimal b) = b
    simp only [map_add, dualTangentLinear_constant, dualTangentLinear_infinitesimal, zero_add]
  have hq := hlog q (by rwa [hqa]) (by rwa [hqb])
  have he : rationalLieInclusion (dualLogDerivative q) = dualLogDerivative z := by
    apply dualLinearLift_logDerivative_eq (realification_lowerCentralSeries_eq_bot hnil)
      (⊤ : LieIdeal ℚ L) rationalLieInclusion rationalLieInclusion.toLinearMap
      (fun x y _ => rationalLieInclusion.map_lie x y) q (by trivial) z
    apply dual_ext
    · rw [dualLinearLift_base, hqa]
      exact hea
    · rw [dualLinearLift_tangent, hqb]
      exact heb
  change (fun i => (e.baseChange ℝ).repr (dualLogDerivative z) i) ∈ realDenominatorGrid m
  rw [← he]
  simp_rw [rationalLieInclusion_coordinates]
  exact (real_cast_mem_denominatorGrid_iff m _).mpr hq

theorem real_dual_adjoint_grid_of_rational (e : Basis ι ℚ L) (l m : ℕ) (hl : 0 < l)
    (had : ∀ (g : NilpotentLieBCHGroup L s hnil) (x : L),
      e.equivFun g.coord ∈ denominatorGrid l → e.equivFun x ∈ denominatorGrid l →
      e.equivFun (dualAdjoint g x) ∈ denominatorGrid m)
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))
    (x : ℝ ⊗[ℚ] L)
    (hg : (e.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid l)
    (hx : (e.baseChange ℝ).equivFun x ∈ realDenominatorGrid l) :
    (e.baseChange ℝ).equivFun (dualAdjoint g x) ∈ realDenominatorGrid m := by
  obtain ⟨a, ha, hea⟩ := real_grid_exists_rationalLieInclusion e l hl _ hg
  obtain ⟨b, hb, heb⟩ := real_grid_exists_rationalLieInclusion e l hl _ hx
  let q : NilpotentLieBCHGroup L s hnil := ⟨a⟩
  have hq := had q b ha hb
  have he : rationalLieInclusion (dualAdjoint q b) = dualAdjoint g x :=
    dualLinearLift_adjoint_eq (realification_lowerCentralSeries_eq_bot hnil)
      (⊤ : LieIdeal ℚ L) rationalLieInclusion rationalLieInclusion.toLinearMap
      (fun u v _ => rationalLieInclusion.map_lie u v) q b (by trivial) g x hea heb
  change (fun i => (e.baseChange ℝ).repr (dualAdjoint g x) i) ∈ realDenominatorGrid m
  rw [← he]
  simp_rw [rationalLieInclusion_coordinates]
  exact (real_cast_mem_denominatorGrid_iff m _).mpr hq

theorem exists_real_dual_operation_grid (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥),
      1 ≤ H → 0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        (∀ z : DualGroup (realification_lowerCentralSeries_eq_bot hnil),
          (e.baseChange ℝ).equivFun (dualBaseLinear z.coord) ∈ realDenominatorGrid l →
          (e.baseChange ℝ).equivFun (dualTangentLinear z.coord) ∈ realDenominatorGrid l →
          (e.baseChange ℝ).equivFun (dualLogDerivative z) ∈ realDenominatorGrid m) ∧
        (∀ (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))
          (x : ℝ ⊗[ℚ] L),
          (e.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid l →
          (e.baseChange ℝ).equivFun x ∈ realDenominatorGrid l →
          (e.baseChange ℝ).equivFun (dualAdjoint g x) ∈ realDenominatorGrid m) := by
  have hratExists := exists_rational_dual_operation_grid s
  obtain ⟨C, hC, hrat⟩ := hratExists
  refine ⟨C, hC, ?_⟩
  intro ι L _ _ _ e H p hnil hH hp hd hHp hc l hl hlp
  have hdata := hrat e H p hnil hH hp hd hHp hc l hl hlp
  obtain ⟨m, hm, hmp, hlm, hlog, had⟩ := hdata
  exact ⟨m, hm, hmp, hlm, real_dual_log_grid_of_rational e l m hl hlog,
    real_dual_adjoint_grid_of_rational e l m hl had⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RealAdaptedPolynomialGroup
noncomputable section
namespace OAI

section

namespace Erdos3

namespace VectorPolynomial

variable {σ R L M : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]

noncomputable def mapLie (f : L →ₗ⁅R⁆ M) :
    VectorPolynomial σ R L →ₗ⁅R⁆ VectorPolynomial σ R M where
  toLinearMap := map f.toLinearMap
  map_lie' {p q} :=
    (LieAlgebra.ExtendScalars.map (AlgHom.id R (MvPolynomial σ R)) f).map_lie p q

end VectorPolynomial

namespace NilpotentLieFiltration

open VectorPolynomial

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (f : L →ₗ⁅ℚ⁆ M) (hf : ∀ j, ∀ x ∈ F.layer j, f x ∈ G.layer j)
  (w : σ → ℕ)

noncomputable def filteredPolynomialMap :
    F.adaptedLieSubalgebra w →ₗ⁅ℚ⁆ G.adaptedLieSubalgebra w :=
  { ((VectorPolynomial.map f.toLinearMap).comp (F.adaptedLieSubalgebra w).incl.toLinearMap).codRestrict
      (G.adaptedLieSubalgebra w).toSubmodule (by
        intro p α
        change coefficients (VectorPolynomial.map f.toLinearMap p.val) α ∈ _
        rw [coefficients_map]
        exact hf _ _ (p.property α)) with
    map_lie' {p q} := by
      apply Subtype.ext
      exact (VectorPolynomial.mapLie f).map_lie p.val q.val }

@[simp] theorem filteredPolynomialMap_coe (p : F.adaptedLieSubalgebra w) :
    (F.filteredPolynomialMap G f hf w p : VectorPolynomial σ ℚ M) =
      VectorPolynomial.map f.toLinearMap p.val := rfl

theorem filteredPolynomialMap_mem_shiftedIdeal {p : F.adaptedLieSubalgebra w}
    (hp : p ∈ F.shiftedAdaptedIdeal w) :
    F.filteredPolynomialMap G f hf w p ∈ G.shiftedAdaptedIdeal w := by
  intro α
  change coefficients (VectorPolynomial.map f.toLinearMap p.val) α ∈ _
  rw [coefficients_map]
  exact hf _ _ (hp α)

noncomputable def filteredPolynomialSymbolMap : F.PolynomialSymbol w →ₗ⁅ℚ⁆ G.PolynomialSymbol w :=
  { toLinearMap := (F.shiftedAdaptedIdeal w).toSubmodule.liftQ
      ((G.polynomialSymbolMap w).toLinearMap.comp (F.filteredPolynomialMap G f hf w).toLinearMap) (by
        intro p hp
        exact (lieQuotientMap_eq_zero (G.shiftedAdaptedIdeal w) _).mpr
          (F.filteredPolynomialMap_mem_shiftedIdeal G f hf w hp))
    map_lie' {x y} := by
      obtain ⟨p, rfl⟩ := F.polynomialSymbolMap_surjective w x
      obtain ⟨q, rfl⟩ := F.polynomialSymbolMap_surjective w y
      change G.polynomialSymbolMap w (F.filteredPolynomialMap G f hf w ⁅p, q⁆) =
        ⁅G.polynomialSymbolMap w (F.filteredPolynomialMap G f hf w p),
          G.polynomialSymbolMap w (F.filteredPolynomialMap G f hf w q)⁆
      rw [LieHom.map_lie, LieHom.map_lie] }

@[simp] theorem filteredPolynomialSymbolMap_symbol (p : F.adaptedLieSubalgebra w) :
    F.filteredPolynomialSymbolMap G f hf w (F.polynomialSymbolMap w p) =
      G.polynomialSymbolMap w (F.filteredPolynomialMap G f hf w p) := rfl

noncomputable def associatedGradedMap : F.AssociatedGraded →ₗ⁅ℚ⁆ G.AssociatedGraded :=
  F.filteredPolynomialSymbolMap G f hf (fun _ : Unit => 1)

@[simp] theorem associatedGradedMap_piece (j : ℕ) (x : F.layer j) :
    F.associatedGradedMap G f hf (F.associatedGradedPieceMap j x) =
      G.associatedGradedPieceMap j ⟨f x, hf j x x.property⟩ := by
  change G.polynomialSymbolMap (fun _ : Unit => 1)
    (F.filteredPolynomialMap G f hf (fun _ : Unit => 1) (F.gradedMonomialLinear j x)) = _
  apply congrArg (G.polynomialSymbolMap (fun _ : Unit => 1))
  apply Subtype.ext
  exact VectorPolynomial.map_monomial f.toLinearMap (unitMonomial j) x

theorem associatedGradedMap_piece_eq_zero_iff (j : ℕ) (x : F.layer j) :
    F.associatedGradedMap G f hf (F.associatedGradedPieceMap j x) = 0 ↔
      f x ∈ G.layer (j + 1) := by
  rw [F.associatedGradedMap_piece, G.associatedGradedPieceMap_eq_zero_iff]

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (f : L →ₗ⁅ℚ⁆ M) (hf : ∀ j, ∀ x ∈ F.layer j, f x ∈ G.layer j)
  (w : σ → ℕ)

@[simp] theorem filteredPolynomialMap_coefficient (p : F.adaptedLieSubalgebra w)
    (α : σ →₀ ℕ) :
    coefficients (F.filteredPolynomialMap G f hf w p).val α = f (coefficients p.val α) :=
  coefficients_map f.toLinearMap p.val α

theorem filteredPolynomialMap_surjective
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, f x = y) :
    Function.Surjective (F.filteredPolynomialMap G f hf w) := by
  classical
  intro q
  let v (α : σ →₀ ℕ) : L := if coefficients q.val α = 0 then 0 else
    Classical.choose (hsurj (Finsupp.weight w α) (coefficients q.val α) (q.property α))
  have hv (α : σ →₀ ℕ) : f (v α) = coefficients q.val α := by
    dsimp only [v]
    split_ifs with hz
    · rw [map_zero, hz]
    · exact (Classical.choose_spec (hsurj _ _ (q.property α))).2
  have hmem (α : σ →₀ ℕ) : v α ∈ F.layer (Finsupp.weight w α) := by
    dsimp only [v]
    split_ifs
    · exact Submodule.zero_mem _
    · exact (Classical.choose_spec (hsurj _ _ (q.property α))).1
  let c : (σ →₀ ℕ) →₀ L := Finsupp.onFinset (coefficients q.val).support v (by
    intro α hα
    apply Finsupp.mem_support_iff.mpr
    intro hz
    exact hα (by simp only [v, hz, ite_true]))
  let p : F.adaptedLieSubalgebra w := ⟨coefficients.symm c, by
    intro α
    simpa only [LinearEquiv.apply_symm_apply, c, Finsupp.onFinset_apply] using hmem α⟩
  refine ⟨p, ?_⟩
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [F.filteredPolynomialMap_coefficient G f hf w]
  simpa only [p, LinearEquiv.apply_symm_apply, c, Finsupp.onFinset_apply] using hv α

theorem filteredPolynomialSymbolMap_surjective
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, f x = y) :
    Function.Surjective (F.filteredPolynomialSymbolMap G f hf w) := by
  intro y
  obtain ⟨q, rfl⟩ := G.polynomialSymbolMap_surjective w y
  obtain ⟨p, rfl⟩ := F.filteredPolynomialMap_surjective G f hf w hsurj q
  exact ⟨F.polynomialSymbolMap w p, rfl⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
  (w : σ → ℕ)

theorem filteredPolynomialMap_shiftedIdeal_surjective
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (q : G.adaptedLieSubalgebra w) (hq : q ∈ G.shiftedAdaptedIdeal w) :
    ∃ p ∈ F.shiftedAdaptedIdeal w, F.filteredPolynomialMap G φ hφ w p = q := by
  classical
  have hq' (a : σ →₀ ℕ) : coefficients q.val a ∈ G.layer (Finsupp.weight w a + 1) := hq a
  let v (a : σ →₀ ℕ) : L := if coefficients q.val a = 0 then 0 else
    Classical.choose (hsurj (Finsupp.weight w a + 1) (coefficients q.val a) (hq' a))
  have hv (a : σ →₀ ℕ) : φ (v a) = coefficients q.val a := by
    dsimp only [v]
    split_ifs with hz
    · rw [map_zero, hz]
    · exact (Classical.choose_spec (hsurj _ _ (hq' a))).2
  have hmem (a : σ →₀ ℕ) : v a ∈ F.layer (Finsupp.weight w a + 1) := by
    dsimp only [v]
    split_ifs
    · exact Submodule.zero_mem _
    · exact (Classical.choose_spec (hsurj _ _ (hq' a))).1
  let c : (σ →₀ ℕ) →₀ L := Finsupp.onFinset (coefficients q.val).support v (by
    intro a ha
    apply Finsupp.mem_support_iff.mpr
    intro hz
    exact ha (by simp only [v, hz, ite_true]))
  let p : F.adaptedLieSubalgebra w := ⟨coefficients.symm c, by
    intro a
    apply F.antitone (Nat.le_succ (Finsupp.weight w a))
    simpa only [LinearEquiv.apply_symm_apply, c, Finsupp.onFinset_apply] using hmem a⟩
  refine ⟨p, ?_, ?_⟩
  · intro a
    change coefficients p.val a ∈ F.layer (Finsupp.weight w a + 1)
    simpa only [p, LinearEquiv.apply_symm_apply, c, Finsupp.onFinset_apply] using hmem a
  · apply Subtype.ext
    apply coefficients.injective
    ext a
    rw [F.filteredPolynomialMap_coefficient G φ hφ w]
    simpa only [p, LinearEquiv.apply_symm_apply, c, Finsupp.onFinset_apply] using hv a

theorem exists_polynomial_lift_with_symbol
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (x : F.PolynomialSymbol w) (q : G.adaptedLieSubalgebra w)
    (hcompat : F.filteredPolynomialSymbolMap G φ hφ w x = G.polynomialSymbolMap w q) :
    ∃ p : F.adaptedLieSubalgebra w,
      F.polynomialSymbolMap w p = x ∧ F.filteredPolynomialMap G φ hφ w p = q := by
  obtain ⟨p₀, hp₀⟩ := F.polynomialSymbolMap_surjective w x
  let δ := F.filteredPolynomialMap G φ hφ w p₀ - q
  have hδ : δ ∈ G.shiftedAdaptedIdeal w := by
    apply (lieQuotientMap_eq_zero (G.shiftedAdaptedIdeal w) δ).mp
    change G.polynomialSymbolMap w (F.filteredPolynomialMap G φ hφ w p₀ - q) = 0
    rw [map_sub, ← F.filteredPolynomialSymbolMap_symbol G φ hφ w p₀,
      hp₀, hcompat, sub_self]
  obtain ⟨d, hd, hdmap⟩ := F.filteredPolynomialMap_shiftedIdeal_surjective G φ hφ w hsurj δ hδ
  refine ⟨p₀ - d, ?_, ?_⟩
  · have hdzero : F.polynomialSymbolMap w d = 0 :=
      (lieQuotientMap_eq_zero (F.shiftedAdaptedIdeal w) d).mpr hd
    rw [map_sub, hdzero, sub_zero, hp₀]
  · rw [map_sub, hdmap]
    change F.filteredPolynomialMap G φ hφ w p₀ -
      (F.filteredPolynomialMap G φ hφ w p₀ - q) = q
    abel

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (I : LieIdeal ℚ L)
    (hI : F.layer (t + 1) ≤ I.toSubmodule) {w : σ → ℕ}

theorem realQuotientPolynomialOrbit_surjective :
    Function.Surjective (F.realQuotientPolynomialOrbit I hI (w := w)) := by
  intro q
  let φ := realLieHomToRat (realificationLieHom (lieQuotientMap I))
  have hf : ∀ j, ∀ x ∈ F.realification.layer j,
      φ x ∈ (F.quotientLie I hI).realification.layer j := by
    intro j x hx
    exact F.realQuotientStep_mem_layer I hI hx
  have hsurj : ∀ j, ∀ y ∈ (F.quotientLie I hI).realification.layer j,
      ∃ x ∈ F.realification.layer j, φ x = y := by
    intro j y hy
    change y ∈ ((F.layer j).map (lieQuotientMap I).toLinearMap).baseChange ℝ at hy
    rw [realification_map] at hy
    exact hy
  obtain ⟨p, hp⟩ := F.realification.filteredPolynomialMap_surjective
    (F.quotientLie I hI).realification φ hf w hsurj
    ⟨q.log, ((F.quotientLie I hI).realification.mem_adaptedSubmodule w q.log).mpr q.adapted⟩
  let g : F.realification.PolynomialOrbit w :=
    polynomialOrbitOfLog p.val ((F.realification.mem_adaptedSubmodule w p.val).mp p.property)
  refine ⟨g, ?_⟩
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change VectorPolynomial.map φ.toLinearMap p.val = q.log
  exact congrArg Subtype.val hp

theorem realQuotientPolynomialOrbit_realEval
    (g : F.realification.PolynomialOrbit w) (z : σ → ℝ) :
    (F.quotientLie I hI).realification.polynomialOrbitRealEval w z
      (F.realQuotientPolynomialOrbit I hI g) =
      F.realQuotientStepHom I hI (F.realification.polynomialOrbitRealEval w z g) := by
  apply NilpotentLieBCHGroup.ext
  exact eval₂_map (realificationLieHom (lieQuotientMap I)).toLinearMap z g.log

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

noncomputable def realAdaptedPolynomialMap :
    (ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) →ₗ⁅ℚ⁆ VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) :=
  VectorPolynomial.realificationLieEquiv.toLieHom.comp
    (LieAlgebra.ExtendScalars.map (AlgHom.id ℚ ℝ) (F.adaptedLieSubalgebra w).incl)

@[simp] theorem realAdaptedPolynomialMap_coefficient_tmul
    (a : ℝ) (p : F.adaptedLieSubalgebra w) (α : σ →₀ ℕ) :
    coefficients (F.realAdaptedPolynomialMap w (a ⊗ₜ[ℚ] p)) α =
      a ⊗ₜ[ℚ] coefficients (p : VectorPolynomial σ ℚ L) α := by
  change coefficients (VectorPolynomial.realificationLieEquiv
    (a ⊗ₜ[ℚ] (p : VectorPolynomial σ ℚ L))) α = _
  have hc := coefficients_realificationLieEquiv_tmul a (p : VectorPolynomial σ ℚ L) α
  convert hc using 2

theorem realAdaptedPolynomialMap_adapted (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    F.realification.Adapted w (F.realAdaptedPolynomialMap w x) := by
  rw [F.realification.adapted_iff_coefficients]
  intro α
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    rw [F.realAdaptedPolynomialMap_coefficient_tmul]
    exact LieSubmodule.tmul_mem_baseChange_of_mem a (p.property α)
  | add x y hx hy =>
    rw [map_add, map_add, Finsupp.add_apply]
    exact Submodule.add_mem _ hx hy

noncomputable def realAdaptedPolynomialTensor :
    (ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) →ₗ⁅ℚ⁆ F.realification.adaptedLieSubalgebra w where
  toLinearMap := (F.realAdaptedPolynomialMap w).toLinearMap.codRestrict
    (F.realification.adaptedSubmodule w) (fun x =>
      (F.realification.mem_adaptedSubmodule w _).mpr (F.realAdaptedPolynomialMap_adapted w x))
  map_lie' {x y} := by
    apply Subtype.ext
    exact (F.realAdaptedPolynomialMap w).map_lie x y

@[simp] theorem realAdaptedPolynomialTensor_coe (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    (F.realAdaptedPolynomialTensor w x : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) =
      F.realAdaptedPolynomialMap w x := rfl

variable (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem realAdaptedPolynomialTensor_coordinates
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w)
    (z : {z : (σ →₀ ℕ) × ι // Finsupp.weight w z.1 ≤ ω z.2}) :
    (b.baseChange ℝ).repr (coefficients (F.realAdaptedPolynomialMap w x) z.val.1) z.val.2 =
      ((F.adaptedMonomialBasis b ω hlayers w).baseChange ℝ).repr x z := by
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    rw [F.realAdaptedPolynomialMap_coefficient_tmul, Basis.baseChange_repr_tmul,
      Basis.baseChange_repr_tmul, F.adaptedMonomialBasis_repr]
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy]

include b ω hlayers in
theorem realAdaptedPolynomialTensor_surjective :
    Function.Surjective (F.realAdaptedPolynomialTensor w) := by
  intro p
  let c := supportedCoordinates (b.baseChange ℝ)
    {z : (σ →₀ ℕ) × ι | Finsupp.weight w z.1 ≤ ω z.2}
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
  let x := ((F.adaptedMonomialBasis b ω hlayers w).baseChange ℝ).repr.symm c
  refine ⟨x, ?_⟩
  apply Subtype.ext
  apply coefficients.injective
  ext α
  apply (b.baseChange ℝ).repr.injective
  ext i
  by_cases h : Finsupp.weight w α ≤ ω i
  · have hc := F.realAdaptedPolynomialTensor_coordinates w b ω hlayers x ⟨(α, i), h⟩
    change (b.baseChange ℝ).repr (coefficients (F.realAdaptedPolynomialMap w x) α) i = _
    rw [hc]
    change (((F.adaptedMonomialBasis b ω hlayers w).baseChange ℝ).repr
      (((F.adaptedMonomialBasis b ω hlayers w).baseChange ℝ).repr.symm c)) ⟨(α, i), h⟩ = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  · have hleft := (F.real_mem_layer_iff_basis_coordinates b ω hlayers _ _).mp
      ((F.realification.adapted_iff_coefficients w _).mp
        (F.realAdaptedPolynomialMap_adapted w x) α) i h
    have hright := (F.real_mem_layer_iff_basis_coordinates b ω hlayers _ _).mp (p.property α) i h
    exact hleft.trans hright.symm

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem realAdaptedMonomialBasis_bracket_support (u v z : AdaptedBasisIndex w ω)
    (h : ((F.adaptedMonomialBasis b ω hlayers w).baseChange ℝ).repr
      ⁅(F.adaptedMonomialBasis b ω hlayers w).baseChange ℝ u,
        (F.adaptedMonomialBasis b ω hlayers w).baseChange ℝ v⁆ z ≠ 0) :
    u.val.1 + v.val.1 = z.val.1 := by
  classical
  by_contra hn
  apply h
  rw [realLieBasis_structure]
  change (((F.adaptedMonomialBasis b ω hlayers w).repr
    ⁅F.adaptedMonomialBasis b ω hlayers w u,
      F.adaptedMonomialBasis b ω hlayers w v⁆ z : ℚ) : ℝ) = 0
  simp only [F.adaptedMonomialBasis_bracket, hn, ite_false, Rat.cast_zero]

noncomputable def scaledRealAdaptedMonomialBasis (T : σ → ℝ) (hT : ∀ i, 0 < T i) :
    Basis (AdaptedBasisIndex w ω) ℝ (ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :=
  inverseScaledBasis ((F.adaptedMonomialBasis b ω hlayers w).baseChange ℝ)
    (fun z => monomialScale T z.val.1) (fun z => monomialScale_pos T hT z.val.1)

theorem scaledRealAdaptedMonomialBasis_repr (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) (z : AdaptedBasisIndex w ω) :
    (F.scaledRealAdaptedMonomialBasis b ω hlayers w T hT).repr x z =
      monomialScale T z.val.1 *
        ((F.adaptedMonomialBasis b ω hlayers w).baseChange ℝ).repr x z :=
  inverseScaledBasis_repr _ _ _ _ _

theorem scaledRealAdaptedMonomialBasis_structure (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (u v z : AdaptedBasisIndex w ω) :
    (F.scaledRealAdaptedMonomialBasis b ω hlayers w T hT).repr
      ⁅F.scaledRealAdaptedMonomialBasis b ω hlayers w T hT u,
        F.scaledRealAdaptedMonomialBasis b ω hlayers w T hT v⁆ z =
      (lieStructureConstants (F.adaptedMonomialBasis b ω hlayers w) u v z : ℝ) := by
  apply Eq.trans (inverseScaledBasis_bracket _ _ _ ?_ u v z)
  · exact realLieBasis_structure _ u v z
  · intro i j k h
    have he := F.realAdaptedMonomialBasis_bracket_support b ω hlayers w i j k h
    rw [← he, monomialScale_add]

theorem scaledRealAdaptedMonomialBasis_bound_iff (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) (z : AdaptedBasisIndex w ω) (M : ℝ) :
    |(F.scaledRealAdaptedMonomialBasis b ω hlayers w T hT).repr x z| ≤ M ↔
      |((F.adaptedMonomialBasis b ω hlayers w).baseChange ℝ).repr x z| ≤
        M / monomialScale T z.val.1 := by
  rw [F.scaledRealAdaptedMonomialBasis_repr, abs_mul,
    abs_of_pos (monomialScale_pos T hT z.val.1), le_div_iff₀ (monomialScale_pos T hT z.val.1)]
  rw [mul_comm]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j) (w : σ → ℕ)

theorem realFilteredPolynomialMap_polynomial
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    G.realAdaptedPolynomialMap w ((F.filteredPolynomialMap G φ hφ w).toLinearMap.baseChange ℝ x) =
      VectorPolynomial.map ((realificationLieHom φ).toLinearMap.restrictScalars ℚ)
        (F.realAdaptedPolynomialMap w x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r p =>
    apply coefficients.injective
    ext α
    rw [LinearMap.baseChange_tmul, G.realAdaptedPolynomialMap_coefficient_tmul,
      coefficients_map, F.realAdaptedPolynomialMap_coefficient_tmul]
    change r ⊗ₜ[ℚ] coefficients (F.filteredPolynomialMap G φ hφ w p).val α =
      r ⊗ₜ[ℚ] φ (coefficients p.val α)
    rw [F.filteredPolynomialMap_coefficient]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

abbrev RealAdaptedPolynomialGroup := (F.adaptedPolynomialFiltration w).realification.Group

noncomputable def realAdaptedPolynomialGroupHom :
    F.RealAdaptedPolynomialGroup w →* (F.realification.adaptedPolynomialFiltration w).Group :=
  NilpotentLieBCHGroup.map (F.realAdaptedPolynomialTensor w)

@[simp] theorem realAdaptedPolynomialGroupHom_log (g : F.RealAdaptedPolynomialGroup w) :
    ((F.realAdaptedPolynomialGroupHom w g).coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) =
      F.realAdaptedPolynomialMap w g.coord := rfl

variable (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

include b ω hlayers in
theorem realAdaptedPolynomialGroupHom_surjective : Function.Surjective (F.realAdaptedPolynomialGroupHom w) := by
  intro g
  obtain ⟨x, hx⟩ := F.realAdaptedPolynomialTensor_surjective w b ω hlayers g.coord
  exact ⟨⟨x⟩, NilpotentLieBCHGroup.ext hx⟩

noncomputable def realAdaptedPolynomialGroupLift (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.RealAdaptedPolynomialGroup w :=
  (F.realAdaptedPolynomialGroupHom_surjective w b ω hlayers g).choose

@[simp] theorem realAdaptedPolynomialGroupHom_lift
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.realAdaptedPolynomialGroupHom w (F.realAdaptedPolynomialGroupLift w b ω hlayers g) = g :=
  (F.realAdaptedPolynomialGroupHom_surjective w b ω hlayers g).choose_spec

theorem realAdaptedPolynomialGroupHom_coordinate (g : F.RealAdaptedPolynomialGroup w)
    (z : AdaptedBasisIndex w ω) :
    (b.baseChange ℝ).repr (coefficients
      ((F.realAdaptedPolynomialGroupHom w g).coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.val.1) z.val.2 =
      ((F.adaptedMonomialBasis b ω hlayers w).baseChange ℝ).repr g.coord z :=
  F.realAdaptedPolynomialTensor_coordinates w b ω hlayers g.coord z

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RealifiedSubgroupLattice
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def realificationSubgroupHom (K : LieSubalgebra ℚ L) :
    NilpotentLieBCHGroup (ℝ ⊗[ℚ] K) s
      (realification_lowerCentralSeries_eq_bot (lie_subalgebra_lowerCentralSeries_eq_bot hnil K)) →*
      realificationSubgroup (hnil := hnil) K :=
  (realificationMap (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K)
    (hM := hnil) K.incl).codRestrict _ (realificationMap_incl_mem (hnil := hnil) K)

theorem realificationSubgroupHom_injective (K : LieSubalgebra ℚ L) :
    Function.Injective (realificationSubgroupHom (hnil := hnil) K) := by
  intro x y hxy
  exact realificationMap_incl_injective K (congrArg Subtype.val hxy)

theorem realificationSubgroupHom_surjective (K : LieSubalgebra ℚ L) :
    Function.Surjective (realificationSubgroupHom (hnil := hnil) K) := by
  intro g
  have hg : g.1 ∈ (realificationMap
      (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) (hM := hnil) K.incl).range := by
    rw [realificationMap_incl_range]
    exact g.2
  obtain ⟨x, hx⟩ := hg
  exact ⟨x, Subtype.ext hx⟩

theorem realificationSubgroupHom_lattice_comap (K : LieSubalgebra ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) :
    ((Γ.map realificationHom).comap (realificationSubgroup (hnil := hnil) K).subtype).comap
      (realificationSubgroupHom (hnil := hnil) K) =
      (Γ.comap (map (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) K.incl)).map
        (realificationHom (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K)) :=
  realification_subgroup_comap_incl K Γ

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

omit [T2Space (ℝ ⊗[ℚ] L)] in
theorem continuous_realificationSubgroupHom (K : LieSubalgebra ℚ L)
    [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)] [FiniteDimensional ℚ K] :
    Continuous (realificationSubgroupHom (hnil := hnil) K) := by
  have hlinear : Continuous (realificationLieHom K.incl) :=
    (realificationLieHom K.incl).toLinearMap.continuous_of_finiteDimensional
  have hgroup : Continuous (realificationMap
      (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) (hM := hnil) K.incl) :=
    continuous_map_of_continuous (realLieHomToRat (realificationLieHom K.incl)) hlinear
  exact hgroup.subtype_mk _

omit [T2Space (ℝ ⊗[ℚ] L)] in
theorem compactSpace_realificationSubgroup_quotient {κ : Type*} [Fintype κ]
    (K : LieSubalgebra ℚ L) (b : Basis κ ℚ K)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (N : ℕ) (hN : 0 < N)
    (hinner : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b
      (Γ.comap (map (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) K.incl)))
    (houter : bchSubgroupCoordinates b
      (Γ.comap (map (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) K.incl)) ⊆ denominatorGrid N) :
    CompactSpace (realificationSubgroup (hnil := hnil) K ⧸
      (Γ.map realificationHom).comap (realificationSubgroup (hnil := hnil) K).subtype) := by
  let ΓK := Γ.comap (map (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) K.incl)
  obtain ⟨τ, hA, hS, hT, _, _, _, _, _⟩ := exists_realification_topology_of_grid b ΓK N hN houter
  let : TopologicalSpace (ℝ ⊗[ℚ] K) := τ
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := hA
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] K) := hS
  let : T2Space (ℝ ⊗[ℚ] K) := hT
  let : FiniteDimensional ℚ K := b.finiteDimensional_of_finite
  let Λ := (Γ.map realificationHom).comap (realificationSubgroup (hnil := hnil) K).subtype
  let : CompactSpace (_ ⧸ Λ.comap (realificationSubgroupHom (hnil := hnil) K)) := by
    change CompactSpace (_ ⧸ ((Γ.map realificationHom).comap
      (realificationSubgroup (hnil := hnil) K).subtype).comap (realificationSubgroupHom (hnil := hnil) K))
    rw [realificationSubgroupHom_lattice_comap]
    exact compactSpace_realification_quotient b ΓK N hN hinner
  exact compactSpace_quotient_of_surjective_hom Λ (realificationSubgroupHom K)
    (continuous_realificationSubgroupHom K) (realificationSubgroupHom_surjective K)

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ScaledPolynomialDualBounds
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

noncomputable def adaptedPolynomialConstantHom :
    (F.adaptedPolynomialFiltration w).Group →* F.Group :=
  NilpotentLieBCHGroup.map ((evalLie (0 : σ → ℚ)).comp (F.adaptedLieSubalgebra w).incl)

@[simp] theorem adaptedPolynomialConstantHom_coord
    (g : (F.adaptedPolynomialFiltration w).Group) :
    (F.adaptedPolynomialConstantHom w g).coord =
      coefficients (g.coord : VectorPolynomial σ ℚ L) 0 :=
  eval_zero_eq_coefficient _

theorem polynomial_factor_middle_constant
    (g e p r : (F.adaptedPolynomialFiltration w).Group) (h : e * p * r = g)
    (he : coefficients (e.coord : VectorPolynomial σ ℚ L) 0 = 0)
    (hr : coefficients (r.coord : VectorPolynomial σ ℚ L) 0 = 0) :
    coefficients (p.coord : VectorPolynomial σ ℚ L) 0 =
      coefficients (g.coord : VectorPolynomial σ ℚ L) 0 := by
  have he' : F.adaptedPolynomialConstantHom w e = 1 := by
    apply NilpotentLieBCHGroup.ext
    rw [F.adaptedPolynomialConstantHom_coord, NilpotentLieBCHGroup.coord_one, he]
  have hr' : F.adaptedPolynomialConstantHom w r = 1 := by
    apply NilpotentLieBCHGroup.ext
    rw [F.adaptedPolynomialConstantHom_coord, NilpotentLieBCHGroup.coord_one, hr]
  have h' := congrArg (F.adaptedPolynomialConstantHom w) h
  rw [map_mul, map_mul, he', hr', one_mul, mul_one] at h'
  have hc := congrArg NilpotentLieBCHGroup.coord h'
  simpa only [F.adaptedPolynomialConstantHom_coord] using hc

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

noncomputable def adaptedConstantLieHom : L →ₗ⁅ℚ⁆ F.adaptedLieSubalgebra w where
  toFun := F.adaptedConstant w
  map_add' a b := by
    apply Subtype.ext
    exact TensorProduct.tmul_add _ _ _
  map_smul' a b := by
    apply Subtype.ext
    exact TensorProduct.tmul_smul a _ _
  map_lie' {a b} := by
    apply Subtype.ext
    change monomial 0 ⁅a, b⁆ = ⁅monomial 0 a, monomial 0 b⁆
    rw [lie_monomial, zero_add]

noncomputable def adaptedConstantGroupHom : F.Group →* (F.adaptedPolynomialFiltration w).Group :=
  NilpotentLieBCHGroup.map (F.adaptedConstantLieHom w)

@[simp] theorem adaptedConstantGroupHom_log (g : F.Group) :
    ((F.adaptedConstantGroupHom w g).coord : VectorPolynomial σ ℚ L) = monomial 0 g.coord := rfl

@[simp] theorem adaptedPolynomialConstantHom_constant (g : F.Group) :
    F.adaptedPolynomialConstantHom w (F.adaptedConstantGroupHom w g) = g := by
  apply NilpotentLieBCHGroup.ext
  rw [F.adaptedPolynomialConstantHom_coord, F.adaptedConstantGroupHom_log,
    coefficients_monomial, Finsupp.single_eq_same]

@[simp] theorem polynomialSymbolHom_constant (g : F.Group) :
    F.polynomialSymbolHom w (F.adaptedConstantGroupHom w g) = 1 := by
  apply NilpotentLieBCHGroup.ext
  exact F.polynomialSymbolMap_constant w g.coord

theorem exists_constant_normalized_polynomial
    (g : (F.adaptedPolynomialFiltration w).Group) (r γ : F.Group)
    (hg : F.adaptedPolynomialConstantHom w g = r * γ) :
    ∃ q : (F.adaptedPolynomialFiltration w).Group,
      F.adaptedConstantGroupHom w r * q * F.adaptedConstantGroupHom w γ = g ∧
      coefficients (q.coord : VectorPolynomial σ ℚ L) 0 = 0 ∧
      F.polynomialSymbolHom w q = F.polynomialSymbolHom w g := by
  let c := F.adaptedConstantGroupHom w
  let q := c r⁻¹ * g * c γ⁻¹
  have hq : F.adaptedPolynomialConstantHom w q = 1 := by
    simp only [q, c, map_mul, F.adaptedPolynomialConstantHom_constant, hg]
    simp
  refine ⟨q, ?_, ?_, ?_⟩
  · simp [q, c, mul_assoc]
  · have hc := congrArg NilpotentLieBCHGroup.coord hq
    simpa only [F.adaptedPolynomialConstantHom_coord, NilpotentLieBCHGroup.coord_one] using hc
  · simp only [q, c, map_mul, F.polynomialSymbolHom_constant, one_mul, mul_one]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : σ → ℕ)

def PolynomialRationalGrid (l : ℕ) (g : (F.realification.adaptedPolynomialFiltration w).Group) : Prop :=
  (fun z : (σ →₀ ℕ) × ι => (b.baseChange ℝ).repr
    (coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈ realDenominatorGrid l

theorem polynomialRationalGrid_of_dvd {l m : ℕ} (hl : 0 < l) (hlm : l ∣ m)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialRationalGrid b w l g) : F.PolynomialRationalGrid b w m g :=
  realDenominatorGrid_subset_of_dvd hl hlm hg

theorem polynomialRationalGrid_constant (l : ℕ) (c : F.realification.Group)
    (hc : (fun i => (b.baseChange ℝ).repr c.coord i) ∈ realDenominatorGrid l) :
    F.PolynomialRationalGrid b w l (F.realification.adaptedConstantGroupHom w c) := by
  classical
  obtain ⟨a, ha⟩ := hc
  refine ⟨fun z => if z.1 = 0 then a z.2 else 0, ?_⟩
  funext z
  change ((if z.1 = 0 then a z.2 else 0 : ℤ) : ℝ) =
    (l : ℝ) * (b.baseChange ℝ).repr
      (coefficients ((F.realification.adaptedConstantGroupHom w c).coord :
        VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2
  rw [F.realification.adaptedConstantGroupHom_log, coefficients_monomial]
  by_cases h : z.1 = 0
  · simpa only [h, ite_true, Finsupp.single_eq_same, Pi.smul_apply, smul_eq_mul] using congrFun ha z.2
  · simp only [h, ite_false, Int.cast_zero, Finsupp.single_eq_of_ne h, map_zero,
      Finsupp.zero_apply, mul_zero]

theorem polynomialRationalGrid_groupHom_iff (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (l : ℕ) (g : F.RealAdaptedPolynomialGroup w) :
    F.PolynomialRationalGrid b w l (F.realAdaptedPolynomialGroupHom w g) ↔
      (fun z : AdaptedBasisIndex w ω =>
        ((F.adaptedMonomialBasis b ω hlayers w).baseChange ℝ).repr g.coord z) ∈ realDenominatorGrid l := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun z => a z.val, ?_⟩
    funext z
    have hz := congrFun ha z.val
    change (a z.val : ℝ) = (l : ℝ) * (b.baseChange ℝ).repr
      (coefficients ((F.realAdaptedPolynomialGroupHom w g).coord :
        VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.val.1) z.val.2 at hz
    rw [F.realAdaptedPolynomialGroupHom_coordinate w b ω hlayers g z] at hz
    exact hz
  · rintro ⟨a, ha⟩
    refine ⟨fun z => if h : Finsupp.weight w z.1 ≤ ω z.2 then a ⟨z, h⟩ else 0, ?_⟩
    funext z
    change ((if h : Finsupp.weight w z.1 ≤ ω z.2 then a ⟨z, h⟩ else 0 : ℤ) : ℝ) =
      (l : ℝ) * (b.baseChange ℝ).repr (coefficients
        ((F.realAdaptedPolynomialGroupHom w g).coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2
    by_cases h : Finsupp.weight w z.1 ≤ ω z.2
    · rw [dite_eq_left h, F.realAdaptedPolynomialGroupHom_coordinate w b ω hlayers g ⟨z, h⟩]
      exact congrFun ha ⟨z, h⟩
    · have hz := (F.real_mem_layer_iff_basis_coordinates b ω hlayers _ _).mp
        ((F.realAdaptedPolynomialGroupHom w g).coord.property z.1) z.2 h
      rw [dite_eq_right h, Int.cast_zero, hz, mul_zero]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : σ → ℕ)

def PolynomialSlowBound (T : σ → ℝ) (M : ℝ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group) : Prop :=
  ∀ α i, |(b.baseChange ℝ).repr
    (coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤ M / monomialScale T α

theorem polynomialSlowBound_inv_iff (T : σ → ℝ) (M : ℝ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.PolynomialSlowBound b w T M g⁻¹ ↔ F.PolynomialSlowBound b w T M g := by
  change (∀ α i, |(b.baseChange ℝ).repr
    (coefficients (-(g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))) α) i| ≤ M / monomialScale T α) ↔ _
  simp only [map_neg, Finsupp.neg_apply, abs_neg, PolynomialSlowBound]

theorem polynomialSlowBound_mono (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M N : ℝ} (hMN : M ≤ N) (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialSlowBound b w T M g) : F.PolynomialSlowBound b w T N g := by
  intro α i
  exact (hg α i).trans (div_le_div_of_nonneg_right hMN (monomialScale_pos T hT α).le)

theorem polynomialSlowBound_constant (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M : ℝ} (hM : 0 ≤ M) (c : F.realification.Group)
    (hc : ∀ i, |(b.baseChange ℝ).repr c.coord i| ≤ M) :
    F.PolynomialSlowBound b w T M (F.realification.adaptedConstantGroupHom w c) := by
  classical
  intro α i
  rw [F.realification.adaptedConstantGroupHom_log, coefficients_monomial]
  by_cases hα : α = 0
  · subst α
    simpa only [Finsupp.single_eq_same, monomialScale_zero, div_one] using hc i
  · rw [Finsupp.single_eq_of_ne hα, map_zero, Finsupp.zero_apply, abs_zero]
    exact div_nonneg hM (monomialScale_pos T hT α).le

theorem polynomialSlowBound_groupHom_iff (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (g : F.RealAdaptedPolynomialGroup w) :
    F.PolynomialSlowBound b w T M (F.realAdaptedPolynomialGroupHom w g) ↔
      ∀ z : AdaptedBasisIndex w ω,
        |((F.adaptedMonomialBasis b ω hlayers w).baseChange ℝ).repr g.coord z| ≤
          M / monomialScale T z.val.1 := by
  constructor
  · intro hg z
    rw [← F.realAdaptedPolynomialGroupHom_coordinate w b ω hlayers g z]
    exact hg z.val.1 z.val.2
  · intro hg α i
    by_cases h : Finsupp.weight w α ≤ ω i
    · rw [F.realAdaptedPolynomialGroupHom_coordinate w b ω hlayers g ⟨(α, i), h⟩]
      exact hg ⟨(α, i), h⟩
    · have hz := (F.real_mem_layer_iff_basis_coordinates b ω hlayers _ _).mp
        ((F.realAdaptedPolynomialGroupHom w g).coord.property α) i h
      rw [hz, abs_zero]
      exact div_nonneg hM (monomialScale_pos T hT α).le

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

theorem realAdapted_factor_middle_constant
    (g a b c : F.RealAdaptedPolynomialGroup w) (h : a * b * c = g)
    (ha : coefficients (F.realAdaptedPolynomialMap w a.coord) 0 = 0)
    (hc : coefficients (F.realAdaptedPolynomialMap w c.coord) 0 = 0) :
    coefficients (F.realAdaptedPolynomialMap w b.coord) 0 =
      coefficients (F.realAdaptedPolynomialMap w g.coord) 0 := by
  have hp : F.realAdaptedPolynomialGroupHom w a * F.realAdaptedPolynomialGroupHom w b *
      F.realAdaptedPolynomialGroupHom w c = F.realAdaptedPolynomialGroupHom w g := by
    rw [← map_mul, ← map_mul, h]
  exact F.realification.polynomial_factor_middle_constant w
    (F.realAdaptedPolynomialGroupHom w g) (F.realAdaptedPolynomialGroupHom w a)
    (F.realAdaptedPolynomialGroupHom w b) (F.realAdaptedPolynomialGroupHom w c) hp ha hc

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

theorem exists_polynomial_rational_product_bound (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ rs : List ((F.realification.adaptedPolynomialFiltration w).Group), rs.length ≤ k →
        (∀ r ∈ rs, F.PolynomialRationalGrid b w l r) → F.PolynomialRationalGrid b w m rs.prod := by
  obtain ⟨K, _, hK⟩ := exists_real_bch_rational_product_bound s k
  let R : Polynomial ℕ := ((Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2) + Polynomial.C K) ^ K
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hlayers w hw H p hH hp hι hσ hHp hb l hl hlp
  let : Fintype (AdaptedBasisIndex w ω) :=
    adaptedBasisIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hlayers)
  let B := F.adaptedMonomialBasis b ω hlayers w
  let q : ℝ := (p + (s + 2)) ^ (s + 2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    apply (show p ≤ p + (s + 2 : ℝ) from le_add_of_nonneg_right (by positivity)).trans
    simpa only [pow_one] using pow_le_pow_right₀
      (show (1 : ℝ) ≤ p + (s + 2) by have := Nat.cast_nonneg (α := ℝ) s; linarith)
      (show 1 ≤ s + 2 by omega)
  have hdim : (Fintype.card (AdaptedBasisIndex w ω) : ℝ) ≤ q :=
    (Nat.cast_le.mpr (adaptedBasisIndex_card_le w ω s hw
      (F.adaptedBasis_weight_le_step b ω hlayers))).trans
        (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ)
  obtain ⟨m, hm, hmp, hlm, hprod⟩ := hK B H q (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot
    hq hdim (hHp.trans (Real.exp_le_exp.mpr hpq))
    (F.adaptedMonomialBasis_bracket_height b ω hlayers w hH hb) l hl (hlp.trans (Real.exp_le_exp.mpr hpq))
  have hpoly : (q + K) ^ K ≤ (p + C) ^ C := by
    simpa [R, q, Polynomial.eval₂_pow] using hbound p hp
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hpoly), hlm, ?_⟩
  intro rs hlen hrs
  let ys := rs.map (F.realAdaptedPolynomialGroupLift w b ω hlayers)
  have hys : ys.map (F.realAdaptedPolynomialGroupHom w) = rs := by
    simp only [ys, List.map_map, Function.comp_def, F.realAdaptedPolynomialGroupHom_lift]
    simp
  have hinput : ∀ r ∈ ys, (B.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid l := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    apply (F.polynomialRationalGrid_groupHom_iff b w ω hlayers l _).mp
    rw [F.realAdaptedPolynomialGroupHom_lift]
    exact hrs u hu
  have hout := (F.polynomialRationalGrid_groupHom_iff b w ω hlayers m ys.prod).mpr
    (hprod ys (by simpa only [ys, List.length_map] using hlen) hinput)
  rwa [map_list_prod, hys] at hout

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem linearPolynomial_adapted (a : σ → L) :
    linearPolynomial (R := ℚ) a ∈ F.adaptedLieSubalgebra (fun _ => 1) := by
  intro α
  by_cases h : ∃ i, Finsupp.single i 1 = α
  · obtain ⟨i, rfl⟩ := h
    rw [coefficients_linearPolynomial_single]
    simp only [Finsupp.weight_single, one_smul, F.one_eq_top, Submodule.mem_top]
  · rw [coefficients_linearPolynomial_of_ne a α (by simpa only [not_exists] using h)]
    exact Submodule.zero_mem _

noncomputable def linearPolynomialGroup (a : σ → L) :
    (F.adaptedPolynomialFiltration (fun _ : σ => 1)).Group :=
  ⟨⟨linearPolynomial a, F.linearPolynomial_adapted a⟩⟩

@[simp] theorem linearPolynomialGroup_log (a : σ → L) :
    ((F.linearPolynomialGroup a).coord : VectorPolynomial σ ℚ L) = linearPolynomial a := rfl

theorem stepOne_lie_eq_zero (F : NilpotentLieFiltration L 1) (a b : L) : ⁅a, b⁆ = 0 := by
  have ha : a ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
  have hb : b ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
  have h := F.lie_mem ha hb
  simpa only [F.terminal, Submodule.mem_bot] using h

theorem stepOne_coord_mul (F : NilpotentLieFiltration L 1) (a b : F.Group) :
    (a * b).coord = a.coord + b.coord :=
  lieBCH_eq_add_of_lie_eq_zero F.lowerCentralSeries_eq_bot (F.stepOne_lie_eq_zero a.coord b.coord)

theorem polynomialSlowBound_linear (b : Basis ι ℚ L)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (a : σ → ℝ ⊗[ℚ] L) (ha : ∀ i j, |(b.baseChange ℝ).repr (a i) j| ≤ M / T i) :
    F.PolynomialSlowBound b (fun _ => 1) T M (F.realification.linearPolynomialGroup a) := by
  classical
  intro α j
  rw [F.realification.linearPolynomialGroup_log]
  by_cases h : ∃ i, Finsupp.single i 1 = α
  · obtain ⟨i, rfl⟩ := h
    rw [coefficients_linearPolynomial_single]
    simpa [monomialScale] using ha i j
  · rw [coefficients_linearPolynomial_of_ne a α (by simpa only [not_exists] using h),
      map_zero, Finsupp.zero_apply, abs_zero]
    exact div_nonneg hM (monomialScale_pos T hT α).le

theorem polynomialRationalGrid_linear (b : Basis ι ℚ L) (m : ℕ) (a : σ → ℝ ⊗[ℚ] L)
    (ha : (fun z : σ × ι => (b.baseChange ℝ).repr (a z.1) z.2) ∈ realDenominatorGrid m) :
    F.PolynomialRationalGrid b (fun _ => 1) m (F.realification.linearPolynomialGroup a) := by
  classical
  obtain ⟨n, hn⟩ := ha
  refine ⟨fun z => if h : ∃ i, Finsupp.single i 1 = z.1 then n (h.choose, z.2) else 0, ?_⟩
  funext z
  change ((if h : ∃ i, Finsupp.single i 1 = z.1 then n (h.choose, z.2) else 0 : ℤ) : ℝ) =
    (m : ℝ) * (b.baseChange ℝ).repr
      (coefficients ((F.realification.linearPolynomialGroup a).coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2
  rw [F.realification.linearPolynomialGroup_log]
  by_cases h : ∃ i, Finsupp.single i 1 = z.1
  · rw [dite_eq_left h]
    have hc := coefficients_linearPolynomial_single (R := ℚ) a h.choose
    rw [h.choose_spec] at hc
    rw [hc]
    exact congrFun hn (h.choose, z.2)
  · rw [dite_eq_right h, Int.cast_zero,
      coefficients_linearPolynomial_of_ne a z.1 (by simpa only [not_exists] using h),
      map_zero, Finsupp.zero_apply, mul_zero]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

theorem exists_polynomial_slow_product_bound (s a k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (_hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ T : σ → ℝ, (∀ i, 0 < T i) →
      ∀ rs : List ((F.realification.adaptedPolynomialFiltration w).Group), rs.length ≤ k →
      (∀ r ∈ rs, F.PolynomialSlowBound b w T (Real.exp ((p + 2) ^ a)) r) →
      F.PolynomialSlowBound b w T (Real.exp ((p + C) ^ C)) rs.prod := by
  obtain ⟨K, _, hK⟩ := exists_bch_fixed_product_exp_bound s a k
  let R : Polynomial ℕ := ((Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2) + Polynomial.C K) ^ K
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hlayers w hw H p hH hp hι hσ hHp hb T hT rs hlen hrs
  let : Fintype (AdaptedBasisIndex w ω) :=
    adaptedBasisIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hlayers)
  let B := F.adaptedMonomialBasis b ω hlayers w
  let E := F.scaledRealAdaptedMonomialBasis b ω hlayers w T hT
  let q : ℝ := (p + (s + 2)) ^ (s + 2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    apply (show p ≤ p + (s + 2 : ℝ) from le_add_of_nonneg_right (by positivity)).trans
    simpa only [pow_one] using pow_le_pow_right₀
      (show (1 : ℝ) ≤ p + (s + 2) by have := Nat.cast_nonneg (α := ℝ) s; linarith)
      (show 1 ≤ s + 2 by omega)
  have hdim : (Fintype.card (AdaptedBasisIndex w ω) : ℝ) ≤ q :=
    (Nat.cast_le.mpr (adaptedBasisIndex_card_le w ω s hw
      (F.adaptedBasis_weight_le_step b ω hlayers))).trans
        (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ)
  have hstruct : ∀ i j z, algebraMap ℚ ℝ (lieStructureConstants B i j z) = E.repr ⁅E i, E j⁆ z :=
    fun i j z => (F.scaledRealAdaptedMonomialBasis_structure b ω hlayers w T hT i j z).symm
  have hheight : ∀ i j z, RationalHeightLE (lieStructureConstants B i j z) H :=
    F.adaptedMonomialBasis_bracket_height b ω hlayers w hH hb
  let ys := rs.map (F.realAdaptedPolynomialGroupLift w b ω hlayers)
  have hys : ys.map (F.realAdaptedPolynomialGroupHom w) = rs := by
    simp only [ys, List.map_map, Function.comp_def, F.realAdaptedPolynomialGroupHom_lift]
    simp
  have hinput : ∀ r ∈ ys, ∀ z, |E.repr r.coord z| ≤ Real.exp ((q + 2) ^ a) := by
    intro r hr z
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    have hslow : F.PolynomialSlowBound b w T (Real.exp ((p + 2) ^ a))
        (F.realAdaptedPolynomialGroupHom w (F.realAdaptedPolynomialGroupLift w b ω hlayers u)) := by
      rw [F.realAdaptedPolynomialGroupHom_lift]
      exact hrs u hu
    have hz := (F.polynomialSlowBound_groupHom_iff b w ω hlayers T hT (Real.exp_nonneg _) _).mp hslow z
    have hscaled := (F.scaledRealAdaptedMonomialBasis_bound_iff b ω hlayers w T hT _ z _).mpr hz
    exact hscaled.trans (Real.exp_le_exp.mpr
      (pow_le_pow_left₀ (by positivity) (add_le_add hpq (le_refl 2)) a))
  have hpoly : (q + K) ^ K ≤ (p + C) ^ C := by
    simpa [R, q, Polynomial.eval₂_pow] using hbound p hp
  have hout : F.PolynomialSlowBound b w T (Real.exp ((p + C) ^ C))
      (F.realAdaptedPolynomialGroupHom w ys.prod) := by
    apply (F.polynomialSlowBound_groupHom_iff b w ω hlayers T hT (Real.exp_nonneg _) _).mpr
    intro z
    apply (F.scaledRealAdaptedMonomialBasis_bound_iff b ω hlayers w T hT _ z _).mp
    exact (hK E (lieStructureConstants B) H q
      (F.adaptedPolynomialFiltration w).realification.lowerCentralSeries_eq_bot ys hstruct hq hdim
      (by simpa only [ys, List.length_map] using hlen) (hHp.trans (Real.exp_le_exp.mpr hpq))
      hheight hinput z).trans (Real.exp_le_exp.mpr hpoly)
  rwa [map_list_prod, hys] at hout

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} (F : NilpotentLieFiltration L s)

noncomputable def affinePolynomialOrbit (b : L) (a : σ → L) :
    F.PolynomialOrbit (fun _ : σ => 1) :=
  polynomialOrbitOfLog (monomial 0 b + linearPolynomial a) (by
    apply (F.mem_adaptedSubmodule _ _).mp
    exact (F.adaptedSubmodule _).add_mem
      ((F.mem_adaptedSubmodule _ _).mpr (F.adapted_constant _ b))
      (F.linearPolynomial_adapted a))

@[simp] theorem affinePolynomialOrbit_log (b : L) (a : σ → L) :
    (F.affinePolynomialOrbit b a).log = monomial 0 b + linearPolynomial a := rfl

variable [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]

theorem affinePolynomialOrbit_real_coord (b : L) (a : σ → L) (x : σ → ℝ) :
    (F.polynomialOrbitRealEval (fun _ => 1) x (F.affinePolynomialOrbit b a)).coord =
      b + ∑ j, x j • a j := by
  rw [polynomialOrbitRealEval_coord, affinePolynomialOrbit_log, map_add,
    eval₂_monomial, Finsupp.prod_zero_index, one_smul, eval₂_linearPolynomial]

theorem affinePolynomialOrbit_integer_coord (b : L) (a : σ → L) (x : σ → ℤ) :
    (F.polynomialOrbitEval (fun _ => 1) x (F.affinePolynomialOrbit b a)).coord =
      b + ∑ j, (x j : ℝ) • a j := by
  rw [← F.polynomialOrbitRealEval_integer]
  exact F.affinePolynomialOrbit_real_coord b a _

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

def RealAdaptedCoefficientBound (T : σ → ℝ) (M : ℝ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) : Prop :=
  ∀ z : AdaptedBasisIndex w ω,
    |((F.adaptedMonomialBasis b ω hF w).baseChange ℝ).repr x z| ≤ M / monomialScale T z.val.1

theorem realAdaptedCoefficientBound_mono (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M N : ℝ} (hMN : M ≤ N) (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w)
    (hx : F.RealAdaptedCoefficientBound b ω hF w T M x) :
    F.RealAdaptedCoefficientBound b ω hF w T N x := by
  intro z
  exact (hx z).trans (div_le_div_of_nonneg_right hMN (monomialScale_pos T hT z.val.1).le)

theorem realAdaptedCoefficientBound_scaled_iff (T : σ → ℝ) (hT : ∀ i, 0 < T i) (M : ℝ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    F.RealAdaptedCoefficientBound b ω hF w T M x ↔
      ∀ z, |(F.scaledRealAdaptedMonomialBasis b ω hF w T hT).repr x z| ≤ M := by
  simp only [RealAdaptedCoefficientBound, F.scaledRealAdaptedMonomialBasis_bound_iff]

theorem realAdaptedCoefficientBound_polynomial_iff (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M : ℝ} (hM : 0 ≤ M) (g : F.RealAdaptedPolynomialGroup w) :
    F.RealAdaptedCoefficientBound b ω hF w T M g.coord ↔
      F.PolynomialSlowBound b w T M (F.realAdaptedPolynomialGroupHom w g) :=
  (F.polynomialSlowBound_groupHom_iff b w ω hF T hT hM g).symm

theorem exists_scaled_polynomial_dual_bound (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
      (∀ z : DualGroup (F.adaptedPolynomialFiltration w).realification.lowerCentralSeries_eq_bot,
        F.RealAdaptedCoefficientBound b ω hF w T (Real.exp ((p + 2) ^ a)) (dualBaseLinear z.coord) →
        F.RealAdaptedCoefficientBound b ω hF w T (Real.exp ((p + 2) ^ a)) (dualTangentLinear z.coord) →
        F.RealAdaptedCoefficientBound b ω hF w T (Real.exp ((p + C) ^ C)) (dualLogDerivative z)) ∧
      (∀ (g : F.RealAdaptedPolynomialGroup w) (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w),
        F.RealAdaptedCoefficientBound b ω hF w T (Real.exp ((p + 2) ^ a)) g.coord →
        F.RealAdaptedCoefficientBound b ω hF w T (Real.exp ((p + 2) ^ a)) x →
        F.RealAdaptedCoefficientBound b ω hF w T (Real.exp ((p + C) ^ C)) (dualAdjoint g x)) := by
  have hdualExists := exists_dual_coordinate_operation_bound s a
  obtain ⟨D, _, hdual⟩ := hdualExists
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2)
  let B : Polynomial ℕ := (Q + Polynomial.C D) ^ D
  have hboundExists := exists_natPolynomial_eval_budget B
  obtain ⟨C, hC, hbound⟩ := hboundExists
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF w hw H p hH hp hι hσ hHp hc T hT
  let : Fintype (AdaptedBasisIndex w ω) :=
    adaptedBasisIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hF)
  let q := (p + (s + 2)) ^ (s + 2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    apply (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ (s + 2))).trans
    simpa only [pow_one] using pow_le_pow_right₀
      (show (1 : ℝ) ≤ p + (s + 2) by have := Nat.cast_nonneg (α := ℝ) s; linarith)
      (show 1 ≤ s + 2 by omega)
  have hdim : (Fintype.card (AdaptedBasisIndex w ω) : ℝ) ≤ q :=
    (Nat.cast_le.mpr (adaptedBasisIndex_card_le w ω s hw
      (F.adaptedBasis_weight_le_step b ω hF))).trans
        (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ)
  have hfinal : (q + D) ^ D ≤ (p + C) ^ C := by
    simpa [B, Q, q, Polynomial.eval₂_pow] using hbound p hp
  have hinput : Real.exp ((p + 2) ^ a) ≤ Real.exp ((q + 2) ^ a) :=
    Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (add_le_add hpq (le_refl (2 : ℝ))) a)
  let E := F.scaledRealAdaptedMonomialBasis b ω hF w T hT
  have hoperations := hdual E (lieStructureConstants (F.adaptedMonomialBasis b ω hF w)) H q
    (F.adaptedPolynomialFiltration w).realification.lowerCentralSeries_eq_bot
    (fun i j k => (F.scaledRealAdaptedMonomialBasis_structure b ω hF w T hT i j k).symm)
    hH hq hdim (hHp.trans (Real.exp_le_exp.mpr hpq))
    (F.adaptedMonomialBasis_bracket_height b ω hF w hH hc)
  have hin (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w)
      (hx : F.RealAdaptedCoefficientBound b ω hF w T (Real.exp ((p + 2) ^ a)) x) :
      ∀ z, |E.repr x z| ≤ Real.exp ((q + 2) ^ a) :=
    fun z => ((F.realAdaptedCoefficientBound_scaled_iff b ω hF w T hT _ x).mp hx z).trans hinput
  have hout (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w)
      (hx : ∀ z, |E.repr x z| ≤ Real.exp ((q + D) ^ D)) :
      F.RealAdaptedCoefficientBound b ω hF w T (Real.exp ((p + C) ^ C)) x := by
    apply (F.realAdaptedCoefficientBound_scaled_iff b ω hF w T hT _ x).mpr
    exact fun z => (hx z).trans (Real.exp_le_exp.mpr hfinal)
  constructor
  · intro z hb ht
    exact hout _ (hoperations.1 z (hin _ hb) (hin _ ht))
  · intro g x hg hx
    exact hout _ (hoperations.2 g x (hin _ hg) (hin _ hx))

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RationalRealSubgroup
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem realificationSubgroup_closed (e : Basis ι ℚ L) (K : LieSubalgebra ℚ L) :
    IsClosed (realificationSubgroup (hnil := hnil) K : Set
      (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))) := by
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (e.baseChange ℝ).finiteDimensional_of_finite
  exact realLieSubgroup_closed (realificationLieSubalgebra K)

omit [Fintype ι] [T2Space (ℝ ⊗[ℚ] L)] in
theorem realificationSubgroup_connected_simplyConnected (K : LieSubalgebra ℚ L) :
    ConnectedSpace (realificationSubgroup (hnil := hnil) K) ∧
      SimplyConnectedSpace (realificationSubgroup (hnil := hnil) K) :=
  realLieSubgroup_connected_simplyConnected (realificationLieSubalgebra K)

theorem realificationSubgroup_lattice_closed_discrete (e : Basis ι ℚ L) (K : LieSubalgebra ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    let Λ := (Γ.map realificationHom).comap (realificationSubgroup (hnil := hnil) K).subtype
    IsClosed (Λ : Set (realificationSubgroup (hnil := hnil) K)) ∧
      IsDiscrete (Λ : Set (realificationSubgroup (hnil := hnil) K)) := by
  have hΓ := realification_subgroup_closed_discrete e Γ l hl houter
  exact ⟨hΓ.1.preimage continuous_subtype_val,
    hΓ.2.preimage continuous_subtype_val.continuousOn Subtype.val_injective⟩

omit [T2Space (ℝ ⊗[ℚ] L)] in
theorem realificationSubgroup_lattice_cocompact (e : Basis ι ℚ L) (K : LieSubalgebra ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    CompactSpace (realificationSubgroup (hnil := hnil) K ⧸
      (Γ.map realificationHom).comap (realificationSubgroup (hnil := hnil) K).subtype) := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  let b := Module.finBasis ℚ K
  obtain ⟨N, hN, hin, hout⟩ := exists_bchSubgroup_comap_grid
    (hM := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) b e K.incl
    (fun _ _ h => Subtype.ext h) Γ l hl hinner houter
  exact compactSpace_realificationSubgroup_quotient K b Γ N hN hin hout

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PolarizedCoefficientPermutation
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

def polynomialOrbitOfLog (p : VectorPolynomial σ ℚ L) (hp : F.Adapted p) : F.PolynomialOrbit :=
  ⟨⟨p⟩, hp⟩

@[simp] theorem polynomialOrbitOfLog_eval (p : VectorPolynomial σ ℚ L) (hp : F.Adapted p)
    (x : σ → ℤ) :
    (F.polynomialOrbitEval x (F.polynomialOrbitOfLog p hp)).coord = eval (fun i => (x i : ℚ)) p := rfl

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def constantMultidegreeOrbit (a : F.Group) : F.PolynomialOrbit :=
  ⟨⟨monomial 0 a.coord⟩, F.monomial_mem_adaptedSubmodule 0 (by
    change a.coord ∈ F.layer 0
    rw [F.zero_eq_top]
    trivial)⟩

theorem constantMultidegreeOrbit_eval (a : F.Group) (x : σ → ℤ) :
    F.polynomialOrbitEval x (F.constantMultidegreeOrbit a) = a := by
  apply NilpotentLieBCHGroup.ext
  change eval (fun i => (x i : ℚ)) (monomial 0 a.coord) = a.coord
  rw [eval_monomial, Finsupp.prod_zero_index, one_smul]

noncomputable def normalizeMultidegreeOrbit (p : F.PolynomialOrbit) (a b : F.Group) :
    F.PolynomialOrbit := F.constantMultidegreeOrbit a⁻¹ * p * F.constantMultidegreeOrbit b⁻¹

theorem normalizeMultidegreeOrbit_eval (p : F.PolynomialOrbit) (a b : F.Group) (x : σ → ℤ) :
    F.polynomialOrbitEval x (F.normalizeMultidegreeOrbit p a b) =
      a⁻¹ * F.polynomialOrbitEval x p * b⁻¹ := by
  simp only [normalizeMultidegreeOrbit, map_mul, F.constantMultidegreeOrbit_eval]

theorem normalizeMultidegreeOrbit_zero (p : F.PolynomialOrbit) (a b : F.Group)
    (h : F.polynomialOrbitEval 0 p = a * b) :
    F.polynomialOrbitEval 0 (F.normalizeMultidegreeOrbit p a b) = 1 := by
  rw [F.normalizeMultidegreeOrbit_eval, h]
  simp

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem adapted_rationalDilation (r : ℚ) (p : VectorPolynomial σ ℚ L)
    (hp : F.Adapted p) : F.Adapted (weightedDilation (fun _ : σ => 1) r p) := by
  intro a
  rw [coefficients_weightedDilation]
  exact (F.layer _).smul_mem _ (hp a)

noncomputable def rationalDilationOrbit (r : ℚ) (p : F.PolynomialOrbit) : F.PolynomialOrbit :=
  F.polynomialOrbitOfLog (weightedDilation (fun _ : σ => 1) r (p.log F))
    (F.adapted_rationalDilation r _ (p.adapted F))

theorem rationalDilationOrbit_eval (r : ℚ) (p : F.PolynomialOrbit) (x : σ → ℤ) :
    (F.polynomialOrbitEval x (F.rationalDilationOrbit r p)).coord =
      eval (fun i => r * (x i : ℚ)) (p.log F) := by
  change eval (fun i => (x i : ℚ)) (weightedDilation (fun _ : σ => 1) r (p.log F)) = _
  rw [eval_weightedDilation]
  simp only [pow_one]

theorem rationalDilationOrbit_rescaled (r : ℚ) (q : ℤ) (hr : r * (q : ℚ) = 1)
    (p : F.PolynomialOrbit) (x : σ → ℤ) :
    F.polynomialOrbitEval (fun i => q * x i) (F.rationalDilationOrbit r p) =
      F.polynomialOrbitEval x p := by
  apply NilpotentLieBCHGroup.ext
  rw [F.rationalDilationOrbit_eval, F.polynomialOrbitEval_coord]
  simp only [Int.cast_mul, ← mul_assoc, hr, one_mul]

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem strictUpperLayer_zero : F.strictUpperLayer 0 = ⊤ := by
  have h : F.ordinary.layer 1 ≤ (F.strictUpperLayer 0).toSubmodule := by
    rw [F.degree_eq]
    apply iSup_le
    intro a
    apply iSup_le
    intro ha
    have hlt : (0 : σ → ℕ) < a := by
      refine lt_iff_le_not_ge.mpr ⟨fun _ => Nat.zero_le _, ?_⟩
      intro hzero
      have heq : a = 0 := le_antisymm hzero (fun _ => Nat.zero_le _)
      simp only [heq, Pi.zero_apply, Finset.sum_const_zero] at ha
      omega
    intro x hx
    exact F.layer_le_strictUpperLayer hlt hx
  apply top_unique
  intro x _
  exact h (by simp only [F.ordinary.one_eq_top, Submodule.mem_top])

theorem dilationPairLayer_zero (q : ℚ) : F.dilationPairLayer q 0 = ⊤ := by
  apply top_unique
  intro x _
  rw [F.mem_dilationPairLayer]
  simp only [F.zero_eq_top, F.strictUpperLayer_zero, Submodule.mem_top, LieSubmodule.mem_top,
    true_and]

theorem dilationPair_degree_comap (q : ℚ) (n : ℕ) :
    (F.ordinary.dilationPairFiltration q).layer n =
      ⨆ (a : σ → ℕ) (_ha : n ≤ ∑ i, a i),
        (F.dilationPairLayer q a).comap (F.ordinary.dilationPairSubalgebra q).incl.toLinearMap := by
  let K := F.ordinary.dilationPairSubalgebra q
  let ι := K.incl.toLinearMap
  by_cases hn : n = 0
  · subst n
    have hleft : (F.ordinary.dilationPairFiltration q).layer 0 = ⊤ := by
      apply top_unique
      rw [← (F.ordinary.dilationPairFiltration q).one_eq_top]
      exact (F.ordinary.dilationPairFiltration q).antitone (by decide : 0 ≤ 1)
    rw [hleft]
    symm
    apply top_unique
    apply le_iSup_of_le (0 : σ → ℕ)
    apply le_iSup_of_le (show 0 ≤ ∑ _ : σ, 0 from Nat.zero_le _)
    rw [F.dilationPairLayer_zero, Submodule.comap_top]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hr (a : σ → ℕ) (ha : n ≤ ∑ i, a i) :
        F.dilationPairLayer q a ≤ LinearMap.range ι := by
      intro x hx
      exact ⟨⟨x, F.dilationPairLayer_le_subalgebra q a (hn1.trans ha) hx⟩, rfl⟩
    change (F.ordinary.dilationPairLayer q n).comap ι = _
    rw [← F.dilationPairDegreeLayer_eq, dilationPairDegreeLayer]
    rw [submodule_comap_iSup_of_le_range ι Subtype.val_injective _
      (fun a => iSup_le (fun ha => hr a ha))]
    apply iSup_congr
    intro a
    exact submodule_comap_iSup_of_le_range ι Subtype.val_injective _ (hr a)

noncomputable def dilationPairMultidegree (q : ℚ) :
    MultidegreeLieFiltration σ (F.ordinary.dilationPairSubalgebra q) s bound where
  ordinary := F.ordinary.dilationPairFiltration q
  layer a := (F.dilationPairLayer q a).comap (F.ordinary.dilationPairSubalgebra q).incl.toLinearMap
  antitone := fun _ _ h _ hx => F.dilationPairLayer_antitone q h hx
  zero_eq_top := by rw [F.dilationPairLayer_zero, Submodule.comap_top]
  lie_mem := fun hx hy => F.dilationPairLayer_lie_mem q hx hy
  terminal a ha := by
    apply bot_unique
    intro x hx
    change x = 0
    apply Subtype.ext
    change x.val = (0 : L × L)
    have h : x.val ∈ F.dilationPairLayer q a := hx
    simpa only [F.dilationPairLayer_terminal q a ha, Submodule.mem_bot] using h
  degree_eq := F.dilationPair_degree_comap q

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3

namespace NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem dilationPair_top_group_relation (q : ℤ)
    (g : (F.dilationPairFiltration (q : ℚ)).Group)
    (hg : g ∈ (F.dilationPairFiltration (q : ℚ)).subgroup s) :
    (NilpotentLieBCHGroup.map (F.dilationPairFirst (q : ℚ)) g : F.Group) =
      (NilpotentLieBCHGroup.map (F.dilationPairSecond (q : ℚ)) g) ^ (q ^ s) := by
  apply NilpotentLieBCHGroup.ext
  rw [NilpotentLieBCHGroup.coord_zpow]
  change F.dilationPairFirst (q : ℚ) g.coord = (q ^ s) • F.dilationPairSecond (q : ℚ) g.coord
  rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow]
  exact F.dilationPairTop_relation (q : ℚ) hg

end NilpotentLieFiltration

namespace MultidegreeLieFiltration

open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem dilationPair_projections_mem (q : ℚ) (a : σ → ℕ)
    (g : (F.dilationPairMultidegree q).Group)
    (hg : g ∈ (F.dilationPairMultidegree q).subgroup a) :
    (NilpotentLieBCHGroup.map (F.ordinary.dilationPairFirst q) g : F.Group) ∈ F.subgroup a ∧
      (NilpotentLieBCHGroup.map (F.ordinary.dilationPairSecond q) g : F.Group) ∈ F.subgroup a :=
  ⟨hg.1, hg.2.1⟩

theorem dilationPair_top_group_relation (q : ℤ)
    (g : (F.dilationPairMultidegree (q : ℚ)).Group)
    (hg : g ∈ (F.dilationPairMultidegree (q : ℚ)).subgroup bound) :
    (NilpotentLieBCHGroup.map (F.ordinary.dilationPairFirst (q : ℚ)) g : F.Group) =
      (NilpotentLieBCHGroup.map (F.ordinary.dilationPairSecond (q : ℚ)) g) ^ (q ^ ∑ i, bound i) := by
  apply NilpotentLieBCHGroup.ext
  rw [NilpotentLieBCHGroup.coord_zpow]
  change g.coord.val.1 = (q ^ ∑ i, bound i) • g.coord.val.2
  rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow]
  exact F.dilationPairLayer_top_relation (q : ℚ) hg

end MultidegreeLieFiltration

end Erdos3

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem exists_splitTriple_orbit (i : σ) (hi : bound i ≤ 1)
    (u v : MvPolynomial (Option σ) ℚ)
    (hu : u ∈ weightedSupportLE (fun _ : Option σ => 1) 1)
    (hv : v ∈ weightedSupportLE (fun _ : Option σ => 1) 1)
    (hu0 : MvPolynomial.aeval (R := ℚ) (fun _ : Option σ => (0 : ℚ)) u = 0)
    (hv0 : MvPolynomial.aeval (R := ℚ) (fun _ : Option σ => (0 : ℚ)) v = 0)
    (p : VectorPolynomial σ ℚ L) (hp : F.Adapted p) (hp0 : coefficients p 0 = 0) :
    ∃ g : (F.additiveTripleFiltration i hi (omittedCoordinateWeight i)
        (omittedCoordinateWeight_le_one i)).PolynomialOrbit (fun _ : Option σ => 1),
      (F.additiveTripleFiltration i hi (omittedCoordinateWeight i)
        (omittedCoordinateWeight_le_one i)).polynomialOrbitEval _ 0 g = 1 ∧
      ∀ x : Option σ → ℤ,
        (((F.additiveTripleFiltration i hi (omittedCoordinateWeight i)
          (omittedCoordinateWeight_le_one i)).polynomialOrbitEval _ x g).coord : L × L × L) =
          eval (fun j => (x j : ℚ)) (splitTriple i u v p) :=
  F.exists_additiveTripleOrbit_of_coefficients i hi (omittedCoordinateWeight i)
    (omittedCoordinateWeight_le_one i) (fun _ => 1) (fun _ => by decide) (splitTriple i u v p)
    (F.splitTriple_coefficient_mem i hi u v hu hv hp) (splitTriple_zero i u v p hp0 hu0 hv0)

theorem exists_coordinateAddition_orbit (i : σ) (hi : bound i ≤ 1)
    (p : F.PolynomialOrbit) (hp0 : F.polynomialOrbitEval 0 p = 1) :
    ∃ g : (F.additiveTripleFiltration i hi (omittedCoordinateWeight i)
        (omittedCoordinateWeight_le_one i)).PolynomialOrbit (fun _ : Option σ => 1),
      (F.additiveTripleFiltration i hi (omittedCoordinateWeight i)
        (omittedCoordinateWeight_le_one i)).polynomialOrbitEval _ 0 g = 1 ∧
      ∀ x : Option σ → ℤ,
        (((F.additiveTripleFiltration i hi (omittedCoordinateWeight i)
          (omittedCoordinateWeight_le_one i)).polynomialOrbitEval _ x g).coord : L × L × L) =
          ((F.polynomialOrbitEval
              (Function.update (fun j => x (some j)) i (x (some i) + x none)) p).coord,
           (F.polynomialOrbitEval (fun j => x (some j)) p).coord,
           (F.polynomialOrbitEval (Function.update (fun j => x (some j)) i (x none)) p).coord) := by
  have hz : coefficients (p.log F) 0 = 0 := by
    have h := congrArg NilpotentLieBCHGroup.coord hp0
    simpa only [F.polynomialOrbitEval_coord, NilpotentLieBCHGroup.coord_one,
      Pi.zero_apply, Int.cast_zero, eval_zero_eq_coefficient] using h
  have hX (j : Option σ) : (MvPolynomial.X j : MvPolynomial (Option σ) ℚ) ∈
      weightedSupportLE (fun _ : Option σ => 1) 1 := by
    simpa only [MvPolynomial.X, Finsupp.weight_single, smul_eq_mul, mul_one] using
      weightedSupportLE_monomial (fun _ : Option σ => 1) (Finsupp.single j 1) (1 : ℚ)
  obtain ⟨g, hg0, hg⟩ := F.exists_splitTriple_orbit i hi (MvPolynomial.X (some i)) (MvPolynomial.X none)
    (hX _) (hX _) (by simp) (by simp) (p.log F) (p.adapted F) hz
  refine ⟨g, hg0, fun x => ?_⟩
  have hcast (y : σ → ℤ) (n : ℤ) : (fun j => (Function.update y i n j : ℚ)) =
      Function.update (fun j => (y j : ℚ)) i (n : ℚ) := by
    funext j
    by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
  simpa only [eval_splitTriple, F.polynomialOrbitEval_coord, map_add, MvPolynomial.aeval_X,
    Function.update_eq_self, hcast, Int.cast_add] using hg x

theorem exists_normalizedCoordinateAddition_orbit (i : σ) (hi : bound i ≤ 1)
    (p : F.PolynomialOrbit) (a b : F.Group) (hp0 : F.polynomialOrbitEval 0 p = a * b) :
    ∃ g : (F.additiveTripleFiltration i hi (omittedCoordinateWeight i)
        (omittedCoordinateWeight_le_one i)).PolynomialOrbit (fun _ : Option σ => 1),
      (F.additiveTripleFiltration i hi (omittedCoordinateWeight i)
        (omittedCoordinateWeight_le_one i)).polynomialOrbitEval _ 0 g = 1 ∧
      ∀ x : Option σ → ℤ,
        (((F.additiveTripleFiltration i hi (omittedCoordinateWeight i)
          (omittedCoordinateWeight_le_one i)).polynomialOrbitEval _ x g).coord : L × L × L) =
          ((a⁻¹ * F.polynomialOrbitEval
              (Function.update (fun j => x (some j)) i (x (some i) + x none)) p * b⁻¹).coord,
           (a⁻¹ * F.polynomialOrbitEval (fun j => x (some j)) p * b⁻¹).coord,
           (a⁻¹ * F.polynomialOrbitEval (Function.update (fun j => x (some j)) i (x none)) p * b⁻¹).coord) := by
  obtain ⟨g, hg0, hg⟩ := F.exists_coordinateAddition_orbit i hi (F.normalizeMultidegreeOrbit p a b)
    (F.normalizeMultidegreeOrbit_zero p a b hp0)
  exact ⟨g, hg0, fun x => by simpa only [F.normalizeMultidegreeOrbit_eval] using hg x⟩

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial
open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def dilationPairLog (q : ℚ) (p : VectorPolynomial σ ℚ L)
    (hp : F.Adapted p) (hp0 : coefficients p 0 = 0) :
    VectorPolynomial σ ℚ (F.ordinary.dilationPairSubalgebra q) :=
  F.ordinary.restrictDilationPairPolynomial q (fun _ : σ => 1) (fun _ => by decide)
    (dilationPair (fun _ : σ => 1) q p)
    (F.ordinary.dilationPair_coefficients _ q (F.adapted_ordinary hp))
    (by simp only [coefficients_dilationPair, hp0, smul_zero]; rfl)

theorem dilationPairMultidegree_mem_layer (q : ℚ) (a : σ → ℕ)
    (x : F.ordinary.dilationPairSubalgebra q) :
    x ∈ (F.dilationPairMultidegree q).layer a ↔ x.val ∈ F.dilationPairLayer q a := Iff.rfl

theorem dilationPairLog_adapted (q : ℚ) (p : VectorPolynomial σ ℚ L)
    (hp : F.Adapted p) (hp0 : coefficients p 0 = 0) :
    (F.dilationPairMultidegree q).Adapted (F.dilationPairLog q p hp hp0) := by
  intro a
  rw [F.dilationPairMultidegree_mem_layer]
  rw [dilationPairLog, NilpotentLieFiltration.restrictDilationPairPolynomial,
    coefficients_restrictCoefficients, coefficients_dilationPair]
  have hw : Finsupp.weight (fun _ : σ => 1) a = ∑ i, a i := by
    simp only [Finsupp.weight_eq_sum, smul_eq_mul, mul_one]
  rw [hw]
  exact F.dilationPairLayer_diagonal q _ (hp a)

omit [DecidableEq σ] in
theorem dilationPairLog_eval (q : ℚ) (p : VectorPolynomial σ ℚ L)
    (hp : F.Adapted p) (hp0 : coefficients p 0 = 0) (x : σ → ℚ) :
    (eval (V := F.ordinary.dilationPairSubalgebra q) x (F.dilationPairLog q p hp hp0) : L × L) =
      (eval (fun i => q * x i) p, eval x p) := by
  rw [dilationPairLog, NilpotentLieFiltration.restrictDilationPairPolynomial_eval,
    eval_dilationPair]
  simp only [pow_one]

noncomputable def dilationPairPolynomialOrbit (q : ℚ) (p : VectorPolynomial σ ℚ L)
    (hp : F.Adapted p) (hp0 : coefficients p 0 = 0) :
    (F.dilationPairMultidegree q).PolynomialOrbit :=
  (F.dilationPairMultidegree q).polynomialOrbitOfLog
    (F.dilationPairLog q p hp hp0) (F.dilationPairLog_adapted q p hp hp0)

theorem dilationPairPolynomialOrbit_eval (q : ℚ) (p : VectorPolynomial σ ℚ L)
    (hp : F.Adapted p) (hp0 : coefficients p 0 = 0) (x : σ → ℤ) :
    (((F.dilationPairMultidegree q).polynomialOrbitEval x
      (F.dilationPairPolynomialOrbit q p hp hp0)).coord : L × L) =
      (eval (fun i => q * (x i : ℚ)) p, eval (fun i => (x i : ℚ)) p) :=
  F.dilationPairLog_eval q p hp hp0 _

theorem dilationPairPolynomialOrbit_zero (q : ℚ) (p : VectorPolynomial σ ℚ L)
    (hp : F.Adapted p) (hp0 : coefficients p 0 = 0) :
    (F.dilationPairMultidegree q).polynomialOrbitEval 0
      (F.dilationPairPolynomialOrbit q p hp hp0) = 1 := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  change (((F.dilationPairMultidegree q).polynomialOrbitEval 0
    (F.dilationPairPolynomialOrbit q p hp hp0)).coord : L × L) = (0 : L × L)
  have h := F.dilationPairPolynomialOrbit_eval q p hp hp0 0
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, eval_zero_eq_coefficient, hp0] at h
  exact h

theorem exists_integer_dilationPair_orbit (q : ℤ) (p : F.PolynomialOrbit)
    (hp0 : F.polynomialOrbitEval 0 p = 1) :
    ∃ g : (F.dilationPairMultidegree (q : ℚ)).PolynomialOrbit,
      (F.dilationPairMultidegree (q : ℚ)).polynomialOrbitEval 0 g = 1 ∧
      ∀ x : σ → ℤ,
        (((F.dilationPairMultidegree (q : ℚ)).polynomialOrbitEval x g).coord : L × L) =
          ((F.polynomialOrbitEval (fun i => q * x i) p).coord, (F.polynomialOrbitEval x p).coord) := by
  have hz : coefficients (p.log F) 0 = 0 := by
    have h := congrArg NilpotentLieBCHGroup.coord hp0
    simpa only [F.polynomialOrbitEval_coord, NilpotentLieBCHGroup.coord_one,
      Pi.zero_apply, Int.cast_zero, eval_zero_eq_coefficient] using h
  refine ⟨F.dilationPairPolynomialOrbit (q : ℚ) (p.log F) (p.adapted F) hz,
    F.dilationPairPolynomialOrbit_zero (q : ℚ) (p.log F) (p.adapted F) hz, fun x => ?_⟩
  simpa only [F.polynomialOrbitEval_coord, Int.cast_mul] using
    F.dilationPairPolynomialOrbit_eval (q : ℚ) (p.log F) (p.adapted F) hz x

theorem exists_normalized_dilationPair_orbit (q : ℤ) (p : F.PolynomialOrbit)
    (a b : F.Group) (hp0 : F.polynomialOrbitEval 0 p = a * b) :
    ∃ g : (F.dilationPairMultidegree (q : ℚ)).PolynomialOrbit,
      (F.dilationPairMultidegree (q : ℚ)).polynomialOrbitEval 0 g = 1 ∧
      ∀ x : σ → ℤ,
        (((F.dilationPairMultidegree (q : ℚ)).polynomialOrbitEval x g).coord : L × L) =
          ((a⁻¹ * F.polynomialOrbitEval (fun i => q * x i) p * b⁻¹).coord,
            (a⁻¹ * F.polynomialOrbitEval x p * b⁻¹).coord) := by
  obtain ⟨g, hg0, hg⟩ := F.exists_integer_dilationPair_orbit q (F.normalizeMultidegreeOrbit p a b)
    (F.normalizeMultidegreeOrbit_zero p a b hp0)
  exact ⟨g, hg0, fun x => by simpa only [F.normalizeMultidegreeOrbit_eval] using hg x⟩

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def blockCoefficient (p : F.adaptedLieSubalgebra) (a : SquarefreeIndex ι) :
    F.layer (blockDegree π a.val) :=
  ⟨coefficients p.val (blockExponent π a.val), p.property (blockExponent π a.val)⟩

noncomputable def polarizedCoefficient (p : F.adaptedLieSubalgebra) (a : SquarefreeIndex ι) :
    F.SquarefreeAlgebra π :=
  (multidegreeFactorial (blockDegree π a.val) : ℚ) •
    F.squarefreeLayerMap π a (F.blockCoefficient π p a)

theorem polarizedCoefficient_zero (p : F.adaptedLieSubalgebra) (a : SquarefreeIndex ι)
    (ha : a.val = 0) : F.polarizedCoefficient π p a = 0 := by
  rw [polarizedCoefficient, F.squarefreeLayerMap_zero π a ha, smul_zero]

theorem polarizedCoefficient_coe (p : F.adaptedLieSubalgebra) (a : SquarefreeIndex ι)
    (ha : a.val ≠ 0) :
    (F.polarizedCoefficient π p a).val =
      (multidegreeFactorial (blockDegree π a.val) : ℚ) •
        squarefreeMonomial a (coefficients p.val (blockExponent π a.val)) := by
  change (multidegreeFactorial (blockDegree π a.val) : ℚ) •
    (F.squarefreeLayerMap π a (F.blockCoefficient π p a)).val = _
  rw [F.squarefreeLayerMap_coe π a ha]
  rfl

theorem polarizedCoefficient_mem (p : F.adaptedLieSubalgebra) (a : SquarefreeIndex ι) :
    F.polarizedCoefficient π p a ∈ F.squarefreeMultidegreeLayer π (fun i => a.val i) :=
  (F.squarefreeMultidegreeLayer π _).smul_mem _ (F.squarefreeLayerMap_mem π a _)

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem polarizedCoefficient_permute (p : F.adaptedLieSubalgebra)
    (e : Equiv.Perm ι) (he : ∀ i, π (e i) = π i) (a : SquarefreeIndex ι) :
    F.squarefreeBlockPermute π e he (F.polarizedCoefficient π p a) =
      F.polarizedCoefficient π p (SquarefreeIndex.permute e a) := by
  by_cases ha : a.val = 0
  · rw [F.polarizedCoefficient_zero π p a ha,
      F.polarizedCoefficient_zero π p _ ((SquarefreeIndex.permute_zero_iff e a).mpr ha),
      map_zero]
  · have hea : (SquarefreeIndex.permute e a).val ≠ 0 :=
      fun h => ha ((SquarefreeIndex.permute_zero_iff e a).mp h)
    apply Subtype.ext
    rw [F.squarefreeBlockPermute_apply, F.polarizedCoefficient_coe π p a ha,
      F.polarizedCoefficient_coe π p _ hea, map_smul, squarefreePermute_monomial,
      SquarefreeIndex.permute_blockDegree π e he a, blockExponent_permute π e he a]

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.FactorwiseBCHCovers
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieBCHGroup

variable {α : Type*} {M : α → Type*} [∀ a, LieRing (M a)]
  [∀ a, LieAlgebra ℚ (M a)] {s : ℕ}

noncomputable def piBCHSubgroup (F : ∀ a, NilpotentLieFiltration (M a) s)
    (Δ : ∀ a, Subgroup (F a).Group) : Subgroup (NilpotentLieFiltration.pi F).Group :=
  ⨅ a, (Δ a).comap (map (hM := (F a).lowerCentralSeries_eq_bot) (liePiEval a))

theorem mem_piBCHSubgroup (F : ∀ a, NilpotentLieFiltration (M a) s)
    (Δ : ∀ a, Subgroup (F a).Group) (g : (NilpotentLieFiltration.pi F).Group) :
    g ∈ piBCHSubgroup F Δ ↔ ∀ a, (⟨g.coord a⟩ : (F a).Group) ∈ Δ a := by
  simp only [piBCHSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap]
  rfl

variable [Fintype α] {κ : α → Type*} [∀ a, Fintype (κ a)]

theorem pi_basis_equivFun_symm_apply (f : ∀ a, Basis (κ a) ℚ (M a))
    (x : (Σ a, κ a) → ℚ) (a : α) :
    (Pi.basis f).equivFun.symm x a = (f a).equivFun.symm (fun i => x ⟨a, i⟩) := by
  apply (f a).equivFun.injective
  funext i
  change (Pi.basis f).equivFun ((Pi.basis f).equivFun.symm x) ⟨a, i⟩ = _
  simp only [LinearEquiv.apply_symm_apply]

theorem piBCHSubgroup_coordinates (F : ∀ a, NilpotentLieFiltration (M a) s)
    (f : ∀ a, Basis (κ a) ℚ (M a)) (Δ : ∀ a, Subgroup (F a).Group)
    (x : (Σ a, κ a) → ℚ) :
    x ∈ bchSubgroupCoordinates (Pi.basis f) (piBCHSubgroup F Δ) ↔
      ∀ a, (fun i => x ⟨a, i⟩) ∈ bchSubgroupCoordinates (f a) (Δ a) := by
  change (⟨(Pi.basis f).equivFun.symm x⟩ : (NilpotentLieFiltration.pi F).Group) ∈
    piBCHSubgroup F Δ ↔ _
  rw [mem_piBCHSubgroup]
  simp only [pi_basis_equivFun_symm_apply, bchSubgroupCoordinates, Set.mem_ofPred_eq]

theorem piBCHSubgroup_inner_grid (F : ∀ a, NilpotentLieFiltration (M a) s)
    (f : ∀ a, Basis (κ a) ℚ (M a)) (Δ : ∀ a, Subgroup (F a).Group) (m : ℕ)
    (hin : ∀ a, scaledIntegerGrid m ⊆ bchSubgroupCoordinates (f a) (Δ a)) :
    scaledIntegerGrid m ⊆ bchSubgroupCoordinates (Pi.basis f) (piBCHSubgroup F Δ) := by
  rintro x ⟨z, rfl⟩
  apply (piBCHSubgroup_coordinates F f Δ _).mpr
  intro a
  exact hin a ⟨fun i => z ⟨a, i⟩, rfl⟩

theorem piBCHSubgroup_outer_grid (F : ∀ a, NilpotentLieFiltration (M a) s)
    (f : ∀ a, Basis (κ a) ℚ (M a)) (Δ : ∀ a, Subgroup (F a).Group) (m : ℕ)
    (hout : ∀ a, bchSubgroupCoordinates (f a) (Δ a) ⊆ denominatorGrid m) :
    bchSubgroupCoordinates (Pi.basis f) (piBCHSubgroup F Δ) ⊆ denominatorGrid m := by
  intro x hx
  have h := (piBCHSubgroup_coordinates F f Δ x).mp hx
  choose z hz using fun a => hout a (h a)
  exact ⟨fun i => z i.1 i.2, fun i => hz i.1 i.2⟩

end Erdos3

end

section

namespace Erdos3

open NilpotentLieBCHGroup

variable {α : Type*} {M : α → Type*} [∀ a, LieRing (M a)] [∀ a, LieAlgebra ℚ (M a)]
  [DecidableEq α] {s : ℕ}

def liePiSingle (a : α) : M a →ₗ⁅ℚ⁆ (∀ a, M a) where
  toLinearMap := LinearMap.single ℚ M a
  map_lie' {x y} := by
    ext i
    change Pi.single a ⁅x, y⁆ i = ⁅Pi.single a x i, Pi.single a y i⁆
    by_cases hi : i = a
    · subst i
      simp only [Pi.single_eq_same]
    · simp only [Pi.single_eq_of_ne hi, lie_zero]

noncomputable def bchPiEquiv (F : ∀ a, NilpotentLieFiltration (M a) s) :
    (NilpotentLieFiltration.pi F).Group ≃* (∀ a, (F a).Group) where
  toFun g a := ⟨g.coord a⟩
  invFun g := ⟨fun a => (g a).coord⟩
  left_inv g := by cases g; rfl
  right_inv g := by funext a; exact NilpotentLieBCHGroup.ext rfl
  map_mul' g h := by
    funext a
    exact (map (hnil := (NilpotentLieFiltration.pi F).lowerCentralSeries_eq_bot)
      (hM := (F a).lowerCentralSeries_eq_bot) (liePiEval a)).map_mul g h

noncomputable def bchPiSingle (F : ∀ a, NilpotentLieFiltration (M a) s) (a : α) :
    (F a).Group →* (NilpotentLieFiltration.pi F).Group :=
  map (hnil := (F a).lowerCentralSeries_eq_bot)
    (hM := (NilpotentLieFiltration.pi F).lowerCentralSeries_eq_bot) (liePiSingle a)

theorem bchPiEquiv_single (F : ∀ a, NilpotentLieFiltration (M a) s) (a : α) (g : (F a).Group) :
    bchPiEquiv F (bchPiSingle F a g) = Pi.mulSingle a g := by
  funext i
  apply NilpotentLieBCHGroup.ext
  change Pi.single a g.coord i = ((Pi.mulSingle a g : ∀ i, (F i).Group) i).coord
  by_cases hi : i = a
  · subst i
    simp only [Pi.single_eq_same, Pi.mulSingle_eq_same]
  · simp only [Pi.single_eq_of_ne hi, Pi.mulSingle_eq_of_ne hi, coord_one]

theorem bchPiSingle_eq_symm_mulSingle (F : ∀ a, NilpotentLieFiltration (M a) s)
    (a : α) (g : (F a).Group) :
    bchPiSingle F a g = (bchPiEquiv F).symm (Pi.mulSingle a g) := by
  apply (bchPiEquiv F).injective
  rw [bchPiEquiv_single, MulEquiv.apply_symm_apply]

theorem piBCHSubgroup_le_of_factors [Finite α] (F : ∀ a, NilpotentLieFiltration (M a) s)
    (Δ : ∀ a, Subgroup (F a).Group) (Λ : Subgroup (NilpotentLieFiltration.pi F).Group)
    (h : ∀ a, Δ a ≤ Λ.comap (bchPiSingle F a)) : piBCHSubgroup F Δ ≤ Λ := by
  intro g hg
  let Λ' := Λ.comap (bchPiEquiv F).symm.toMonoidHom
  have hp : bchPiEquiv F g ∈ Λ' := by
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro a
    change (bchPiEquiv F).symm (Pi.mulSingle a (bchPiEquiv F g a)) ∈ Λ
    rw [← bchPiSingle_eq_symm_mulSingle]
    exact h a ((mem_piBCHSubgroup F Δ g).mp hg a)
  simpa only [Λ', Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using hp

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup

variable {α : Type*} [Fintype α] [DecidableEq α] {M : α → Type*}
  [∀ a, LieRing (M a)] [∀ a, LieAlgebra ℚ (M a)] {s : ℕ}
  (F : ∀ a, NilpotentLieFiltration (M a) s)
  {κ : α → Type*} [∀ a, Fintype (κ a)] (f : ∀ a, Basis (κ a) ℚ (M a))

theorem bchPiSingle_comap_inner_grid (Λ : Subgroup (NilpotentLieFiltration.pi F).Group)
    (m : ℕ) (hΛ : scaledIntegerGrid m ⊆ bchSubgroupCoordinates (Pi.basis f) Λ) (a : α) :
    scaledIntegerGrid m ⊆ bchSubgroupCoordinates (f a) (Λ.comap (bchPiSingle F a)) := by
  classical
  rintro x ⟨z, rfl⟩
  change bchPiSingle F a ⟨(f a).equivFun.symm ((m : ℚ) • fun i => (z i : ℚ))⟩ ∈ Λ
  apply (bchSubgroupCoordinates_repr (Pi.basis f) Λ _).mp
  apply hΛ
  refine ⟨fun i : Σ a, κ a => (Pi.single a z : ∀ a, κ a → ℤ) i.1 i.2, ?_⟩
  ext ⟨i, j⟩
  change (f i).repr (Pi.single a ((f a).equivFun.symm ((m : ℚ) • fun k => (z k : ℚ))) i) j = _
  by_cases hi : i = a
  · subst i
    simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
    change (f a).equivFun ((f a).equivFun.symm ((m : ℚ) • fun k => (z k : ℚ))) j = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  · simp only [Pi.single_eq_of_ne hi, map_zero, Finsupp.zero_apply, Pi.zero_apply,
      Int.cast_zero, Pi.smul_apply, smul_eq_mul, mul_zero]

theorem exists_factorwise_bch_covers (Γ : ∀ a, Subgroup (F a).Group) (l : α → ℕ)
    (hl : ∀ a, 0 < l a)
    (hΓin : ∀ a, scaledIntegerGrid (l a) ⊆ bchSubgroupCoordinates (f a) (Γ a))
    (hΓout : ∀ a, bchSubgroupCoordinates (f a) (Γ a) ⊆ denominatorGrid (l a))
    (Λ : Subgroup (NilpotentLieFiltration.pi F).Group) (m : ℕ) (hm : 0 < m)
    (hΛ : scaledIntegerGrid m ⊆ bchSubgroupCoordinates (Pi.basis f) Λ)
    {p : ℝ} (hp : 0 ≤ p) (hd : ∀ a, (Fintype.card (κ a) : ℝ) ≤ p)
    (hlp : ∀ a, (l a : ℝ) ≤ Real.exp p) (hmp : (m : ℝ) ≤ Real.exp p) :
    ∃ (Δ : ∀ a, Subgroup (F a).Group) (N : α → ℕ),
      (∀ a, Δ a ≤ Γ a ∧ ((Δ a).subgroupOf (Γ a)).Characteristic ∧
        ((Δ a).subgroupOf (Γ a)).Normal ∧ ((Δ a).subgroupOf (Γ a)).FiniteIndex ∧
        ((Δ a).relIndex (Γ a) : ℝ) ≤ Real.exp (2 * p ^ 2) ∧
        0 < N a ∧ (N a : ℝ) ≤ Real.exp ((p + 2) ^ 2) ∧
        scaledIntegerGrid (N a) ⊆ bchSubgroupCoordinates (f a) (Δ a) ∧
        bchSubgroupCoordinates (f a) (Δ a) ⊆ denominatorGrid (N a)) ∧
      piBCHSubgroup F Δ ≤ Λ := by
  have h := fun a => (F a).exists_normal_cover_exp_quadratic (f a) (Γ a)
    (Λ.comap (bchPiSingle F a)) (l a) m (hl a) hm (hΓin a) (hΓout a)
    (bchPiSingle_comap_inner_grid F f Λ m hΛ a) hp (hd a) (hlp a) hmp
  choose Δ htarget hΔ hchar hnormal hfinite hindex N hN hNb hin hout using h
  exact ⟨Δ, N, fun a => ⟨hΔ a, hchar a, hnormal a, hfinite a, hindex a,
    hN a, hNb a, hin a, hout a⟩, piBCHSubgroup_le_of_factors F Δ Λ htarget⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.RealifiedBCHFiniteAtlas
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
  (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
  (hc : ∀ i j k, RationalHeightLE (c i j k) H)
  (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
  (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l)

noncomputable def quotientCoordinateChart (z : NilpotentLieBCHGroup L s hnil) :
    OpenPartialHomeomorph (ι → ℝ) (NilpotentLieBCHGroup L s hnil ⧸ Γ) := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let f := fun v : ι → ℝ => (QuotientGroup.mk (z * (basisHomeomorph e).symm v) : _ ⧸ Γ)
  let U := {v : ι → ℝ | ∀ i, |v i| < bchInjectivityRadius s (Fintype.card ι) H l}
  have hi : Set.InjOn f U := by
    intro x hx y hy hxy
    have hbase := quotient_coordinate_injOn e c hstructure hc Γ l hl hgrid z
    exact @hbase x (fun i => (hx i).le) y (fun i => (hy i).le) hxy
  have hf : Continuous f := QuotientGroup.continuous_mk.comp
    (continuous_const.mul (basisHomeomorph e).symm.continuous)
  have ho : IsOpenMap f := QuotientGroup.isOpenMap_coe.comp
    ((Homeomorph.mulLeft z).isOpenMap.comp (basisHomeomorph e).symm.isOpenMap)
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt (continuous_apply i).abs continuous_const)
  exact OpenPartialHomeomorph.ofContinuousOpen (hi.toPartialEquiv f U) hf.continuousOn ho hU

theorem quotientCoordinateChart_apply (z : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) :
    quotientCoordinateChart e c hstructure hc Γ l hl hgrid z v =
      (QuotientGroup.mk (z * (basisHomeomorph e).symm v) : _ ⧸ Γ) := rfl

theorem quotientCoordinateChart_source (z : NilpotentLieBCHGroup L s hnil) :
    (quotientCoordinateChart e c hstructure hc Γ l hl hgrid z).source =
      {v : ι → ℝ | ∀ i, |v i| < bchInjectivityRadius s (Fintype.card ι) H l} := rfl

theorem quotientCoordinateChart_target (z : NilpotentLieBCHGroup L s hnil) :
    (quotientCoordinateChart e c hstructure hc Γ l hl hgrid z).target =
      (fun v : ι → ℝ => (QuotientGroup.mk (z * (basisHomeomorph e).symm v) : _ ⧸ Γ)) ''
        {v : ι → ℝ | ∀ i, |v i| < bchInjectivityRadius s (Fintype.card ι) H l} := rfl

theorem quotientCoordinateChart_center_mem (z : NilpotentLieBCHGroup L s hnil) :
    (QuotientGroup.mk z : _ ⧸ Γ) ∈ (quotientCoordinateChart e c hstructure hc Γ l hl hgrid z).target := by
  have hzero : (basisHomeomorph (hnil := hnil) e).symm 0 = 1 := by
    apply (basisHomeomorph e).injective
    simp only [Homeomorph.apply_symm_apply, basisHomeomorph_apply, coord_one, map_zero]
  rw [quotientCoordinateChart_target]
  refine ⟨0, ?_, ?_⟩
  · intro i
    simpa only [Pi.zero_apply, abs_zero] using bchInjectivityRadius_pos s (Fintype.card ι) H l
  · simp only [hzero, mul_one]

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module
open scoped TensorProduct NNReal

namespace NilpotentLieBCHGroup

theorem quotient_covered_by_coordinate_box {ι L : Type*} [Fintype ι]
    [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
    (e : Basis ι ℝ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℝ)
    (hrep : ∀ g : NilpotentLieBCHGroup L s hnil, ∃ z,
      (∀ i, |e.repr z.coord i| ≤ B) ∧ ∃ γ ∈ Γ, g = z * γ) :
    ∀ x : NilpotentLieBCHGroup L s hnil ⧸ Γ, ∃ v : ι → ℝ,
      (∀ i, |v i| ≤ B) ∧ (QuotientGroup.mk ((basisHomeomorph e).symm v) : _ ⧸ Γ) = x := by
  intro x
  induction x using Quotient.inductionOn with
  | h g =>
    obtain ⟨z, hz, γ, hγ, hg⟩ := hrep g
    refine ⟨basisHomeomorph e z, hz, ?_⟩
    rw [Homeomorph.symm_apply_apply, hg]
    exact (quotient_mk_mul_mem Γ z ⟨γ, hγ⟩).symm

end NilpotentLieBCHGroup

theorem exists_realification_metric_partition_exp_bound (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ)
      (hl : 0 < l) (_hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      ∀ r : ℝ≥0, 0 < r → 1 / (r : ℝ) ≤ Real.exp ((p + 2) ^ a) →
      letI := realificationQuotientMetricSpace e Γ l hl houter
      let Q := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map NilpotentLieBCHGroup.realificationHom
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
        ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
        ∃ c : Fin n → Q, ∃ ψ : Fin n → Q → ℝ,
          (∀ i x, 0 ≤ ψ i x ∧ ψ i x ≤ 1) ∧
          (∀ x, ∑ i, ψ i x = 1) ∧
          (∀ i x, 2 * (r : ℝ) ≤ dist x (c i) → ψ i x = 0) ∧
          (∀ i, LipschitzWith K (ψ i)) := by
  obtain ⟨C₀, hC₀, hrep⟩ := exists_realification_representatives_exp_bound s
  obtain ⟨C, hC, hbudget⟩ := exists_bch_partition_input_exp_bound s a C₀ hC₀
  refine ⟨C + 8, by omega, ?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H p hl hinner houter hc hp hd hH hlp r hr hrp
  let := realificationQuotientMetricSpace e Γ l hl houter
  let B : ℝ≥0 := ⟨Real.exp ((p + C₀) ^ C₀), Real.exp_nonneg _⟩
  let K := bchBoxMetricConstant s (Fintype.card ι) H B
  have hB1 : 1 ≤ B := Real.one_le_exp (by positivity)
  obtain ⟨hBp, hKp, hrbound⟩ := hbudget (Fintype.card ι) H p hp hd hH
  let f := fun v : ι → ℝ =>
    (QuotientGroup.mk ((NilpotentLieBCHGroup.basisHomeomorph
      (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ)).symm v) :
      _ ⧸ Γ.map NilpotentLieBCHGroup.realificationHom)
  have hf : LipschitzOnWith K f {v | ∀ i, |v i| ≤ B} :=
    NilpotentLieBCHGroup.lipschitzOn_quotient_basisHomeomorph_symm_box (e.baseChange ℝ)
      (lieStructureConstants e) (fun i j k => (realLieBasis_structure e i j k).symm) hc
      (Γ.map NilpotentLieBCHGroup.realificationHom)
      (NilpotentLieBCHGroup.realification_subgroup_closed_discrete e Γ l hl houter).1 B hB1
  have hcover : ∀ x, ∃ v : ι → ℝ, (∀ i, |v i| ≤ B) ∧ f v = x :=
    NilpotentLieBCHGroup.quotient_covered_by_coordinate_box (e.baseChange ℝ)
      (Γ.map NilpotentLieBCHGroup.realificationHom) B
      (hrep e hnil Γ l H p hl hinner hc hp hd hH hlp)
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    exists_metric_partition_exp_bound f (Real.exp_pos _) hf hcover r hr C hC hp hd hBp hKp
      (hrp.trans hrbound)

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module _root_.Set Manifold
open scoped Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
  (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
  (hc : ∀ i j k, RationalHeightLE (c i j k) H)
  (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
  (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l)

@[instance_reducible]
noncomputable def quotientChartedSpace : ChartedSpace (ι → ℝ) (NilpotentLieBCHGroup L s hnil ⧸ Γ) where
  atlas := Set.range (fun z => (quotientCoordinateChart e c hstructure hc Γ l hl hgrid z).symm)
  chartAt := fun x => (quotientCoordinateChart e c hstructure hc Γ l hl hgrid x.out).symm
  mem_chart_source := fun x => by
    simpa only [OpenPartialHomeomorph.symm_source, QuotientGroup.out_eq'] using
      quotientCoordinateChart_center_mem e c hstructure hc Γ l hl hgrid x.out
  chart_mem_atlas := fun x => ⟨x.out, rfl⟩

theorem quotientChartedSpace_chartAt (x : NilpotentLieBCHGroup L s hnil ⧸ Γ) :
    letI := quotientChartedSpace e c hstructure hc Γ l hl hgrid
    chartAt (ι → ℝ) x = (quotientCoordinateChart e c hstructure hc Γ l hl hgrid x.out).symm := rfl

theorem quotientCoordinateChart_mem_atlas (z : NilpotentLieBCHGroup L s hnil) :
    letI := quotientChartedSpace e c hstructure hc Γ l hl hgrid
    (quotientCoordinateChart e c hstructure hc Γ l hl hgrid z).symm ∈
      atlas (ι → ℝ) (NilpotentLieBCHGroup L s hnil ⧸ Γ) := ⟨z, rfl⟩

theorem isManifold_quotient (n : ℕ∞ω) :
    letI := quotientChartedSpace e c hstructure hc Γ l hl hgrid
    IsManifold 𝓘(ℝ, ι → ℝ) n (NilpotentLieBCHGroup L s hnil ⧸ Γ) := by
  let := quotientChartedSpace e c hstructure hc Γ l hl hgrid
  apply isManifold_of_contDiffOn
  intro φ ψ hφ hψ
  obtain ⟨z, rfl⟩ := hφ
  obtain ⟨w, rfl⟩ := hψ
  simpa only [OpenPartialHomeomorph.symm_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
    preimage_id, range_id, inter_univ] using
    contDiffOn_quotient_chart_transition e Γ z w
      (quotientCoordinateChart e c hstructure hc Γ l hl hgrid z)
      (quotientCoordinateChart e c hstructure hc Γ l hl hgrid w)
      (quotientCoordinateChart_apply e c hstructure hc Γ l hl hgrid z)
      (quotientCoordinateChart_apply e c hstructure hc Γ l hl hgrid w) n

theorem contMDiff_quotient_mk (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := quotientChartedSpace e c hstructure hc Γ l hl hgrid
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n
      (QuotientGroup.mk : NilpotentLieBCHGroup L s hnil → _ ⧸ Γ) := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let := basisChartedSpace (hnil := hnil) e
  let := quotientChartedSpace e c hstructure hc Γ l hl hgrid
  intro g
  apply contMDiffAt_iff_target.mpr
  refine ⟨QuotientGroup.continuous_mk.continuousAt, ?_⟩
  have h := contMDiffAt_quotient_chartInverse e Γ (QuotientGroup.mk g : _ ⧸ Γ).out
    (quotientCoordinateChart e c hstructure hc Γ l hl hgrid (QuotientGroup.mk g : _ ⧸ Γ).out)
    (quotientCoordinateChart_apply e c hstructure hc Γ l hl hgrid _) n g
    (by simpa only [QuotientGroup.out_eq'] using
      quotientCoordinateChart_center_mem e c hstructure hc Γ l hl hgrid (QuotientGroup.mk g : _ ⧸ Γ).out)
  simpa only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
    ModelWithCorners.toPartialEquiv_coe, OpenPartialHomeomorph.coe_toPartialEquiv,
    modelWithCornersSelf_coe, Function.id_comp, quotientChartedSpace_chartAt,
    Function.comp_def, Function.id_def] using h

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem exists_realification_open_charts_exp_bound (s : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ),
      0 < l → bchSubgroupCoordinates e Γ ⊆ denominatorGrid l →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      let G := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)
      let ΓR : Subgroup G := Γ.map NilpotentLieBCHGroup.realificationHom
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 / r ≤ Real.exp ((p + D) ^ D) ∧
        ∃ φ : G → OpenPartialHomeomorph (ι → ℝ) (G ⧸ ΓR),
          (∀ z v, φ z v = (QuotientGroup.mk
            (z * (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm v) : G ⧸ ΓR)) ∧
          (∀ z, (φ z).source = {v | ∀ i, |v i| < r}) ∧
          (∀ z, (QuotientGroup.mk z : G ⧸ ΓR) ∈ (φ z).target) := by
  obtain ⟨D, hD, hbudget⟩ := exists_bchInjectivityRadius_inv_exp_bound s
  refine ⟨D, hD, ?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H p hl houter hc hp hd hH hlp
  let ΓR := Γ.map NilpotentLieBCHGroup.realificationHom
  have hgrid := NilpotentLieBCHGroup.realification_subgroup_grid e Γ l houter
  have hstructure := fun i j k => (realLieBasis_structure e i j k).symm
  refine ⟨bchInjectivityRadius s (Fintype.card ι) H l,
    bchInjectivityRadius_pos _ _ _ _, bchInjectivityRadius_le_one _ _ _ _,
    hbudget _ _ _ _ hp hd hH hlp,
    NilpotentLieBCHGroup.quotientCoordinateChart (e.baseChange ℝ) (lieStructureConstants e)
      hstructure hc ΓR l hl hgrid, ?_, ?_, ?_⟩
  · exact NilpotentLieBCHGroup.quotientCoordinateChart_apply _ _ _ _ _ _ _ _
  · exact NilpotentLieBCHGroup.quotientCoordinateChart_source _ _ _ _ _ _ _ _
  · exact NilpotentLieBCHGroup.quotientCoordinateChart_center_mem _ _ _ _ _ _ _ _

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem inv_mul_coordinates_bound
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (u v : NilpotentLieBCHGroup L s hnil) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hu : ∀ i, |e.repr u.coord i| ≤ B) (hv : ∀ i, |e.repr v.coord i| ≤ B)
    (huv : ∀ i, |e.repr u.coord i - e.repr v.coord i| ≤ δ) (k : ι) :
    |e.repr (u⁻¹ * v).coord k| ≤ bchBoxCoordinateBound s (Fintype.card ι) H B * δ := by
  simpa only [coord_mul, coord_inv, neg_neg] using
    lieBCH_sub_coordinates_bound e c hstructure hc hnil (-u.coord) (-v.coord) hB hδ
      (fun i => by simpa only [map_neg, Finsupp.neg_apply, abs_neg] using hu i)
      (fun i => by simpa only [map_neg, Finsupp.neg_apply, abs_neg] using hv i)
      (fun i => by simpa only [map_neg, Finsupp.neg_apply, neg_sub_neg, abs_sub_comm] using huv i) k

variable [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]

theorem finite_quotient_coordinate_cover
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (B : ℝ) (hB : 1 ≤ B)
    (hrep : ∀ g : NilpotentLieBCHGroup L s hnil, ∃ z,
      (∀ i, |e.repr z.coord i| ≤ B) ∧ ∃ γ ∈ Γ, g = z * γ)
    (r : ℝ) (hr : 0 < r) :
    let K : ℝ≥0 := ⟨bchBoxCoordinateBound s (Fintype.card ι) H B,
      bchBoxCoordinateBound_nonneg _ _ _ (by linarith)⟩
    let n := (boxCoverMeshCount B K (r / 2) + 1) ^ Fintype.card ι
    ∃ centers : Fin n → NilpotentLieBCHGroup L s hnil,
      (∀ j i, |e.repr (centers j).coord i| ≤ B) ∧
      ∀ x : NilpotentLieBCHGroup L s hnil ⧸ Γ, ∃ j, ∃ u : ι → ℝ,
        (∀ i, |u i| ≤ r / 2) ∧
        (QuotientGroup.mk (centers j * (basisHomeomorph e).symm u) : _ ⧸ Γ) = x := by
  classical
  let K : ℝ≥0 := ⟨bchBoxCoordinateBound s (Fintype.card ι) H B,
    bchBoxCoordinateBound_nonneg _ _ _ (by linarith)⟩
  let N := boxCoverMeshCount B K (r / 2)
  let n := (N + 1) ^ Fintype.card ι
  let I := ι → Fin (N + 1)
  have hN : 0 < N := boxCoverMeshCount_pos _ _ _
  have hcard : Fintype.card I = n := by simp [I, n]
  let reindex : I ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let centers : Fin n → NilpotentLieBCHGroup L s hnil := fun j =>
    (basisHomeomorph e).symm (uniformBoxGrid B N (reindex.symm j))
  have hcenters (j : Fin n) : e.equivFun (centers j).coord = uniformBoxGrid B N (reindex.symm j) :=
    (basisHomeomorph (hnil := hnil) e).apply_symm_apply _
  have hcentersB (j i) : |e.repr (centers j).coord i| ≤ B := by
    have := uniformBoxGrid_mem (ι := ι) (by linarith : 0 ≤ B) hN (reindex.symm j) i
    simpa only [← hcenters j, Basis.equivFun_apply] using this
  refine ⟨centers, hcentersB, ?_⟩
  intro x
  obtain ⟨v, hv, hvx⟩ := quotient_covered_by_coordinate_box e Γ B hrep x
  obtain ⟨k, hk⟩ := exists_uniformBoxGrid_approx (by linarith : 0 < B) hN v hv
  let j := reindex k
  let g := (basisHomeomorph (hnil := hnil) e).symm v
  have hgv : e.equivFun g.coord = v := (basisHomeomorph (hnil := hnil) e).apply_symm_apply v
  have hgB (i) : |e.repr g.coord i| ≤ B := by
    simpa only [← hgv, Basis.equivFun_apply] using hv i
  have hdiff (i) : |e.repr (centers j).coord i - e.repr g.coord i| ≤ 2 * B / N := by
    have hi := (dist_pi_le_iff (by positivity : 0 ≤ 2 * B / (N : ℝ))).mp hk i
    have hj : reindex.symm j = k := reindex.symm_apply_apply k
    have hci : e.repr (centers j).coord i = uniformBoxGrid B N k i := by
      simpa only [Basis.equivFun_apply, hj] using congrFun (hcenters j) i
    have hgi : e.repr g.coord i = v i := by
      simpa only [Basis.equivFun_apply] using congrFun hgv i
    simpa only [Real.dist_eq, ← hci, ← hgi, abs_sub_comm] using hi
  have herror : (K : ℝ) * (2 * B / N) ≤ r / 2 := boxCoverMeshCount_error K (by linarith)
  have hsmall (i) : |e.repr ((centers j)⁻¹ * g).coord i| ≤ r / 2 :=
    (inv_mul_coordinates_bound e c hstructure hc (centers j) g hB
      (by positivity) (hcentersB j) hgB hdiff i).trans herror
  refine ⟨j, basisHomeomorph e ((centers j)⁻¹ * g), hsmall, ?_⟩
  simp only [Homeomorph.symm_apply_apply, mul_inv_cancel_left]
  exact hvx

theorem finite_quotient_coordinate_chart_cover
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l)
    (B : ℝ) (hB : 1 ≤ B)
    (hrep : ∀ g : NilpotentLieBCHGroup L s hnil, ∃ z,
      (∀ i, |e.repr z.coord i| ≤ B) ∧ ∃ γ ∈ Γ, g = z * γ) :
    let r := bchInjectivityRadius s (Fintype.card ι) H l
    let K : ℝ≥0 := ⟨bchBoxCoordinateBound s (Fintype.card ι) H B,
      bchBoxCoordinateBound_nonneg _ _ _ (by linarith)⟩
    let n := (boxCoverMeshCount B K (r / 2) + 1) ^ Fintype.card ι
    ∃ centers : Fin n → NilpotentLieBCHGroup L s hnil,
      (∀ j i, |e.repr (centers j).coord i| ≤ B) ∧
      ∀ x : NilpotentLieBCHGroup L s hnil ⧸ Γ, ∃ j,
        x ∈ (quotientCoordinateChart e c hstructure hc Γ l hl hgrid (centers j)).target := by
  let r := bchInjectivityRadius s (Fintype.card ι) H l
  have hr : 0 < r := bchInjectivityRadius_pos _ _ _ _
  obtain ⟨centers, hcenters, hcover⟩ :=
    finite_quotient_coordinate_cover e c hstructure hc Γ B hB hrep r hr
  refine ⟨centers, hcenters, ?_⟩
  intro x
  obtain ⟨j, u, hu, heq⟩ := hcover x
  refine ⟨j, ?_⟩
  rw [quotientCoordinateChart_target]
  exact ⟨u, fun i => (hu i).trans_lt (by linarith), heq⟩

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module _root_.Set Manifold
open scoped Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem quotient_chart_transition_mem_contDiffGroupoid
    (e : Basis ι ℝ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (z w : NilpotentLieBCHGroup L s hnil) (φ ψ : OpenPartialHomeomorph (ι → ℝ) (_ ⧸ Γ))
    (hφ : ∀ v, φ v = QuotientGroup.mk (z * (basisHomeomorph e).symm v))
    (hψ : ∀ v, ψ v = QuotientGroup.mk (w * (basisHomeomorph e).symm v)) (n : ℕ∞ω) :
    φ.trans ψ.symm ∈ contDiffGroupoid n 𝓘(ℝ, ι → ℝ) := by
  simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
    preimage_id, range_id, inter_univ]
  constructor
  · exact contDiffOn_quotient_chart_transition e Γ z w φ ψ hφ hψ n
  · exact contDiffOn_quotient_chart_transition e Γ w z ψ φ hψ hφ n

theorem quotient_chart_mem_maximalAtlas
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l)
    (z : NilpotentLieBCHGroup L s hnil) (φ : OpenPartialHomeomorph (ι → ℝ) (_ ⧸ Γ))
    (hφ : ∀ v, φ v = QuotientGroup.mk (z * (basisHomeomorph e).symm v)) (n : ℕ∞ω) :
    letI := quotientChartedSpace e c hstructure hc Γ l hl hgrid
    φ.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, ι → ℝ) n (NilpotentLieBCHGroup L s hnil ⧸ Γ) := by
  let := quotientChartedSpace e c hstructure hc Γ l hl hgrid
  intro ψ hψ
  obtain ⟨w, rfl⟩ := hψ
  constructor
  · simpa only [OpenPartialHomeomorph.symm_symm] using
      quotient_chart_transition_mem_contDiffGroupoid e Γ z w φ
        (quotientCoordinateChart e c hstructure hc Γ l hl hgrid w) hφ
        (quotientCoordinateChart_apply e c hstructure hc Γ l hl hgrid w) n
  · simpa only [OpenPartialHomeomorph.symm_symm] using
      quotient_chart_transition_mem_contDiffGroupoid e Γ w z
        (quotientCoordinateChart e c hstructure hc Γ l hl hgrid w) φ
        (quotientCoordinateChart_apply e c hstructure hc Γ l hl hgrid w) hφ n

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open scoped NNReal

theorem exists_bch_chart_cover_exp_bound (s C₀ : ℕ) (hC₀ : 2 ≤ C₀) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ (d H l : ℕ) (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      let B := Real.exp ((p + C₀) ^ C₀)
      let r := bchInjectivityRadius s d H l
      let K : ℝ≥0 := ⟨bchBoxCoordinateBound s d H B,
        bchBoxCoordinateBound_nonneg _ _ _ (Real.exp_nonneg _)⟩
      (((boxCoverMeshCount B K (r / 2) + 1) ^ d : ℕ) : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
      B ≤ Real.exp ((p + D) ^ D) ∧ 1 / r ≤ Real.exp ((p + D) ^ D) := by
  obtain ⟨C₁, hC₁, hinput⟩ := exists_bch_partition_input_exp_bound s 0 C₀ hC₀
  obtain ⟨C₂, hC₂, hradius⟩ := exists_bchInjectivityRadius_inv_exp_bound s
  let C := C₁ + C₂ + 5
  have hC : 2 ≤ C := by dsimp [C]; omega
  refine ⟨C + 5, by omega, ?_⟩
  intro d H l p hp hd hH hl
  let B := Real.exp ((p + C₀) ^ C₀)
  let r := bchInjectivityRadius s d H l
  let K : ℝ≥0 := ⟨bchBoxCoordinateBound s d H B,
    bchBoxCoordinateBound_nonneg _ _ _ (Real.exp_nonneg _)⟩
  have hr : 0 < r := bchInjectivityRadius_pos _ _ _ _
  obtain ⟨hB, hmetric, _⟩ := hinput d H p hp hd hH
  have hshift₁ := Real.exp_le_exp.mpr
    (shifted_power_self_mono (C := C₁) (D := C) hp (by omega) (by dsimp [C]; omega))
  have hBC : B ≤ Real.exp ((p + C) ^ C) := hB.trans hshift₁
  have hKC : (K : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    apply le_trans ?_ (hmetric.trans hshift₁)
    change bchBoxCoordinateBound s d H B ≤ ((d : ℝ) + 1) * bchBoxCoordinateBound s d H B
    have := bchBoxCoordinateBound_nonneg s d H (Real.exp_nonneg ((p + C₀) ^ C₀))
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hthree := metricPartition_constant_power_budget C₂ 1 hC₂ ⟨r, hr.le⟩ hp
    (by simpa only [Nat.cast_one] using Real.one_le_exp (by positivity : 0 ≤ (p + C₂) ^ C₂))
    (hradius d H l p hp hd hH hl)
  have hhalf : 1 / (r / 2) ≤ Real.exp ((p + (C₂ + 3 : ℕ)) ^ (C₂ + 3)) := by
    have ht : 3 / r ≤ Real.exp ((p + (C₂ + 3 : ℕ)) ^ (C₂ + 3)) := by
      norm_num at hthree ⊢
      exact hthree
    apply le_trans ?_ ht
    rw [show 1 / (r / 2) = 2 / r by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hr.le
  have hhalfC := hhalf.trans (Real.exp_le_exp.mpr
    (shifted_power_self_mono (C := C₂ + 3) (D := C) hp (by omega) (by dsimp [C]; omega)))
  have hfinal := Real.exp_le_exp.mpr
    (shifted_power_self_mono (C := C) (D := C + 5) hp (by omega) (by omega))
  refine ⟨?_, hBC.trans hfinal, ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_ofNat] using
      boxCoverCount_le_exp C d hC K (Real.exp_nonneg _) (by linarith) hp hd hBC hKC hhalfC
  · apply le_trans ?_ (hhalfC.trans hfinal)
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith : 0 < r / 2) (by linarith)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem half_radius_inverse_power_bound (C : ℕ) (hC : 2 ≤ C) {r p : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hri : 1 / r ≤ Real.exp ((p + C) ^ C)) :
    1 / (r / 2) ≤ Real.exp ((p + (C + 3 : ℕ)) ^ (C + 3)) := by
  have h := metricPartition_constant_power_budget C 1 hC ⟨r, hr.le⟩ hp
    (by simpa only [Nat.cast_one] using Real.one_le_exp (by positivity : 0 ≤ (p + C) ^ C)) hri
  have hthree : 3 / r ≤ Real.exp ((p + (C + 3 : ℕ)) ^ (C + 3)) := by
    norm_num at h ⊢
    exact h
  apply le_trans ?_ hthree
  rw [show 1 / (r / 2) = 2 / r by ring]
  exact div_le_div_of_nonneg_right (by norm_num) hr.le

theorem shifted_center_power_bound (A B : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    ((p + A) + B) ^ B ≤ (p + (A + B + 2 : ℕ)) ^ (A + B + 2) := by
  have hbase : (p + A) + B ≤ p + (A + B + 2 : ℕ) := by push_cast; linarith
  apply (pow_le_pow_left₀ (by positivity) hbase B).trans
  exact pow_le_pow_right₀
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) B]) (by omega)

theorem exists_bch_flexible_cover_exp_bound (s C₀ Cᵣ : ℕ) (hC₀ : 2 ≤ C₀) (hCᵣ : 2 ≤ Cᵣ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ (d H : ℕ) (p r : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      0 < r → 1 / r ≤ Real.exp ((p + Cᵣ) ^ Cᵣ) →
      let B := Real.exp ((p + C₀) ^ C₀)
      let K : ℝ≥0 := ⟨bchBoxCoordinateBound s d H B,
        bchBoxCoordinateBound_nonneg _ _ _ (Real.exp_nonneg _)⟩
      (((boxCoverMeshCount B K (r / 2) + 1) ^ d : ℕ) : ℝ) ≤ Real.exp ((p + D) ^ D) := by
  obtain ⟨C₁, hC₁, hinput⟩ := exists_bch_partition_input_exp_bound s 0 C₀ hC₀
  let C := C₁ + Cᵣ + 5
  have hC : 2 ≤ C := by dsimp [C]; omega
  refine ⟨C + 5, by omega, ?_⟩
  intro d H p r hp hd hH hr hri
  let B := Real.exp ((p + C₀) ^ C₀)
  let K : ℝ≥0 := ⟨bchBoxCoordinateBound s d H B,
    bchBoxCoordinateBound_nonneg _ _ _ (Real.exp_nonneg _)⟩
  obtain ⟨hB, hmetric, _⟩ := hinput d H p hp hd hH
  have hshift := Real.exp_le_exp.mpr
    (shifted_power_self_mono (C := C₁) (D := C) hp (by omega) (by dsimp [C]; omega))
  have hBC := hB.trans hshift
  have hKC : (K : ℝ) ≤ Real.exp ((p + C) ^ C) :=
    (bchBoxCoordinateBound_le_bchBoxMetricConstant s d H ⟨B, Real.exp_nonneg _⟩).trans
      (hmetric.trans hshift)
  have hhalf := (half_radius_inverse_power_bound Cᵣ hCᵣ hr hp hri).trans
    (Real.exp_le_exp.mpr (shifted_power_self_mono (C := Cᵣ + 3) (D := C)
      hp (by omega) (by dsimp [C]; omega)))
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    boxCoverCount_le_exp C d hC K (Real.exp_nonneg _) (by linarith) hp hd hBC hKC hhalf

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem exists_realification_finite_atlas_exp_bound (s : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ),
      0 < l → scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ →
      bchSubgroupCoordinates e Γ ⊆ denominatorGrid l →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      let G := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)
      let ΓR : Subgroup G := Γ.map NilpotentLieBCHGroup.realificationHom
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 / r ≤ Real.exp ((p + D) ^ D) ∧
        ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
        ∃ centers : Fin n → G, ∃ φ : Fin n → OpenPartialHomeomorph (ι → ℝ) (G ⧸ ΓR),
          (∀ j i, |(e.baseChange ℝ).repr (centers j).coord i| ≤ Real.exp ((p + D) ^ D)) ∧
          (∀ j v, φ j v = (QuotientGroup.mk
            (centers j * (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm v) : G ⧸ ΓR)) ∧
          (∀ j, (φ j).source = {v | ∀ i, |v i| < r}) ∧
          (∀ x : G ⧸ ΓR, ∃ j, x ∈ (φ j).target) := by
  obtain ⟨C₀, hC₀, hrep⟩ := exists_realification_representatives_exp_bound s
  obtain ⟨D, hD, hbudget⟩ := exists_bch_chart_cover_exp_bound s C₀ hC₀
  refine ⟨D, hD, ?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H p hl hinner houter hc hp hd hH hlp
  let ΓR := Γ.map NilpotentLieBCHGroup.realificationHom
  have hgrid := NilpotentLieBCHGroup.realification_subgroup_grid e Γ l houter
  have hstructure := fun i j k => (realLieBasis_structure e i j k).symm
  let B := Real.exp ((p + C₀) ^ C₀)
  have hB : 1 ≤ B := Real.one_le_exp (by positivity)
  obtain ⟨hn, hBbound, hrbound⟩ := hbudget (Fintype.card ι) H l p hp hd hH hlp
  obtain ⟨centers, hcenters, hcover⟩ :=
    NilpotentLieBCHGroup.finite_quotient_coordinate_chart_cover
      (e.baseChange ℝ) (lieStructureConstants e) hstructure hc ΓR l hl hgrid B hB
      (hrep e hnil Γ l H p hl hinner hc hp hd hH hlp)
  refine ⟨bchInjectivityRadius s (Fintype.card ι) H l,
    bchInjectivityRadius_pos _ _ _ _, bchInjectivityRadius_le_one _ _ _ _, hrbound,
    _, by positivity, hn, centers,
    (fun j => NilpotentLieBCHGroup.quotientCoordinateChart (e.baseChange ℝ) (lieStructureConstants e)
      hstructure hc ΓR l hl hgrid (centers j)), ?_, ?_, ?_, hcover⟩
  · exact fun j i => (hcenters j i).trans hBbound
  · exact fun j => NilpotentLieBCHGroup.quotientCoordinateChart_apply _ _ _ _ _ _ _ _ (centers j)
  · exact fun j => NilpotentLieBCHGroup.quotientCoordinateChart_source _ _ _ _ _ _ _ _ (centers j)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.OrbitBasepointNormalization
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

noncomputable def constantPolynomialOrbit (a : F.Group) : F.PolynomialOrbit w :=
  F.adaptedBCHToOrbit w (F.adaptedConstantGroupHom w a)

theorem polynomialOrbitEval_constant (a : F.Group) (x : σ → ℤ) :
    F.polynomialOrbitEval w x (F.constantPolynomialOrbit w a) = a := by
  apply NilpotentLieBCHGroup.ext
  change eval (fun i => (x i : ℚ)) (monomial 0 a.coord) = a.coord
  rw [eval_monomial, Finsupp.prod_zero_index, one_smul]

noncomputable def normalizePolynomialOrbit (g : F.PolynomialOrbit w) (a γ : F.Group) :
    F.PolynomialOrbit w :=
  F.constantPolynomialOrbit w a⁻¹ * g * F.constantPolynomialOrbit w γ⁻¹

theorem normalizePolynomialOrbit_eval (g : F.PolynomialOrbit w) (a γ : F.Group)
    (x : σ → ℤ) :
    F.polynomialOrbitEval w x (F.normalizePolynomialOrbit w g a γ) =
      a⁻¹ * F.polynomialOrbitEval w x g * γ⁻¹ := by
  simp only [normalizePolynomialOrbit, map_mul, polynomialOrbitEval_constant]

theorem normalizePolynomialOrbit_zero (g : F.PolynomialOrbit w) (a γ : F.Group)
    (hg : F.polynomialOrbitEval w 0 g = a * γ) :
    F.polynomialOrbitEval w 0 (F.normalizePolynomialOrbit w g a γ) = 1 := by
  rw [normalizePolynomialOrbit_eval, hg]
  simp

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RealifiedFiltrationLattices
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem realification_subgroup_eq_realificationSubgroup (i : ℕ) :
    F.realification.subgroup i =
      NilpotentLieBCHGroup.realificationSubgroup (hnil := F.lowerCentralSeries_eq_bot)
        (F.layerIdeal i).toLieSubalgebra := by
  ext g
  rfl

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem realification_layer_lattice_closed_discrete (e : Basis ι ℚ L)
    (Γ : Subgroup F.Group) (l : ℕ) (hl : 0 < l)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) (i : ℕ) :
    let Λ := (Γ.map NilpotentLieBCHGroup.realificationHom).comap (F.realification.subgroup i).subtype
    IsClosed (Λ : Set (F.realification.subgroup i)) ∧ IsDiscrete (Λ : Set (F.realification.subgroup i)) := by
  rw [F.realification_subgroup_eq_realificationSubgroup]
  exact NilpotentLieBCHGroup.realificationSubgroup_lattice_closed_discrete e
    (F.layerIdeal i).toLieSubalgebra Γ l hl houter

omit [T2Space (ℝ ⊗[ℚ] L)] in
theorem realification_layer_lattice_cocompact (e : Basis ι ℚ L)
    (Γ : Subgroup F.Group) (l : ℕ) (hl : 0 < l)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) (i : ℕ) :
    CompactSpace (F.realification.subgroup i ⧸
      (Γ.map NilpotentLieBCHGroup.realificationHom).comap (F.realification.subgroup i).subtype) := by
  rw [F.realification_subgroup_eq_realificationSubgroup]
  exact NilpotentLieBCHGroup.realificationSubgroup_lattice_cocompact e
    (F.layerIdeal i).toLieSubalgebra Γ l hl hinner houter

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.TotalDegreeSplitDownsets
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open scoped BigOperators

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem totalDegree_zero_layer : F.layer 0 = ⊤ := by
  apply top_unique
  rw [← F.one_eq_top]
  exact F.antitone (Nat.zero_le 1)

noncomputable def totalDegreeMultifiltration (σ : Type*) [Fintype σ] [Nonempty σ] :
    MultidegreeLieFiltration σ L s (fun _ => s) := by
  classical
  exact {
    ordinary := F
    layer := fun a => F.layer (∑ i, a i)
    antitone := fun _ _ h => F.antitone (Finset.sum_le_sum fun i _ => h i)
    zero_eq_top := by simpa only [Pi.zero_apply, Finset.sum_const_zero] using F.totalDegree_zero_layer
    lie_mem := by
      intro a b x y hx hy
      simpa only [Pi.add_apply, Finset.sum_add_distrib] using F.lie_mem hx hy
    terminal := by
      intro a ha
      change ¬∀ i, a i ≤ s at ha
      push Not at ha
      obtain ⟨i, hi⟩ := ha
      have hsum : a i ≤ ∑ j, a j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
      exact F.layer_eq_bot_above_step (hi.trans_le hsum)
    degree_eq := by
      intro n
      apply le_antisymm
      · let i : σ := Classical.choice (inferInstance : Nonempty σ)
        let a : σ → ℕ := Pi.single i n
        have hsum : ∑ j, a j = n := by simp [a]
        apply le_iSup_of_le a
        apply le_iSup_of_le (show n ≤ ∑ j, a j by omega)
        rw [hsum]
      · apply iSup_le
        intro a
        apply iSup_le
        intro ha
        exact F.antitone ha }

theorem totalDegreeMultifiltration_layer (σ : Type*) [Fintype σ] [Nonempty σ]
    (a : σ → ℕ) : (F.totalDegreeMultifiltration σ).layer a = F.layer (∑ i, a i) := rfl

theorem totalDegreeMultifiltration_real_layer (σ : Type*) [Fintype σ] [Nonempty σ]
    (a : σ → ℕ) :
    (F.totalDegreeMultifiltration σ).realification.layer a =
      F.realification.layer (∑ i, a i) := rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped BigOperators TensorProduct

variable {σ L : Type*} [Fintype σ] [Nonempty σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} (F : NilpotentLieFiltration L s)

theorem totalDegree_adapted (g : F.PolynomialOrbit (fun _ : σ => 1)) :
    (F.totalDegreeMultifiltration σ).Adapted g.log := by
  intro a
  change coefficients g.log a ∈ F.layer (∑ i, a i)
  simpa only [Finsupp.weight_eq_sum, smul_eq_mul, mul_one] using
    (F.adapted_iff_coefficients (fun _ : σ => 1) g.log).mp g.adapted a

noncomputable def totalDegreeOrbit (g : F.PolynomialOrbit (fun _ : σ => 1)) :
    (F.totalDegreeMultifiltration σ).PolynomialOrbit :=
  (F.totalDegreeMultifiltration σ).polynomialOrbitOfLog g.log (F.totalDegree_adapted g)

theorem totalDegreeOrbit_eval (g : F.PolynomialOrbit (fun _ : σ => 1)) (x : σ → ℤ) :
    (F.totalDegreeMultifiltration σ).polynomialOrbitEval x (F.totalDegreeOrbit g) =
      F.polynomialOrbitEval (fun _ : σ => 1) x g := rfl

theorem real_totalDegree_adapted (g : F.realification.PolynomialOrbit (fun _ : σ => 1)) :
    (F.totalDegreeMultifiltration σ).realification.Adapted g.log := by
  intro a
  change coefficients g.log a ∈ F.realification.layer (∑ i, a i)
  simpa only [Finsupp.weight_eq_sum, smul_eq_mul, mul_one] using
    (F.realification.adapted_iff_coefficients (fun _ : σ => 1) g.log).mp g.adapted a

noncomputable def realTotalDegreeOrbit (g : F.realification.PolynomialOrbit (fun _ : σ => 1)) :
    (F.totalDegreeMultifiltration σ).realification.PolynomialOrbit :=
  (F.totalDegreeMultifiltration σ).realification.polynomialOrbitOfLog g.log
    (F.real_totalDegree_adapted g)

theorem realTotalDegreeOrbit_eval (g : F.realification.PolynomialOrbit (fun _ : σ => 1))
    (x : σ → ℤ) :
    (F.totalDegreeMultifiltration σ).realification.polynomialOrbitEval x (F.realTotalDegreeOrbit g) =
      F.realification.polynomialOrbitEval (fun _ : σ => 1) x g := rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open scoped BigOperators

def totalDegreeSplitBound (s : ℕ) (b : Bool) : Fin 2 → ℕ :=
  ![if b then s else 0, if b then s - 1 else s]

def totalDegreeSplitDownset (s : ℕ) (b : Bool) : Set (Fin 2 →₀ ℕ) :=
  {a | ∀ i, a i ≤ totalDegreeSplitBound s b i}

theorem totalDegreeSplitBound_le (s : ℕ) (b : Bool) :
    totalDegreeSplitBound s b ≤ fun _ => s := by
  intro i
  fin_cases i <;> cases b <;> simp [totalDegreeSplitBound]

theorem totalDegreeSplitDownset_lower (s : ℕ) (b : Bool) :
    IsLowerSet (totalDegreeSplitDownset s b) :=
  fun _ _ hab hb i => (hab i).trans (hb i)

theorem mem_totalDegreeSplitDownset_false (s : ℕ) (a : Fin 2 →₀ ℕ) :
    a ∈ totalDegreeSplitDownset s false ↔ a 0 = 0 ∧ a 1 ≤ s := by
  simp [totalDegreeSplitDownset, totalDegreeSplitBound, Fin.forall_fin_two]

theorem mem_totalDegreeSplitDownset_true (s : ℕ) (a : Fin 2 →₀ ℕ) :
    a ∈ totalDegreeSplitDownset s true ↔ a 0 ≤ s ∧ a 1 ≤ s - 1 := by
  simp [totalDegreeSplitDownset, totalDegreeSplitBound, Fin.forall_fin_two]

theorem totalDegreeSplitDownset_covers (s : ℕ) (a : Fin 2 →₀ ℕ)
    (ha : (∑ i, a i) ≤ s) :
    a ∈ totalDegreeSplitDownset s false ∪ totalDegreeSplitDownset s true := by
  rw [Fin.sum_univ_two] at ha
  by_cases hzero : a 0 = 0
  · exact Or.inl ((mem_totalDegreeSplitDownset_false s a).mpr ⟨hzero, by omega⟩)
  · exact Or.inr ((mem_totalDegreeSplitDownset_true s a).mpr ⟨by omega, by omega⟩)

theorem totalDegreeSplitDownset_terminal {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} (F : NilpotentLieFiltration L s) (a : Fin 2 →₀ ℕ)
    (ha : a ∉ totalDegreeSplitDownset s false ∪ totalDegreeSplitDownset s true) :
    (F.totalDegreeMultifiltration (Fin 2)).layer (fun i => a i) = ⊥ := by
  apply F.layer_eq_bot_above_step
  exact Nat.lt_of_not_ge (fun h => ha (totalDegreeSplitDownset_covers s a h))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NiltestBasepointNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem basis_reindex_equivFun_symm (b : Basis ι ℚ L) (e : ι ≃ κ) (x : κ → ℚ) :
    (b.reindex e).equivFun.symm x = b.equivFun.symm (fun i => x (e i)) := by
  apply b.equivFun.injective
  funext i
  rw [LinearEquiv.apply_symm_apply]
  have h := congrFun ((b.reindex e).equivFun.apply_symm_apply x) (e i)
  simpa only [Basis.equivFun_apply, Basis.repr_reindex_apply,
    Equiv.symm_apply_apply] using h

theorem bchSubgroupCoordinates_reindex (b : Basis ι ℚ L) (e : ι ≃ κ)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (x : κ → ℚ) :
    x ∈ bchSubgroupCoordinates (b.reindex e) Γ ↔
      (fun i => x (e i)) ∈ bchSubgroupCoordinates b Γ := by
  unfold bchSubgroupCoordinates
  simp only [Set.mem_ofPred_eq, basis_reindex_equivFun_symm]

theorem bchSubgroup_inner_grid_reindex (b : Basis ι ℚ L) (e : ι ≃ κ)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) {N : ℕ}
    (h : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ) :
    scaledIntegerGrid N ⊆ bchSubgroupCoordinates (b.reindex e) Γ := by
  rintro x ⟨z, rfl⟩
  apply (bchSubgroupCoordinates_reindex b e Γ _).mpr
  exact h ⟨fun i => z (e i), rfl⟩

theorem bchSubgroup_outer_grid_reindex (b : Basis ι ℚ L) (e : ι ≃ κ)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) {N : ℕ}
    (h : bchSubgroupCoordinates b Γ ⊆ denominatorGrid N) :
    bchSubgroupCoordinates (b.reindex e) Γ ⊆ denominatorGrid N := by
  intro x hx
  obtain ⟨z, hz⟩ := h ((bchSubgroupCoordinates_reindex b e Γ x).mp hx)
  refine ⟨fun i => z (e.symm i), fun i => ?_⟩
  simpa only [Pi.smul_apply, Equiv.apply_symm_apply] using hz (e.symm i)

omit [Fintype ι] [Fintype κ] in
theorem basis_reindex_span_weights (b : Basis ι ℚ L) (e : ι ≃ κ)
    (w : ι → ℕ) (j : ℕ) :
    Submodule.span ℚ ((b.reindex e) '' {i | j ≤ w (e.symm i)}) =
      Submodule.span ℚ (b '' {i | j ≤ w i}) := by
  congr 1
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨e.symm i, hi, (Basis.reindex_apply b e i).symm⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨e i, ?_, ?_⟩
    · simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using hi
    · simp only [Basis.reindex_apply, Equiv.symm_apply_apply]

omit [Fintype ι] [Fintype κ] in
theorem lieStructureConstants_reindex (b : Basis ι ℚ L) (e : ι ≃ κ) (i j k : κ) :
    lieStructureConstants (b.reindex e) i j k =
      lieStructureConstants b (e.symm i) (e.symm j) (e.symm k) := by
  simp only [lieStructureConstants, Basis.reindex_apply, Basis.repr_reindex_apply]

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module _root_.Set Manifold
open scoped Manifold ContDiff Topology

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
  (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
  (hc : ∀ i j k, RationalHeightLE (c i j k) H)
  (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
  (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l)

theorem contMDiff_of_quotient_pullback
    {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace N] [ChartedSpace E' N] (n : ℕ∞ω)
    (F : (NilpotentLieBCHGroup L s hnil ⧸ Γ) → N) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := quotientChartedSpace e c hstructure hc Γ l hl hgrid
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E') n
      (fun g : NilpotentLieBCHGroup L s hnil => F (QuotientGroup.mk g)) →
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E') n F := by
  let := basisChartedSpace (hnil := hnil) e
  let := lieGroup_basis (hnil := hnil) e n
  let := quotientChartedSpace e c hstructure hc Γ l hl hgrid
  let := isManifold_quotient e c hstructure hc Γ l hl hgrid n
  intro hF x
  let z := x.out
  let φ := quotientCoordinateChart e c hstructure hc Γ l hl hgrid z
  have hx : x ∈ φ.target := by
    simpa only [z, QuotientGroup.out_eq'] using quotientCoordinateChart_center_mem e c hstructure hc Γ l hl hgrid z
  have hφ : φ.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, ι → ℝ) n (_ ⧸ Γ) :=
    IsManifold.subset_maximalAtlas (quotientCoordinateChart_mem_atlas e c hstructure hc Γ l hl hgrid z)
  have hchart : ContMDiffAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n φ.symm x :=
    contMDiffAt_of_mem_maximalAtlas hφ hx
  let σ := fun y : NilpotentLieBCHGroup L s hnil ⧸ Γ => z * (basisHomeomorph e).symm (φ.symm y)
  have hσ : ContMDiffAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n σ x :=
    contMDiffAt_const.mul ((contMDiff_basisHomeomorph_symm e n).contMDiffAt.comp x hchart)
  apply (hF.contMDiffAt.comp x hσ).congr_of_eventuallyEq
  filter_upwards [φ.open_target.mem_nhds hx] with y hy
  have hq : (QuotientGroup.mk (σ y) : _ ⧸ Γ) = y :=
    (quotientCoordinateChart_apply e c hstructure hc Γ l hl hgrid z (φ.symm y)).symm.trans (φ.right_inv hy)
  change F y = F (QuotientGroup.mk (σ y))
  rw [hq]

theorem contMDiff_quotient_iff
    {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace N] [ChartedSpace E' N] (n : ℕ∞ω)
    (F : (NilpotentLieBCHGroup L s hnil ⧸ Γ) → N) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := quotientChartedSpace e c hstructure hc Γ l hl hgrid
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E') n F ↔
      ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E') n
        (fun g : NilpotentLieBCHGroup L s hnil => F (QuotientGroup.mk g)) := by
  let := basisChartedSpace (hnil := hnil) e
  let := quotientChartedSpace e c hstructure hc Γ l hl hgrid
  constructor
  · intro hF
    exact hF.comp (contMDiff_quotient_mk e c hstructure hc Γ l hl hgrid n)
  · exact contMDiff_of_quotient_pullback e c hstructure hc Γ l hl hgrid n F

theorem contMDiff_quotient_left_smul (a : NilpotentLieBCHGroup L s hnil) (n : ℕ∞ω) :
    letI := quotientChartedSpace e c hstructure hc Γ l hl hgrid
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n
      (fun x : NilpotentLieBCHGroup L s hnil ⧸ Γ => a • x) := by
  let := basisChartedSpace (hnil := hnil) e
  let := lieGroup_basis (hnil := hnil) e n
  let := quotientChartedSpace e c hstructure hc Γ l hl hgrid
  apply contMDiff_of_quotient_pullback e c hstructure hc Γ l hl hgrid n
  exact (contMDiff_quotient_mk e c hstructure hc Γ l hl hgrid n).comp
    (contMDiff_const.mul contMDiff_id)

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module
open scoped TensorProduct Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

local notation "G" => NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)

variable (e : Basis ι ℚ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
  (l : ℕ) (hl : 0 < l) (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)

@[instance_reducible]
noncomputable def realificationQuotientChartedSpace :
    ChartedSpace (ι → ℝ) (G ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) :=
  NilpotentLieBCHGroup.quotientChartedSpace (e.baseChange ℝ) (lieStructureConstants e)
    (fun i j k => (realLieBasis_structure e i j k).symm) hc
    (Γ.map NilpotentLieBCHGroup.realificationHom) l hl
    (NilpotentLieBCHGroup.realification_subgroup_grid e Γ l houter)

theorem isManifold_realification_quotient (n : ℕ∞ω) :
    letI := realificationQuotientChartedSpace e Γ l hl houter hc
    IsManifold 𝓘(ℝ, ι → ℝ) n (G ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) :=
  NilpotentLieBCHGroup.isManifold_quotient (e.baseChange ℝ) (lieStructureConstants e)
    (fun i j k => (realLieBasis_structure e i j k).symm) hc
    (Γ.map NilpotentLieBCHGroup.realificationHom) l hl
    (NilpotentLieBCHGroup.realification_subgroup_grid e Γ l houter) n

theorem contMDiff_realification_quotient_mk (n : ℕ∞ω) :
    letI := NilpotentLieBCHGroup.basisChartedSpace
      (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ)
    letI := realificationQuotientChartedSpace e Γ l hl houter hc
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n
      (QuotientGroup.mk : G → G ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) :=
  NilpotentLieBCHGroup.contMDiff_quotient_mk (e.baseChange ℝ) (lieStructureConstants e)
    (fun i j k => (realLieBasis_structure e i j k).symm) hc
    (Γ.map NilpotentLieBCHGroup.realificationHom) l hl
    (NilpotentLieBCHGroup.realification_subgroup_grid e Γ l houter) n

theorem contMDiff_realification_quotient_iff
    {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace N] [ChartedSpace E' N] (n : ℕ∞ω)
    (F : (G ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) → N) :
    letI := NilpotentLieBCHGroup.basisChartedSpace
      (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ)
    letI := realificationQuotientChartedSpace e Γ l hl houter hc
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E') n F ↔
      ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E') n (fun g : G => F (QuotientGroup.mk g)) :=
  NilpotentLieBCHGroup.contMDiff_quotient_iff (e.baseChange ℝ) (lieStructureConstants e)
    (fun i j k => (realLieBasis_structure e i j k).symm) hc
    (Γ.map NilpotentLieBCHGroup.realificationHom) l hl
    (NilpotentLieBCHGroup.realification_subgroup_grid e Γ l houter) n F

theorem realification_quotient_chart_mem_maximalAtlas
    (z : G) (φ : OpenPartialHomeomorph (ι → ℝ) (G ⧸ Γ.map NilpotentLieBCHGroup.realificationHom))
    (hφ : ∀ v, φ v = QuotientGroup.mk (z * (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm v))
    (n : ℕ∞ω) :
    letI := realificationQuotientChartedSpace e Γ l hl houter hc
    φ.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, ι → ℝ) n (G ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) :=
  NilpotentLieBCHGroup.quotient_chart_mem_maximalAtlas (e.baseChange ℝ) (lieStructureConstants e)
    (fun i j k => (realLieBasis_structure e i j k).symm) hc
    (Γ.map NilpotentLieBCHGroup.realificationHom) l hl
    (NilpotentLieBCHGroup.realification_subgroup_grid e Γ l houter) z φ hφ n

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped TensorProduct Manifold ContDiff

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
  {s H₁ H₂ : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}

theorem contMDiff_realificationMap_quotient
    (e : Basis ι ℚ L) (f : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (Λ : Subgroup (NilpotentLieBCHGroup M s hM))
    (hφ : Γ ≤ Λ.comap (map φ)) (l m : ℕ) (hl : 0 < l) (hm : 0 < m)
    (hΓ : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    (hΛ : bchSubgroupCoordinates f Λ ⊆ denominatorGrid m)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H₁)
    (hc' : ∀ i j k, RationalHeightLE (lieStructureConstants f i j k) H₂) (n : ℕ∞ω) :
    letI := realificationQuotientChartedSpace e Γ l hl hΓ hc
    letI := realificationQuotientChartedSpace f Λ m hm hΛ hc'
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) n
      (cosetMap (Γ.map realificationHom) (Λ.map realificationHom)
        (realificationMap (hnil := hnil) (hM := hM) φ) (realificationMap_subgroup φ Γ Λ hφ)) := by
  let := basisChartedSpace (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ)
  let := basisChartedSpace (hnil := realification_lowerCentralSeries_eq_bot hM) (f.baseChange ℝ)
  let := realificationQuotientChartedSpace e Γ l hl hΓ hc
  let := realificationQuotientChartedSpace f Λ m hm hΛ hc'
  apply (contMDiff_realification_quotient_iff e Γ l hl hΓ hc n _).mpr
  exact (contMDiff_realification_quotient_mk f Λ m hm hΛ hc' n).comp
    (contMDiff_mapReal (e.baseChange ℝ) (f.baseChange ℝ) (realificationLieHom φ) n)

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module
open scoped TensorProduct Manifold ContDiff

theorem realification_filtered_nilmanifold
    {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s H : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (Γ : Subgroup F.Group)
    (l : ℕ) (hl : 0 < l) (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) :
    letI := NilpotentLieBCHGroup.basisChartedSpace
      (hnil := F.realification.lowerCentralSeries_eq_bot) (e.baseChange ℝ)
    letI := realificationQuotientChartedSpace e Γ l hl houter hc
    let G := F.realification.Group
    let ΓR : Subgroup G := Γ.map NilpotentLieBCHGroup.realificationHom
    LieGroup 𝓘(ℝ, ι → ℝ) ω G ∧ ConnectedSpace G ∧ SimplyConnectedSpace G ∧
      Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ s ∧
      IsClosed (ΓR : Set G) ∧ IsDiscrete (ΓR : Set G) ∧ CompactSpace (G ⧸ ΓR) ∧
      IsManifold 𝓘(ℝ, ι → ℝ) ω (G ⧸ ΓR) ∧
      ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) ω (QuotientGroup.mk : G → G ⧸ ΓR) ∧
      F.realification.subgroup 1 = ⊤ ∧ F.realification.subgroup (s + 1) = ⊥ ∧
      Antitone F.realification.subgroup ∧
      (∀ i j (a b : G), a ∈ F.realification.subgroup i → b ∈ F.realification.subgroup j →
        a * b * a⁻¹ * b⁻¹ ∈ F.realification.subgroup (i + j)) ∧
      ∀ i, IsClosed (F.realification.subgroup i : Set G) ∧ (F.realification.subgroup i).Normal ∧
        ConnectedSpace (F.realification.subgroup i) ∧ SimplyConnectedSpace (F.realification.subgroup i) ∧
        let Λ := ΓR.comap (F.realification.subgroup i).subtype
        IsClosed (Λ : Set (F.realification.subgroup i)) ∧ IsDiscrete (Λ : Set (F.realification.subgroup i)) ∧
          CompactSpace (F.realification.subgroup i ⧸ Λ) := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  let := NilpotentLieBCHGroup.basisChartedSpace
    (hnil := F.realification.lowerCentralSeries_eq_bot) (e.baseChange ℝ)
  let := realificationQuotientChartedSpace e Γ l hl houter hc
  have hlattice := NilpotentLieBCHGroup.realification_subgroup_closed_discrete e Γ l hl houter
  refine ⟨NilpotentLieBCHGroup.lieGroup_basis (e.baseChange ℝ) ω, inferInstance, inferInstance,
    F.realification.isNilpotentGroup, F.realification.nilpotencyClass_le, hlattice.1, hlattice.2,
    compactSpace_realification_quotient e Γ l hl hinner,
    isManifold_realification_quotient e Γ l hl houter hc ω,
    contMDiff_realification_quotient_mk e Γ l hl houter hc ω,
    F.realification.subgroup_one, F.realification.subgroup_terminal, ?_, ?_, ?_⟩
  · intro i j hij g hg
    exact F.realification.antitone hij hg
  · intro i j a b ha hb
    exact F.realification.commutator_mem ha hb
  · intro i
    have hconn := F.realification_subgroup_connected_simplyConnected i
    have hdisc := F.realification_layer_lattice_closed_discrete e Γ l hl houter i
    exact ⟨F.realification_subgroup_closed i, F.realification.subgroup_normal i,
      hconn.1, hconn.2, hdisc.1, hdisc.2, F.realification_layer_lattice_cocompact e Γ l hl hinner houter i⟩

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable (L : Type*) [LieRing L] [LieAlgebra ℚ L]

structure RationalFilteredNilmanifold (s d : ℕ) where
  filtration : NilpotentLieFiltration L s
  basis : Basis (Fin d) ℚ L
  layerBasis : ∀ i : Fin (s + 1),
    Basis (Fin (Module.finrank ℚ (filtration.layer (i.val + 1)))) ℚ (filtration.layer (i.val + 1))
  lattice : Subgroup filtration.Group
  grid : ℕ
  grid_pos : 0 < grid
  inner_grid : scaledIntegerGrid grid ⊆ bchSubgroupCoordinates basis lattice
  outer_grid : bchSubgroupCoordinates basis lattice ⊆ denominatorGrid grid

noncomputable def rationalLogHeight (q : ℚ) : ℝ :=
  Real.log (max (q.num.natAbs : ℝ) (q.den : ℝ))

namespace RationalFilteredNilmanifold

variable {L} {s d : ℕ} (D : RationalFilteredNilmanifold L s d)

abbrev RealGroup := D.filtration.realification.Group

noncomputable def realLattice : Subgroup D.RealGroup :=
  D.lattice.map NilpotentLieBCHGroup.realificationHom

abbrev Space : Type _ := D.RealGroup ⧸ D.realLattice

def GeometryComplexityLE (p : ℝ) : Prop :=
  (d : ℝ) ≤ p ∧ (D.grid : ℝ) ≤ Real.exp p ∧
  (∀ i j k, rationalLogHeight (lieStructureConstants D.basis i j k) ≤ p) ∧
  (∀ i j k, rationalLogHeight (D.basis.repr (D.layerBasis i j) k) ≤ p)

theorem GeometryComplexityLE.mono {p q : ℝ} (hp : D.GeometryComplexityLE p) (hpq : p ≤ q) :
    D.GeometryComplexityLE q :=
  ⟨hp.1.trans hpq, hp.2.1.trans (Real.exp_le_exp.mpr hpq),
    fun i j k => (hp.2.2.1 i j k).trans hpq,
    fun i j k => (hp.2.2.2 i j k).trans hpq⟩

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

@[instance_reducible]
noncomputable def metricSpace : MetricSpace D.Space :=
  realificationQuotientMetricSpace D.basis D.lattice D.grid D.grid_pos D.outer_grid

theorem space_compact : CompactSpace D.Space :=
  compactSpace_realification_quotient D.basis D.lattice D.grid D.grid_pos D.inner_grid

theorem realLattice_closed_discrete :
    IsClosed (D.realLattice : Set D.RealGroup) ∧ IsDiscrete (D.realLattice : Set D.RealGroup) :=
  NilpotentLieBCHGroup.realification_subgroup_closed_discrete
    D.basis D.lattice D.grid D.grid_pos D.outer_grid

omit [T2Space (ℝ ⊗[ℚ] L)] in
theorem layer_lattice_cocompact (i : ℕ) :
    CompactSpace (D.filtration.realification.subgroup i ⧸
      D.realLattice.comap (D.filtration.realification.subgroup i).subtype) :=
  D.filtration.realification_layer_lattice_cocompact
    D.basis D.lattice D.grid D.grid_pos D.inner_grid D.outer_grid i

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d) (hD : D.filtration.layer (s + 1) = ⊥)

noncomputable def dropTop : RationalFilteredNilmanifold L s d where
  filtration := D.filtration.dropTop hD
  basis := D.basis
  layerBasis i := D.layerBasis ⟨i.val, by omega⟩
  lattice := D.lattice.map (NilpotentLieBCHGroup.changeStep D.filtration.lowerCentralSeries_eq_bot
    (D.filtration.dropTop hD).lowerCentralSeries_eq_bot).toMonoidHom
  grid := D.grid
  grid_pos := D.grid_pos
  inner_grid := by
    rw [bchSubgroupCoordinates_changeStep]
    exact D.inner_grid
  outer_grid := by
    rw [bchSubgroupCoordinates_changeStep]
    exact D.outer_grid

theorem dropTop_geometry {p : ℝ} (hp : D.GeometryComplexityLE p) :
    (D.dropTop hD).GeometryComplexityLE p :=
  ⟨hp.1, hp.2.1, hp.2.2.1, fun i j k => hp.2.2.2 ⟨i.val, by omega⟩ j k⟩

theorem dropTop_lattice_back :
    (D.dropTop hD).lattice ≤ D.lattice.comap
      (NilpotentLieBCHGroup.mapOfSteps
        (hL := (D.filtration.dropTop hD).lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L)) := by
  intro g hg
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hg
  exact hx

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L s d)

structure Niltest (w : σ → ℕ) where
  orbit : D.filtration.realification.PolynomialOrbit w
  observable : D.Space → ℂ
  normBound : ℝ≥0
  lipBound : ℝ≥0
  norm_le : ∀ x, ‖observable x‖ ≤ normBound
  lipschitz : letI := D.metricSpace; LipschitzWith lipBound observable

namespace Niltest

variable {D} {w : σ → ℕ}

noncomputable def const (D : RationalFilteredNilmanifold L s d) (w : σ → ℕ) (c : ℂ) :
    D.Niltest w where
  orbit := 1
  observable := fun _ => c
  normBound := ‖c‖₊
  lipBound := 0
  norm_le _ := le_rfl
  lipschitz := by
    let := D.metricSpace
    exact LipschitzWith.const c

noncomputable def eval (T : D.Niltest w) (x : σ → ℤ) : ℂ :=
  T.observable (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x T.orbit))

@[simp] theorem eval_const (D : RationalFilteredNilmanifold L s d)
    (w : σ → ℕ) (c : ℂ) (x : σ → ℤ) : (const D w c).eval x = c := rfl

theorem norm_eval_le (T : D.Niltest w) (x : σ → ℤ) : ‖T.eval x‖ ≤ T.normBound :=
  T.norm_le _

noncomputable def evalCyclic (T : D.Niltest w) (N : ℕ) [NeZero N] (x : σ → ZMod N) : ℂ :=
  T.eval (fun i => ((x i).val : ℤ))

theorem evalCyclic_natCast (T : D.Niltest w) (N : ℕ) [NeZero N]
    (x : σ → ℕ) (hx : ∀ i, x i < N) :
    T.evalCyclic N (fun i => (x i : ZMod N)) = T.eval (fun i => (x i : ℤ)) := by
  simp only [evalCyclic, ZMod.val_natCast_of_lt (hx _)]

theorem norm_evalCyclic_le (T : D.Niltest w) (N : ℕ) [NeZero N] (x : σ → ZMod N) :
    ‖T.evalCyclic N x‖ ≤ T.normBound := T.norm_eval_le _

def ComplexityLE (T : D.Niltest w) (p : ℝ) : Prop :=
  D.GeometryComplexityLE p ∧ Real.log (2 + (T.normBound : ℝ) + (T.lipBound : ℝ)) ≤ p

theorem ComplexityLE.mono {T : D.Niltest w} {p q : ℝ}
    (hp : T.ComplexityLE p) (hpq : p ≤ q) : T.ComplexityLE q :=
  ⟨GeometryComplexityLE.mono D hp.1 hpq, hp.2.trans hpq⟩

theorem observable_budget {T : D.Niltest w} {p : ℝ} (hp : T.ComplexityLE p) :
    2 + (T.normBound : ℝ) + (T.lipBound : ℝ) ≤ Real.exp p := by
  have hpos : 0 < 2 + (T.normBound : ℝ) + (T.lipBound : ℝ) := by positivity
  simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr hp.2

theorem eval_budget {T : D.Niltest w} {p : ℝ} (hp : T.ComplexityLE p) (x : σ → ℤ) :
    ‖T.eval x‖ ≤ Real.exp p := by
  have h := observable_budget hp
  have hn := T.norm_eval_le x
  have hl := T.lipBound.coe_nonneg
  linarith

theorem eval_step_zero (D : RationalFilteredNilmanifold L 0 d)
    (T : D.Niltest w) (x : σ → ℤ) :
    T.eval x = T.observable (QuotientGroup.mk (1 : D.RealGroup)) := by
  unfold eval
  rw [NilpotentLieFiltration.polynomialOrbitEval_step_zero]

theorem eval_dimension_zero (D : RationalFilteredNilmanifold L s 0)
    (T : D.Niltest w) (x : σ → ℤ) :
    T.eval x = T.observable (QuotientGroup.mk (1 : D.RealGroup)) := by
  have hz (g : D.RealGroup) : g = 1 := by
    apply NilpotentLieBCHGroup.ext
    apply (D.basis.baseChange ℝ).repr.injective
    ext i
    exact Fin.elim0 i
  exact congrArg (fun g : D.RealGroup => T.observable (QuotientGroup.mk g)) (hz _)

end Niltest
end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (hst : s ≤ t)

noncomputable def raisedLayerBasis (i : Fin (t + 1)) :
    Basis (Fin (Module.finrank ℚ ((D.filtration.raiseStep hst).layer (i.val + 1)))) ℚ
      ((D.filtration.raiseStep hst).layer (i.val + 1)) := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  exact if hi : i.val < s + 1 then D.layerBasis ⟨i.val, hi⟩ else
    Module.finBasis ℚ ((D.filtration.raiseStep hst).layer (i.val + 1))

theorem raisedLayerBasis_of_lt (i : Fin (t + 1)) (hi : i.val < s + 1) :
    D.raisedLayerBasis hst i = D.layerBasis ⟨i.val, hi⟩ := by
  simp [raisedLayerBasis, hi]
  rfl

noncomputable def raiseStep : RationalFilteredNilmanifold L t d where
  filtration := D.filtration.raiseStep hst
  basis := D.basis
  layerBasis := D.raisedLayerBasis hst
  lattice := D.lattice.map (NilpotentLieBCHGroup.changeStep D.filtration.lowerCentralSeries_eq_bot
    (D.filtration.raiseStep hst).lowerCentralSeries_eq_bot).toMonoidHom
  grid := D.grid
  grid_pos := D.grid_pos
  inner_grid := by
    rw [bchSubgroupCoordinates_changeStep]
    exact D.inner_grid
  outer_grid := by
    rw [bchSubgroupCoordinates_changeStep]
    exact D.outer_grid

theorem raiseStep_geometry {p : ℝ} (hD : D.GeometryComplexityLE p) :
    (D.raiseStep hst).GeometryComplexityLE p := by
  refine ⟨hD.1, hD.2.1, hD.2.2.1, ?_⟩
  intro i j k
  by_cases hi : i.val < s + 1
  · change rationalLogHeight (D.basis.repr (D.raisedLayerBasis hst i j) k) ≤ p
    rw [D.raisedLayerBasis_of_lt hst i hi]
    exact hD.2.2.2 ⟨i.val, hi⟩ j k
  · have hbot : D.filtration.layer (i.val + 1) = ⊥ :=
      D.filtration.layer_eq_bot_above_step (by omega)
    have hrank : Module.finrank ℚ ((D.filtration.raiseStep hst).layer (i.val + 1)) = 0 := by
      rw [NilpotentLieFiltration.raiseStep_layer, hbot]
      simp
    have hj := j.isLt
    change j.val < Module.finrank ℚ ((D.filtration.raiseStep hst).layer (i.val + 1)) at hj
    rw [hrank] at hj
    omega

theorem raiseStep_lattice_back :
    (D.raiseStep hst).lattice ≤ D.lattice.comap
      (NilpotentLieBCHGroup.mapOfSteps
        (hL := (D.filtration.raiseStep hst).lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L)) := by
  intro g hg
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hg
  exact hx

end Erdos3.RationalFilteredNilmanifold

end

section

open Module
open scoped BigOperators

namespace Erdos3

namespace NilpotentLieFiltration

variable {ι : Type*} {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ}

def piLayerEquiv (F : ∀ i, NilpotentLieFiltration (L i) s) (n : ℕ) :
    (∀ i, (F i).layer n) ≃ₗ[ℚ] (pi F).layer n where
  toFun x := ⟨fun i => x i, (mem_pi_layer F n _).mpr (fun i => (x i).property)⟩
  invFun x i := ⟨x.val i, (mem_pi_layer F n _).mp x.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end NilpotentLieFiltration

namespace RationalFilteredNilmanifold

variable {ι : Type*} [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

noncomputable def productFinBasis : Basis (Fin (Fintype.card (Σ i, Fin (d i)))) ℚ (∀ i, L i) :=
  (Pi.basis (fun i => (D i).basis)).reindex (Fintype.equivFin _)

noncomputable def productLayerBasis (j : Fin (s + 1)) :
    Basis (Σ i, Fin (finrank ℚ ((D i).filtration.layer (j.val + 1)))) ℚ
      ((NilpotentLieFiltration.pi (fun i => (D i).filtration)).layer (j.val + 1)) :=
  (Pi.basis (fun i => (D i).layerBasis j)).map
    (NilpotentLieFiltration.piLayerEquiv (fun i => (D i).filtration) (j.val + 1))

noncomputable def productLayerFinBasis (j : Fin (s + 1)) :
    Basis (Fin (finrank ℚ ((NilpotentLieFiltration.pi (fun i => (D i).filtration)).layer (j.val + 1)))) ℚ
      ((NilpotentLieFiltration.pi (fun i => (D i).filtration)).layer (j.val + 1)) :=
  (productLayerBasis D j).reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis (productLayerBasis D j)).symm)

theorem product_inner_grid : scaledIntegerGrid (∏ i, (D i).grid) ⊆
    bchSubgroupCoordinates (productFinBasis D)
      (piBCHSubgroup (fun i => (D i).filtration) (fun i => (D i).lattice)) := by
  classical
  apply bchSubgroup_inner_grid_reindex
  apply piBCHSubgroup_inner_grid
  intro i
  exact (scaledIntegerGrid_subset_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))).trans (D i).inner_grid

theorem product_outer_grid :
    bchSubgroupCoordinates (productFinBasis D)
      (piBCHSubgroup (fun i => (D i).filtration) (fun i => (D i).lattice)) ⊆
        denominatorGrid (∏ i, (D i).grid) := by
  classical
  apply bchSubgroup_outer_grid_reindex
  apply piBCHSubgroup_outer_grid
  intro i
  exact (D i).outer_grid.trans (denominatorGrid_subset_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))

noncomputable def pi : RationalFilteredNilmanifold (∀ i, L i) s (Fintype.card (Σ i, Fin (d i))) where
  filtration := NilpotentLieFiltration.pi (fun i => (D i).filtration)
  basis := productFinBasis D
  layerBasis := productLayerFinBasis D
  lattice := piBCHSubgroup (fun i => (D i).filtration) (fun i => (D i).lattice)
  grid := ∏ i, (D i).grid
  grid_pos := Finset.prod_pos (fun i _ => (D i).grid_pos)
  inner_grid := product_inner_grid D
  outer_grid := product_outer_grid D

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def normalizeBasepoint (T : D.Niltest w) (a γ : D.RealGroup) (A : ℝ≥0)
    (hA : letI := D.metricSpace; LipschitzWith A (fun x : D.Space => a • x)) : D.Niltest w where
  orbit := D.filtration.realification.normalizePolynomialOrbit w T.orbit a γ
  observable := fun x => T.observable (a • x)
  normBound := T.normBound
  lipBound := T.lipBound * A
  norm_le x := T.norm_le (a • x)
  lipschitz := by
    let := D.metricSpace
    exact T.lipschitz.comp hA

theorem normalizeBasepoint_normBound (T : D.Niltest w) (a γ : D.RealGroup) (A : ℝ≥0)
    (hA : letI := D.metricSpace; LipschitzWith A (fun x : D.Space => a • x)) :
    (T.normalizeBasepoint a γ A hA).normBound = T.normBound := rfl

theorem normalizeBasepoint_zero (T : D.Niltest w) (a γ : D.RealGroup) (A : ℝ≥0)
    (hA : letI := D.metricSpace; LipschitzWith A (fun x : D.Space => a • x))
    (hg : D.filtration.realification.polynomialOrbitEval w 0 T.orbit = a * γ) :
    D.filtration.realification.polynomialOrbitEval w 0 (T.normalizeBasepoint a γ A hA).orbit = 1 :=
  D.filtration.realification.normalizePolynomialOrbit_zero w T.orbit a γ hg

theorem normalizeBasepoint_eval (T : D.Niltest w) (a γ : D.RealGroup) (A : ℝ≥0)
    (hA : letI := D.metricSpace; LipschitzWith A (fun x : D.Space => a • x))
    (hγ : γ ∈ D.realLattice) (x : σ → ℤ) :
    (T.normalizeBasepoint a γ A hA).eval x = T.eval x := by
  change T.observable (a • QuotientGroup.mk
    (D.filtration.realification.polynomialOrbitEval w x
      (D.filtration.realification.normalizePolynomialOrbit w T.orbit a γ))) = _
  rw [NilpotentLieFiltration.normalizePolynomialOrbit_eval]
  simp only [MulAction.Quotient.smul_mk, smul_eq_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  exact congrArg T.observable (QuotientGroup.mk_mul_of_mem _ (D.realLattice.inv_mem hγ))

theorem normalizeBasepoint_evalCyclic (T : D.Niltest w) (a γ : D.RealGroup) (A : ℝ≥0)
    (hA : letI := D.metricSpace; LipschitzWith A (fun x : D.Space => a • x))
    (hγ : γ ∈ D.realLattice) (N : ℕ) [NeZero N] (x : σ → ZMod N) :
    (T.normalizeBasepoint a γ A hA).evalCyclic N x = T.evalCyclic N x :=
  T.normalizeBasepoint_eval a γ A hA hγ _

theorem normalizeBasepoint_complexity (T : D.Niltest w) (a γ : D.RealGroup) (A : ℝ≥0)
    (hA : letI := D.metricSpace; LipschitzWith A (fun x : D.Space => a • x))
    {p q : ℝ} (hT : T.ComplexityLE p) (hq : 0 ≤ q) (hbound : (A : ℝ) ≤ Real.exp q) :
    (T.normalizeBasepoint a γ A hA).ComplexityLE (p + q) := by
  refine ⟨hT.1.mono D (le_add_of_nonneg_right hq), ?_⟩
  change Real.log (2 + (T.normBound : ℝ) + (T.lipBound : ℝ) * A) ≤ p + q
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  have h1 : 1 ≤ Real.exp q := Real.one_le_exp hq
  calc
    _ ≤ (2 + (T.normBound : ℝ)) * Real.exp q + (T.lipBound : ℝ) * Real.exp q :=
      add_le_add (le_mul_of_one_le_right (by positivity) h1)
        (mul_le_mul_of_nonneg_left hbound T.lipBound.coe_nonneg)
    _ = (2 + (T.normBound : ℝ) + (T.lipBound : ℝ)) * Real.exp q := by ring
    _ ≤ Real.exp p * Real.exp q := mul_le_mul_of_nonneg_right (observable_budget hT) (Real.exp_nonneg _)
    _ = _ := (Real.exp_add _ _).symm

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ControlledProductReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {α : Type*} {M : α → Type*} [∀ a, LieRing (M a)]
  [∀ a, LieAlgebra ℚ (M a)]
  {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem realification_liePiEval_liePiMap (φ : ∀ a, L →ₗ⁅ℚ⁆ M a)
    (x : ℝ ⊗[ℚ] L) (a : α) :
    realificationLieHom (liePiEval a) (realificationLieHom (liePiMap φ) x) =
      realificationLieHom (φ a) x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

variable [Fintype α] {κ : α → Type*}

theorem realification_pi_basis_repr (f : ∀ a, Basis (κ a) ℚ (M a))
    (x : ℝ ⊗[ℚ] (∀ a, M a)) (a : α) (i : κ a) :
    ((Pi.basis f).baseChange ℝ).repr x ⟨a, i⟩ =
      ((f a).baseChange ℝ).repr (realificationLieHom (liePiEval a) x) i := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => simp only [realificationLieHom_tmul, Basis.baseChange_repr_tmul,
      Pi.basis_repr, liePiEval_apply]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem realification_liePiMap_eq_zero_iff (f : ∀ a, Basis (κ a) ℚ (M a))
    (φ : ∀ a, L →ₗ⁅ℚ⁆ M a) (x : ℝ ⊗[ℚ] L) :
    realificationLieHom (liePiMap φ) x = 0 ↔ ∀ a, realificationLieHom (φ a) x = 0 := by
  constructor
  · intro hx a
    rw [← realification_liePiEval_liePiMap φ x a, hx, map_zero]
  · intro hx
    apply ((Pi.basis f).baseChange ℝ).repr.injective
    ext ⟨a, i⟩
    rw [realification_pi_basis_repr, realification_liePiEval_liePiMap, hx]
    simp only [map_zero, Finsupp.zero_apply]

theorem mem_realification_liePiMap_ker_iff {s : ℕ}
    (hL : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (F : ∀ a, NilpotentLieFiltration (M a) s)
    (f : ∀ a, Basis (κ a) ℚ (M a)) (φ : ∀ a, L →ₗ⁅ℚ⁆ M a)
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hL)) :
    g ∈ (realificationMap (hnil := hL)
      (hM := (NilpotentLieFiltration.pi F).lowerCentralSeries_eq_bot) (liePiMap φ)).ker ↔
      ∀ a, g ∈ (realificationMap (hnil := hL) (hM := (F a).lowerCentralSeries_eq_bot) (φ a)).ker := by
  constructor
  · intro hg a
    have hzero : realificationLieHom (liePiMap φ) g.coord = 0 :=
      congrArg NilpotentLieBCHGroup.coord (MonoidHom.mem_ker.mp hg)
    apply MonoidHom.mem_ker.mpr
    apply NilpotentLieBCHGroup.ext
    exact (realification_liePiMap_eq_zero_iff f φ g.coord).mp hzero a
  · intro hg
    apply MonoidHom.mem_ker.mpr
    apply NilpotentLieBCHGroup.ext
    apply (realification_liePiMap_eq_zero_iff f φ g.coord).mpr
    intro a
    exact congrArg NilpotentLieBCHGroup.coord (MonoidHom.mem_ker.mp (hg a))

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped NNReal TensorProduct

theorem exists_controlled_rational_image_reconstruction (s : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {ι κ L M : Type*} [Fintype ι] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (hL : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (hM : LieModule.lowerCentralSeries ℚ M M s = ⊥)
    (e : Basis ι ℚ L) (f : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hL))
    (Λ : Subgroup (NilpotentLieBCHGroup M s hM))
    (l m H : ℕ) (hl : 0 < l) (hm : 0 < m) (_hH : 1 ≤ H)
    (hΓ : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    (_hΛin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates f Λ)
    (hΛout : bchSubgroupCoordinates f Λ ⊆ denominatorGrid m)
    (_hcL : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (_hcM : ∀ i j k, RationalHeightLE (lieStructureConstants f i j k) H)
    (_hφ : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H)
    (_hcover : Λ.map realificationHom ⊓ (realificationMap (hnil := hL) (hM := hM) φ).range ≤
      (Γ.map realificationHom).map (realificationMap (hnil := hL) (hM := hM) φ))
    (u : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hL) ⧸
      Γ.map realificationHom) → ℂ)
    (_hker : ∀ k ∈ (realificationMap (hnil := hL) (hM := hM) φ).ker, ∀ x,
      u (QuotientGroup.mk (k * x)) = u (QuotientGroup.mk x))
    (ℓ B : ℝ≥0)
    (_hu : letI := realificationQuotientMetricSpace e Γ l hl hΓ; LipschitzWith ℓ u)
    (_hub : ∀ x, ‖u x‖ ≤ B)
    (p : ℝ) (_hp : 0 ≤ p) (_hι : (Fintype.card ι : ℝ) ≤ p) (_hκ : (Fintype.card κ : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p) (_hmp : (m : ℝ) ≤ Real.exp p)
    (_hℓp : (ℓ : ℝ) ≤ Real.exp p) (_hBp : (B : ℝ) ≤ Real.exp p),
    letI := realificationQuotientMetricSpace f Λ m hm hΛout
    ∃ (v : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) s (realification_lowerCentralSeries_eq_bot hM) ⧸
      Λ.map realificationHom) → ℂ) (K : ℝ≥0),
      (K : ℝ) ≤ Real.exp ((p + N) ^ N) ∧ LipschitzWith K v ∧ (∀ y, ‖v y‖ ≤ 2 * B) ∧
      ∀ x, v (QuotientGroup.mk (realificationMap (hnil := hL) (hM := hM) φ x)) = u (QuotientGroup.mk x) := by
  obtain ⟨C, _, hrep⟩ := exists_bounded_image_representatives s
  obtain ⟨D, _, hprod⟩ := exists_bch_triple_product_exp_bound s 1
  obtain ⟨F, _, hleft⟩ := exists_uniform_left_lipschitz_exp_bound s 1
  obtain ⟨E, _, hbox⟩ := exists_bchBoxMetricConstant_exp_bound s D
  obtain ⟨Z, _, hlog⟩ := exists_bchLogMetricConstant_exp_bound s
  obtain ⟨N, hN, hbudget⟩ := exists_generalReconstructionLogBudget_bound C D E F Z
  refine ⟨N, hN, ?_⟩
  intro ι κ L M _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL hM e f φ Γ Λ l m H hl hm hH
    hΓ hΛin hΛout hcL hcM hφ hcover u hker ℓ B hu hub p hp hι hκ hHp hmp hℓp hBp

  classical
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (e.baseChange ℝ).finiteDimensional_of_finite
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] M) := (f.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace (hnil := realification_lowerCentralSeries_eq_bot hL) (e.baseChange ℝ)
  let := rightMetricSpace (hnil := realification_lowerCentralSeries_eq_bot hM) (f.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil := realification_lowerCentralSeries_eq_bot hL) (e.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil := realification_lowerCentralSeries_eq_bot hM) (f.baseChange ℝ)
  let Φ := realificationMap (hnil := hL) (hM := hM) φ
  let J := Φ.range
  obtain ⟨Q, hQ, hJ⟩ := exists_realified_image_defining_matrix (hL := hL) (hM := hM) e f φ hH hφ
  let HQ : ℝ≥0 := (2 * ((Fintype.card ι + 1) * (H * rationalKernelHeight (Fintype.card κ) H) ^ Fintype.card ι) : ℕ)
  have hQabs : ∀ i j, |(Q i j : ℝ)| ≤ HQ := by
    intro i j
    change |(Q i j : ℝ)| ≤ ((2 * ((Fintype.card ι + 1) *
      (H * rationalKernelHeight (Fintype.card κ) H) ^ Fintype.card ι) : ℕ) : ℝ)
    exact (hQ i j).abs_real_le
  let R := (((p + 2) ^ 4 + C) ^ C) + (p + 2) ^ 2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let q := p + R + 1
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hpq : p ≤ q := by dsimp [q]; linarith
  let S := {g | g ∈ J ∧ ∀ i, |(f.baseChange ℝ).repr g.coord i| ≤ Real.exp R}
  have hrepS : ∀ y : CosetImage Φ (Λ.map realificationHom),
      ∃ x, projectToCosetImage Φ (Λ.map realificationHom) x = y ∧ Φ x ∈ S := by
    intro y
    obtain ⟨x, hx, hxb⟩ := hrep hL hM e f φ Λ m H p hm hΛin hcL hφ hp hι hκ hHp hmp y
    exact ⟨x, hx, ⟨⟨x, rfl⟩, hxb⟩⟩
  have hlarge {g} (hg : g ∈ S) : ∀ i, |(f.baseChange ℝ).repr g.coord i| ≤ Real.exp ((q + 2) ^ 1) := by
    intro i
    apply (hg.2 i).trans
    apply Real.exp_le_exp.mpr
    dsimp [q]
    simp only [pow_one]
    linarith
  let W : ℝ≥0 := ⟨Real.exp ((q + D) ^ D), Real.exp_nonneg _⟩
  have hW : 1 ≤ W := Real.one_le_exp (by positivity)
  have hprodS : ∀ x ∈ S, ∀ y ∈ S, ∀ i, |(f.baseChange ℝ).repr (y⁻¹ * x).coord i| ≤ W := by
    intro x hx y hy i
    have h := hprod (f.baseChange ℝ) (lieStructureConstants f) H q
      (realification_lowerCentralSeries_eq_bot hM) y⁻¹ x 1
      (fun i j k => (realLieBasis_structure f i j k).symm) hq (hκ.trans hpq)
      (hHp.trans (Real.exp_le_exp.mpr hpq)) hcM
      (fun j => by simpa only [coord_inv, map_neg, Finsupp.neg_apply, abs_neg] using hlarge hy j)
      (hlarge hx) (fun j => by simp only [coord_one, map_zero, Finsupp.zero_apply, abs_zero]; positivity) i
    change |(f.baseChange ℝ).repr (y⁻¹ * x).coord i| ≤ Real.exp ((q + D) ^ D)
    simpa only [mul_one] using h
  obtain ⟨Kleft, _, hKleftBound, hKleft⟩ := hleft (f.baseChange ℝ) (lieStructureConstants f) H q
    (realification_lowerCentralSeries_eq_bot hM)
    (fun i j k => (realLieBasis_structure f i j k).symm) hq (hκ.trans hpq)
    (hHp.trans (Real.exp_le_exp.mpr hpq)) hcM
  obtain ⟨ε, hε, hεinv, hgap⟩ := exists_uniform_lattice_image_gap (f.baseChange ℝ)
    (lieStructureConstants f) (fun i j k => (realLieBasis_structure f i j k).symm) hcM
    Q HQ W Kleft hW hQabs m hm J (Λ.map realificationHom) hJ
    (realification_subgroup_grid f Λ m hΛout) S (fun _ h => h.1) hprodS
    (fun y hy => hKleft y⁻¹ (fun j => by
      simpa only [coord_inv, map_neg, Finsupp.neg_apply, abs_neg] using hlarge hy j))
  obtain ⟨σ, hσ, hσH⟩ := exists_bounded_linear_image_section e f φ.toLinearMap hH hφ
  have hσB : ∀ i j, |(e.baseChange ℝ).repr (σ.baseChange ℝ ((f.baseChange ℝ) j)) i| ≤
      (rationalKernelHeight (Fintype.card κ) H : ℝ) := by
    intro i j
    rw [linearMap_baseChange_basis]
    exact (hσH i j).abs_real_le
  let T := bchLogMetricConstant s (Fintype.card κ) H 1
  let K := coordinateLipschitzBound (Fintype.card ι) (Fintype.card κ)
    (rationalKernelHeight (Fintype.card κ) H) * ((Fintype.card κ : ℝ≥0) + 1) * T
  have hlift := exists_local_metric_lifts_on_image
    (hnil := realification_lowerCentralSeries_eq_bot hL) (hM := realification_lowerCentralSeries_eq_bot hM)
    (e.baseChange ℝ) (f.baseChange ℝ) (realificationLieHom φ) (σ.baseChange ℝ)
    (linearMap_baseChange_image_section φ.toLinearMap σ hσ) (rationalKernelHeight (Fintype.card κ) H)
    hσB (lieStructureConstants f) (fun i j k => (realLieBasis_structure f i j k).symm) hcM
  let := realificationQuotientMetricSpace e Γ l hl hΓ
  have hpull : LipschitzWith ℓ (fun x => u (QuotientGroup.mk x)) := by
    simpa only [mul_one, Function.comp_def] using hu.comp
      (quotientMetricSpace_lipschitz_mk (e.baseChange ℝ) (Γ.map realificationHom)
        (realification_subgroup_closed_discrete e Γ l hl hΓ).1)
  obtain ⟨v, hv, hLip, hbound⟩ := exists_ambient_image_reconstruction Φ (Γ.map realificationHom)
    (Λ.map realificationHom) (realification_subgroup_closed_discrete f Λ m hm hΛout).1
    hcover (fun x => u (QuotientGroup.mk x)) hker
    (fun γ hγ x => congrArg u (QuotientGroup.eq.mpr (by
      simpa only [mul_inv_rev, inv_mul_cancel_left, inv_mul_cancel_right] using
        (Γ.map realificationHom).inv_mem hγ)))
    S ℓ K B T⁻¹ ε (inv_pos.mpr (bchLogMetricConstant_pos _ _ _ _)) hε hpull
    (fun x => hub _) hrepS hgap hlift
  let r := generalReconstructionLogBudget C D E F Z p
  obtain ⟨hr, hpr, h18, h48, h24, hZr, hEr, hFr⟩ :=
    generalReconstructionLogBudget_bounds C D E F Z hp
  have hexp : Real.exp p ≤ Real.exp r := Real.exp_le_exp.mpr hpr
  let Asec := coordinateLipschitzBound (Fintype.card ι) (Fintype.card κ)
    (rationalKernelHeight (Fintype.card κ) H)
  let Ndim : ℝ≥0 := (Fintype.card κ : ℝ≥0) + 1
  let Den : ℝ≥0 := (matrixDenominator Q * m : ℕ)
  let Row : ℝ≥0 := Ndim * (HQ + 1)
  let Box : ℝ≥0 := ⟨bchBoxCoordinateBound s (Fintype.card κ) H W,
    bchBoxCoordinateBound_nonneg _ _ _ W.coe_nonneg⟩
  have hAsec : (Asec : ℝ) ≤ Real.exp r :=
    (imageSection_bound_le_exp _ _ H hp hι hκ hHp).trans (Real.exp_le_exp.mpr h18)
  have hNdim : (Ndim : ℝ) ≤ Real.exp r := by
    apply le_trans _ hexp
    change (Fintype.card κ : ℝ) + 1 ≤ Real.exp p
    exact (by linarith : (Fintype.card κ : ℝ) + 1 ≤ p + 1).trans (Real.add_one_le_exp p)
  have hT : (T : ℝ) ≤ Real.exp r :=
    (hlog _ H p hp hκ hHp).trans (Real.exp_le_exp.mpr hZr)
  have hDen : (Den : ℝ) ≤ Real.exp r :=
    (imageDefiningDenominator_le_exp Q (Fintype.card ι) H m hQ hp hι hκ hHp hmp).trans
      (Real.exp_le_exp.mpr h48)
  have hRow : (Row : ℝ) ≤ Real.exp r := by
    apply le_trans _ (Real.exp_le_exp.mpr h24)
    exact imageDefiningRow_bound_le_exp _ _ H hp hι hκ hHp
  have hBox : (Box : ℝ) ≤ Real.exp r := by
    have hpqd : p ≤ q + D := hpq.trans (le_add_of_nonneg_right (Nat.cast_nonneg D))
    have hwbound : (W : ℝ) ≤ Real.exp ((q + D + 2) ^ D) := by
      change Real.exp ((q + D) ^ D) ≤ _
      exact Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by linarith) D)
    have hh := (bchBoxCoordinateBound_le_bchBoxMetricConstant s (Fintype.card κ) H W).trans
      (hbox _ H W (q + D) (by positivity) (hκ.trans hpqd)
        (hHp.trans (Real.exp_le_exp.mpr hpqd)) hwbound)
    exact hh.trans (Real.exp_le_exp.mpr hEr)
  have hY : (Kleft : ℝ) ≤ Real.exp r := hKleftBound.trans (Real.exp_le_exp.mpr hFr)
  have hεformula : (ε : ℝ)⁻¹ = (T : ℝ) * Kleft + Den * Row * Box * T * Kleft + 1 := by
    rw [hεinv]
    change _ = (bchLogMetricConstant s (Fintype.card κ) H 1 : ℝ) * Kleft +
      ((matrixDenominator Q * m : ℕ) : ℝ) * (((Fintype.card κ : ℝ) + 1) * ((HQ : ℝ) + 1)) *
        bchBoxCoordinateBound s (Fintype.card κ) H W *
        (bchLogMetricConstant s (Fintype.card κ) H 1 : ℝ) * Kleft + 1
    ring
  have htotal := generalReconstructionConstant_le_exp ℓ B Asec Ndim T Den Row Box Kleft ε r hr
    (hℓp.trans hexp) (hBp.trans hexp) hAsec hNdim hT hDen hRow hBox hY hεformula
  exact ⟨v, _, htotal.trans (Real.exp_le_exp.mpr (hbudget p hp)), hLip, hbound, hv⟩

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped NNReal TensorProduct

theorem exists_controlled_reconstruction (s : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {ι κ L M : Type*} [Fintype ι] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (F : NilpotentLieFiltration M s) (hL : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (e : Basis ι ℚ L) (f : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) (Δ : Subgroup F.Group)
      (l m H : ℕ) (hl : 0 < l) (_hm : 0 < m) (_hH : 1 ≤ H)
      (_hΓin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hΓout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
      (_hΔin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates f Δ)
      (_hΔout : bchSubgroupCoordinates f Δ ⊆ denominatorGrid m)
      (_hcL : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
      (_hcM : ∀ i j k, RationalHeightLE (lieStructureConstants f i j k) H)
      (_hφ : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H)
      (u : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hL) ⧸
        Γ.map realificationHom) → ℂ)
      (_hker : ∀ k ∈ (realificationMap (hnil := hL) (hM := F.lowerCentralSeries_eq_bot) φ).ker, ∀ x,
        u (QuotientGroup.mk (k * x)) = u (QuotientGroup.mk x))
      (ℓ B : ℝ≥0)
      (_hu : letI := realificationQuotientMetricSpace e Γ l hl hΓout; LipschitzWith ℓ u)
      (_hub : ∀ x, ‖u x‖ ≤ B)
      (p : ℝ) (_hp : 0 ≤ p) (_hd : (Fintype.card ι : ℝ) ≤ p) (_hn : (Fintype.card κ : ℝ) ≤ p)
      (_hHp : (H : ℝ) ≤ Real.exp p) (_hlp : (l : ℝ) ≤ Real.exp p) (_hmp : (m : ℝ) ≤ Real.exp p)
      (_hℓp : (ℓ : ℝ) ≤ Real.exp p) (_hBp : (B : ℝ) ≤ Real.exp p),
      ∃ Λ : Subgroup F.Group, Λ ≤ Δ ∧
        (Λ.subgroupOf Δ).Characteristic ∧ (Λ.subgroupOf Δ).Normal ∧ (Λ.subgroupOf Δ).FiniteIndex ∧
        (Λ.relIndex Δ : ℝ) ≤ Real.exp ((p + N) ^ N) ∧
        ∃ (m' : ℕ) (hm' : 0 < m') (hout : bchSubgroupCoordinates f Λ ⊆ denominatorGrid m'),
          (m' : ℝ) ≤ Real.exp ((p + N) ^ N) ∧ scaledIntegerGrid m' ⊆ bchSubgroupCoordinates f Λ ∧
          letI := realificationQuotientMetricSpace f Λ m' hm' hout
          ∃ (v : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) s
            (realification_lowerCentralSeries_eq_bot F.lowerCentralSeries_eq_bot) ⧸
            Λ.map realificationHom) → ℂ) (K : ℝ≥0),
            (K : ℝ) ≤ Real.exp ((p + N) ^ N) ∧ LipschitzWith K v ∧ (∀ y, ‖v y‖ ≤ 2 * B) ∧
            ∀ x, v (QuotientGroup.mk (realificationMap (hnil := hL)
              (hM := F.lowerCentralSeries_eq_bot) φ x)) = u (QuotientGroup.mk x) := by
  obtain ⟨C, _, hrec⟩ := exists_controlled_rational_image_reconstruction s
  obtain ⟨N, hN, hbudget⟩ := exists_image_cover_reconstruction_budget (bchIntegralDenominatorBound s) C
  refine ⟨N, hN, ?_⟩
  intro ι κ L M _ _ _ _ _ _ _ _ _ _ _ _ _ _ F hL e f φ Γ Δ l m H hl hm hH
    hΓin hΓout hΔin hΔout hcL hcM hφ u hker ℓ B hu hub p hp hd hn hHp hlp hmp hℓp hBp
  obtain ⟨A, Λ, hA, hAb, hΛ, hchar, hnormal, hfinite, hindex, hin, hout, hcover⟩ :=
    F.exists_image_lattice_cover e f φ Γ Δ l m H hl hm hH hΓin hΔin hΔout hφ hcM
  let a := imageLatticeLogBudget (bchIntegralDenominatorBound s) p
  have ha : 0 ≤ a := imageLatticeLogBudget_nonneg _ hp
  have hAe : (A : ℝ) ≤ Real.exp a :=
    (Nat.cast_le.mpr hAb).trans (imageLatticeBound_le_exp _ _ _ H l m hp hd hn hHp hlp hmp)
  let q := 2 * p + a
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hq : 0 ≤ q := hp.trans hpq
  have hexp : Real.exp p ≤ Real.exp q := Real.exp_le_exp.mpr hpq
  have hmA : ((m * A : ℕ) : ℝ) ≤ Real.exp (p + a) := by
    rw [Nat.cast_mul, Real.exp_add]
    exact mul_le_mul hmp hAe (Nat.cast_nonneg _) (Real.exp_nonneg _)
  have hm' : 0 < (m * A) * m := Nat.mul_pos (Nat.mul_pos hm hA) hm
  have hm'e : (((m * A) * m : ℕ) : ℝ) ≤ Real.exp q := by
    calc
      _ = ((m * A : ℕ) : ℝ) * (m : ℝ) := Nat.cast_mul _ _
      _ ≤ Real.exp (p + a) * Real.exp p :=
        mul_le_mul hmA hmp (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp q := by rw [← Real.exp_add]; dsimp [q]; congr 1; ring
  have hindexe : (Λ.relIndex Δ : ℝ) ≤ Real.exp (p * (p + a)) := by
    apply (Nat.cast_le.mpr hindex).trans
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hmA _).trans
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn (by positivity))
  obtain ⟨hqb, hidxb, hcostb⟩ := hbudget p hp
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite,
    hindexe.trans (Real.exp_le_exp.mpr hidxb), (m * A) * m, hm', hout,
    hm'e.trans (Real.exp_le_exp.mpr hqb), hin, ?_⟩
  obtain ⟨v, K, hKb, hLip, hbound, heq⟩ := hrec hL F.lowerCentralSeries_eq_bot e f φ Γ Λ
    l ((m * A) * m) H hl hm' hH hΓout hin hout hcL hcM hφ hcover u hker ℓ B hu hub q hq
    (hd.trans hpq) (hn.trans hpq) (hHp.trans hexp) hm'e (hℓp.trans hexp) (hBp.trans hexp)
  exact ⟨v, K, hKb.trans (Real.exp_le_exp.mpr hcostb), hLip, hbound, heq⟩

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped NNReal TensorProduct

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
  {s : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}

theorem exists_rational_image_reconstruction
    (e : Basis ι ℚ L) (f : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hL))
    (Λ : Subgroup (NilpotentLieBCHGroup M s hM))
    (l m H : ℕ) (hl : 0 < l) (hm : 0 < m) (hH : 1 ≤ H)
    (hΓ : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    (hΛin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates f Λ)
    (hΛout : bchSubgroupCoordinates f Λ ⊆ denominatorGrid m)
    (hcL : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (hcM : ∀ i j k, RationalHeightLE (lieStructureConstants f i j k) H)
    (hφ : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H)
    (hcover : Λ.map realificationHom ⊓ (realificationMap (hnil := hL) (hM := hM) φ).range ≤
      (Γ.map realificationHom).map (realificationMap (hnil := hL) (hM := hM) φ))
    (u : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hL) ⧸
      Γ.map realificationHom) → ℂ)
    (hker : ∀ k ∈ (realificationMap (hnil := hL) (hM := hM) φ).ker, ∀ x,
      u (QuotientGroup.mk (k * x)) = u (QuotientGroup.mk x))
    (ℓ B : ℝ≥0)
    (hu : letI := realificationQuotientMetricSpace e Γ l hl hΓ; LipschitzWith ℓ u)
    (hub : ∀ x, ‖u x‖ ≤ B)
    (p : ℝ) (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hmp : (m : ℝ) ≤ Real.exp p) :
    letI := realificationQuotientMetricSpace f Λ m hm hΛout
    ∃ (v : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) s (realification_lowerCentralSeries_eq_bot hM) ⧸
      Λ.map realificationHom) → ℂ) (K : ℝ≥0),
      LipschitzWith K v ∧ (∀ y, ‖v y‖ ≤ 2 * B) ∧
      ∀ x, v (QuotientGroup.mk (realificationMap (hnil := hL) (hM := hM) φ x)) = u (QuotientGroup.mk x) := by
  obtain ⟨_, _, hrec⟩ := exists_controlled_rational_image_reconstruction s
  let q : ℝ := p + ℓ + B + 1
  have hpq : p ≤ q := by dsimp [q]; linarith [ℓ.coe_nonneg, B.coe_nonneg]
  have hq : 0 ≤ q := hp.trans hpq
  have hexp : Real.exp p ≤ Real.exp q := Real.exp_le_exp.mpr hpq
  have hℓq : (ℓ : ℝ) ≤ Real.exp q := by
    have hle : (ℓ : ℝ) ≤ q + 1 := by dsimp [q]; linarith [B.coe_nonneg]
    exact hle.trans (Real.add_one_le_exp q)
  have hBq : (B : ℝ) ≤ Real.exp q := by
    have hle : (B : ℝ) ≤ q + 1 := by dsimp [q]; linarith [ℓ.coe_nonneg]
    exact hle.trans (Real.add_one_le_exp q)
  obtain ⟨v, K, _, hLip, hbound, heq⟩ := hrec hL hM e f φ Γ Λ l m H hl hm hH
    hΓ hΛin hΛout hcL hcM hφ hcover u hker ℓ B hu hub q hq
    (hι.trans hpq) (hκ.trans hpq) (hHp.trans hexp) (hmp.trans hexp) hℓq hBq
  exact ⟨v, K, hLip, hbound, heq⟩

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped NNReal TensorProduct BigOperators

theorem exists_controlled_product_reconstruction (s : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {α ι L : Type*} {M : α → Type*} {κ : α → Type*}
      [Fintype α] [Fintype ι] [∀ a, Fintype (κ a)]
      [LieRing L] [LieAlgebra ℚ L] [∀ a, LieRing (M a)] [∀ a, LieAlgebra ℚ (M a)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ a, M a))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ a, M a))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ a, M a))] [T2Space (ℝ ⊗[ℚ] (∀ a, M a))]
      (hL : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (F : ∀ a, NilpotentLieFiltration (M a) s)
      (e : Basis ι ℚ L) (f : ∀ a, Basis (κ a) ℚ (M a)) (φ : ∀ a, L →ₗ⁅ℚ⁆ M a)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) (Δ : ∀ a, Subgroup (F a).Group)
      (l H : ℕ) (m : α → ℕ) (hl : 0 < l) (_hm : ∀ a, 0 < m a) (_hH : 1 ≤ H)
      (_hΓin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hΓout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
      (_hΔin : ∀ a, scaledIntegerGrid (m a) ⊆ bchSubgroupCoordinates (f a) (Δ a))
      (_hΔout : ∀ a, bchSubgroupCoordinates (f a) (Δ a) ⊆ denominatorGrid (m a))
      (_hcL : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
      (_hcM : ∀ a i j k, RationalHeightLE (lieStructureConstants (f a) i j k) H)
      (_hφ : ∀ a i j, RationalHeightLE ((f a).repr (φ a (e j)) i) H)
      (u : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hL) ⧸
        Γ.map realificationHom) → ℂ)
      (_hker : ∀ k, (∀ a, k ∈ (realificationMap (hnil := hL)
        (hM := (F a).lowerCentralSeries_eq_bot) (φ a)).ker) → ∀ x,
        u (QuotientGroup.mk (k * x)) = u (QuotientGroup.mk x))
      (ℓ B : ℝ≥0)
      (_hu : letI := realificationQuotientMetricSpace e Γ l hl hΓout; LipschitzWith ℓ u)
      (_hub : ∀ x, ‖u x‖ ≤ B)
      (p : ℝ) (_hp : 0 ≤ p) (_hd : (Fintype.card ι : ℝ) ≤ p)
      (_hα : (Fintype.card α : ℝ) ≤ p) (_hκ : ∀ a, (Fintype.card (κ a) : ℝ) ≤ p)
      (_hHp : (H : ℝ) ≤ Real.exp p) (_hlp : (l : ℝ) ≤ Real.exp p)
      (_hmp : ∀ a, (m a : ℝ) ≤ Real.exp p)
      (_hℓp : (ℓ : ℝ) ≤ Real.exp p) (_hBp : (B : ℝ) ≤ Real.exp p),
      ∃ Λ : Subgroup (NilpotentLieFiltration.pi F).Group, Λ ≤ piBCHSubgroup F Δ ∧
        (Λ.subgroupOf (piBCHSubgroup F Δ)).Characteristic ∧
        (Λ.subgroupOf (piBCHSubgroup F Δ)).Normal ∧
        (Λ.subgroupOf (piBCHSubgroup F Δ)).FiniteIndex ∧
        (Λ.relIndex (piBCHSubgroup F Δ) : ℝ) ≤ Real.exp ((p + N) ^ N) ∧
        ∃ (m' : ℕ) (hm' : 0 < m')
          (hout : bchSubgroupCoordinates (Pi.basis f) Λ ⊆ denominatorGrid m'),
          (m' : ℝ) ≤ Real.exp ((p + N) ^ N) ∧
          scaledIntegerGrid m' ⊆ bchSubgroupCoordinates (Pi.basis f) Λ ∧
          letI := realificationQuotientMetricSpace (Pi.basis f) Λ m' hm' hout
          ∃ (v : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] (∀ a, M a)) s
            (realification_lowerCentralSeries_eq_bot (NilpotentLieFiltration.pi F).lowerCentralSeries_eq_bot) ⧸
            Λ.map realificationHom) → ℂ) (K : ℝ≥0),
            (K : ℝ) ≤ Real.exp ((p + N) ^ N) ∧ LipschitzWith K v ∧ (∀ y, ‖v y‖ ≤ 2 * B) ∧
            ∀ x, v (QuotientGroup.mk (realificationMap (hnil := hL)
              (hM := (NilpotentLieFiltration.pi F).lowerCentralSeries_eq_bot) (liePiMap φ) x)) =
              u (QuotientGroup.mk x) := by
  obtain ⟨C, _, hrec⟩ := exists_controlled_reconstruction s
  obtain ⟨N, hN, hbudget⟩ := exists_finiteProductReconstruction_budget C
  refine ⟨N, hN, ?_⟩
  intro α ι L M κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL F e f φ Γ Δ l H m hl hm hH
    hΓin hΓout hΔin hΔout hcL hcM hφ u hker ℓ B hu hub p hp hd hα hκ hHp hlp hmp hℓp hBp
  classical
  let m₀ := ∏ a, m a
  have hm₀ : 0 < m₀ := Finset.prod_pos (fun a _ => hm a)
  have hdvd (a : α) : m a ∣ m₀ := Finset.dvd_prod_of_mem m (Finset.mem_univ a)
  have hin : scaledIntegerGrid m₀ ⊆ bchSubgroupCoordinates (Pi.basis f) (piBCHSubgroup F Δ) :=
    piBCHSubgroup_inner_grid F f Δ m₀ (fun a => (scaledIntegerGrid_subset_of_dvd (hdvd a)).trans (hΔin a))
  have hout : bchSubgroupCoordinates (Pi.basis f) (piBCHSubgroup F Δ) ⊆ denominatorGrid m₀ :=
    piBCHSubgroup_outer_grid F f Δ m₀ (fun a => (hΔout a).trans (denominatorGrid_subset_of_dvd (hdvd a)))
  let q := p ^ 2 + p + 1
  have hpq : p ≤ q := by dsimp [q]; nlinarith [sq_nonneg p]
  have hp2q : p ^ 2 ≤ q := by dsimp [q]; linarith
  have hq : 0 ≤ q := hp.trans hpq
  have hexp : Real.exp p ≤ Real.exp q := Real.exp_le_exp.mpr hpq
  have hdim : (Fintype.card (Σ a, κ a) : ℝ) ≤ q :=
    (sigma_card_le_budget hp hα hκ).trans hp2q
  have hmp₀ : (m₀ : ℝ) ≤ Real.exp q :=
    (product_denominator_le_budget m hp hα hmp).trans (Real.exp_le_exp.mpr hp2q)
  have hkerπ : ∀ k ∈ (realificationMap (hnil := hL)
      (hM := (NilpotentLieFiltration.pi F).lowerCentralSeries_eq_bot) (liePiMap φ)).ker, ∀ x,
      u (QuotientGroup.mk (k * x)) = u (QuotientGroup.mk x) := by
    intro k hk
    exact hker k ((mem_realification_liePiMap_ker_iff hL F f φ k).mp hk)
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hidx, m', hm', hgridout, hmb, hgridin,
      v, K, hKb, hLip, hbound, heq⟩ :=
    hrec (NilpotentLieFiltration.pi F) hL e (Pi.basis f) (liePiMap φ) Γ (piBCHSubgroup F Δ)
      l m₀ H hl hm₀ hH hΓin hΓout hin hout hcL (lie_pi_structure_height f hH hcM)
      (liePiMap_height e f φ hφ) u hkerπ ℓ B hu hub q hq (hd.trans hpq) hdim
      (hHp.trans hexp) (hlp.trans hexp) hmp₀ (hℓp.trans hexp) (hBp.trans hexp)
  have hexpN : Real.exp ((q + C) ^ C) ≤ Real.exp ((p + N) ^ N) :=
    Real.exp_le_exp.mpr (hbudget p hp)
  exact ⟨Λ, hΛ, hchar, hnormal, hfinite, hidx.trans hexpN, m', hm', hgridout,
    hmb.trans hexpN, hgridin, v, K, hKb.trans hexpN, hLip, hbound, heq⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RealSpanIntegerDefiningRows
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

def realSpanIntegerRowBound (n m H : ℕ) : ℕ :=
  imageDefiningHeight n m H ^ (m * m) * imageDefiningHeight n m H

theorem exists_real_span_integer_defining_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) {H : ℕ} (hH : 1 ≤ H)
    (hA : ∀ i j, RationalHeightLE (A i j) H) :
    ∃ C : Matrix ι ι ℤ,
      (∀ i j, |(C i j : ℝ)| ≤
        (realSpanIntegerRowBound (Fintype.card κ) (Fintype.card ι) H : ℝ)) ∧
      LinearMap.ker (Matrix.mulVecLin (fun i j => (C i j : ℝ))) =
        LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) := by
  classical
  obtain ⟨Q, hQ, hker⟩ := exists_real_span_defining_matrix A hH hA
  have hcast (i j : ι) :
      (clearedMatrix Q i j : ℝ) = (matrixDenominator Q : ℝ) * (Q i j : ℝ) := by
    have h := congrFun (congrFun (clearedMatrix_cast Q) i) j
    change (clearedMatrix Q i j : ℚ) = (matrixDenominator Q : ℚ) * Q i j at h
    exact_mod_cast h
  refine ⟨clearedMatrix Q, ?_, ?_⟩
  · intro i j
    rw [hcast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hd := Nat.cast_le (α := ℝ).mpr (matrixDenominator_le Q hQ)
    have hentry := (hQ i j).abs_real_le
    exact (mul_le_mul hd hentry (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq
      (by simp only [realSpanIntegerRowBound, Nat.cast_mul])
  · have hden : (matrixDenominator Q : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (matrixDenominator_pos Q)).ne'
    have hmatrix : Matrix.of (fun i j => (clearedMatrix Q i j : ℝ)) =
        (matrixDenominator Q : ℝ) • Matrix.of (fun i j => (Q i j : ℝ)) := by
      ext i j
      exact hcast i j
    calc
      LinearMap.ker (Matrix.mulVecLin (fun i j => (clearedMatrix Q i j : ℝ))) =
          LinearMap.ker (Matrix.mulVecLin (fun i j => (Q i j : ℝ))) := by
        ext x
        change (Matrix.of (fun i j => (clearedMatrix Q i j : ℝ)) *ᵥ x = 0) ↔
          (Matrix.of (fun i j => (Q i j : ℝ)) *ᵥ x = 0)
        rw [hmatrix, Matrix.smul_mulVec]
        simp [hden]
      _ = _ := hker

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ReplicatedLieAction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {σ : Type*}

abbrev ReplicatedIndex (bound : σ → ℕ) := Σ i, Fin (bound i)

theorem replicatedIndex_card [Fintype σ] (bound : σ → ℕ) :
    Fintype.card (ReplicatedIndex bound) = ∑ i, bound i := by
  simp only [ReplicatedIndex, Fintype.card_sigma, Fintype.card_fin]

def replicatedPermutation (bound : σ → ℕ) (e : ∀ i, Equiv.Perm (Fin (bound i))) :
    Equiv.Perm (ReplicatedIndex bound) := Equiv.sigmaCongrRight e

theorem replicatedPermutation_block (bound : σ → ℕ) (e : ∀ i, Equiv.Perm (Fin (bound i)))
    (j : ReplicatedIndex bound) : (replicatedPermutation bound e j).1 = j.1 := rfl

theorem replicated_blockDegree_apply [Fintype σ] (bound : σ → ℕ)
    (a : ReplicatedIndex bound →₀ ℕ) (i : σ) :
    blockDegree (fun j : ReplicatedIndex bound => j.1) a i = ∑ j : Fin (bound i), a ⟨i, j⟩ := by
  classical
  change (∑ j : ReplicatedIndex bound, if j.1 = i then a j else 0) = _
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp only [hji, ite_false, Finset.sum_const_zero]
  · simp

theorem replicated_blockDegree_le [Fintype σ] (bound : σ → ℕ)
    (a : SquarefreeIndex (ReplicatedIndex bound)) :
    blockDegree (fun j : ReplicatedIndex bound => j.1) a.val ≤ bound := by
  intro i
  rw [replicated_blockDegree_apply]
  calc
    _ ≤ ∑ _j : Fin (bound i), 1 := Finset.sum_le_sum fun j _ => a.property ⟨i, j⟩
    _ = _ := by simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {σ : Type*} (bound : σ → ℕ)

abbrev ReplicatedPermutation := ∀ i, Equiv.Perm (Fin (bound i))

noncomputable instance replicatedPermutationFintype [Fintype σ] :
    Fintype (ReplicatedPermutation bound) := Fintype.ofFinite _

theorem replicatedPermutation_one :
    replicatedPermutation bound (1 : ReplicatedPermutation bound) = 1 := by
  apply Equiv.ext
  intro i
  cases i
  rfl

theorem replicatedPermutation_mul (e f : ReplicatedPermutation bound) :
    replicatedPermutation bound (e * f) = replicatedPermutation bound e * replicatedPermutation bound f := by
  apply Equiv.ext
  intro i
  cases i
  rfl

theorem replicatedPermutation_injective : Function.Injective (replicatedPermutation bound) := by
  intro e f h
  funext i
  apply Equiv.ext
  intro j
  have hh := congrArg (fun g : Equiv.Perm (ReplicatedIndex bound) => g ⟨i, j⟩) h
  change (⟨i, e i j⟩ : ReplicatedIndex bound) = ⟨i, f i j⟩ at hh
  exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2

theorem replicatedPermutation_card_le [Fintype σ] :
    Fintype.card (ReplicatedPermutation bound) ≤ (∑ i, bound i).factorial := by
  classical
  have h := Fintype.card_le_of_injective _ (replicatedPermutation_injective bound)
  simpa only [Fintype.card_perm, replicatedIndex_card] using h

end Erdos3

end

section

namespace Erdos3

theorem replicated_blockDegree_full {σ : Type*} [Fintype σ] (bound : σ → ℕ) :
    blockDegree (fun j : ReplicatedIndex bound => j.1)
      (SquarefreeIndex.full (ReplicatedIndex bound)).val = bound := by
  ext i
  rw [replicated_blockDegree_apply]
  simp only [SquarefreeIndex.full_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]

namespace MultidegreeLieFiltration

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def replicatedTopCoefficient :
    F.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1) →ₗ[ℚ] F.layer bound where
  toFun x := ⟨squarefreePolynomialEquiv x.val (SquarefreeIndex.full (ReplicatedIndex bound)), by
    have h := (x.property (SquarefreeIndex.full (ReplicatedIndex bound))).1
    simpa only [replicated_blockDegree_full] using h⟩
  map_add' x y := by
    apply Subtype.ext
    exact congrFun (map_add squarefreePolynomialEquiv x.val y.val) _
  map_smul' r x := by
    apply Subtype.ext
    exact congrFun (map_smul squarefreePolynomialEquiv r x.val) _

theorem replicatedTopCoefficient_apply
    (x : F.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1)) :
    (F.replicatedTopCoefficient x).val =
      squarefreePolynomialEquiv x.val (SquarefreeIndex.full (ReplicatedIndex bound)) := rfl

theorem replicatedTopCoefficient_permute (e : ∀ i, Equiv.Perm (Fin (bound i)))
    (x : F.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1)) :
    F.replicatedTopCoefficient
        (F.squarefreeBlockPermute (fun j : ReplicatedIndex bound => j.1)
          (replicatedPermutation bound e) (replicatedPermutation_block bound e) x) =
      F.replicatedTopCoefficient x := by
  apply Subtype.ext
  change squarefreePolynomialEquiv (squarefreePermute (replicatedPermutation bound e) x.val)
    (SquarefreeIndex.full (ReplicatedIndex bound)) = _
  rw [squarefreePermute_coefficient, SquarefreeIndex.permute_symm, SquarefreeIndex.permute_full]
  rfl

end MultidegreeLieFiltration

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

structure MultidegreeStructure (D : RationalFilteredNilmanifold L s d) (bound : σ → ℕ) where
  filtration : MultidegreeLieFiltration σ L s bound
  ordinary : filtration.ordinary = D.filtration
  basis : ∀ a : ∀ i, Fin (bound i + 1),
    Basis (Fin (finrank ℚ (filtration.layer (fun i => (a i).val)))) ℚ
      (filtration.layer (fun i => (a i).val))

namespace MultidegreeStructure

variable {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

def ComplexityLE (p : ℝ) : Prop := D.GeometryComplexityLE p ∧
  ∀ a j k, rationalLogHeight (D.basis.repr (M.basis a j : L) k) ≤ p

theorem ComplexityLE.mono {p q : ℝ} (hM : M.ComplexityLE p) (hpq : p ≤ q) : M.ComplexityLE q :=
  ⟨hM.1.mono D hpq, fun a j k => (hM.2 a j k).trans hpq⟩

noncomputable def realSubgroup (a : σ → ℕ) : Subgroup D.RealGroup := M.filtration.realification.subgroup a

theorem realSubgroup_eq_realificationSubgroup (a : σ → ℕ) :
    M.realSubgroup a = NilpotentLieBCHGroup.realificationSubgroup
      (hnil := D.filtration.lowerCentralSeries_eq_bot) (M.filtration.layerIdeal a).toLieSubalgebra := by
  ext x
  rfl

noncomputable def orbitToOrdinary : M.filtration.realification.PolynomialOrbit →*
    D.filtration.realification.PolynomialOrbit (fun _ : σ => 1) := by
  have h : M.filtration.realification.ordinary = D.filtration.realification := by
    change M.filtration.ordinary.realification = D.filtration.realification
    rw [M.ordinary]
  exact (M.filtration.realification.ordinary.orbitEquivOfEq h (fun _ : σ => 1)).toMonoidHom.comp
    M.filtration.realification.toOrdinaryOrbit

theorem orbitToOrdinary_eval (g : M.filtration.realification.PolynomialOrbit) (x : σ → ℤ) :
    D.filtration.realification.polynomialOrbitEval (fun _ : σ => 1) x (M.orbitToOrdinary g) =
      M.filtration.realification.polynomialOrbitEval x g := by
  have h : M.filtration.realification.ordinary = D.filtration.realification := by
    change M.filtration.ordinary.realification = D.filtration.realification
    rw [M.ordinary]
  change D.filtration.realification.polynomialOrbitEval (fun _ : σ => 1) x
    (M.filtration.realification.ordinary.orbitEquivOfEq h (fun _ : σ => 1)
      (M.filtration.realification.toOrdinaryOrbit g)) = _
  rw [NilpotentLieFiltration.orbitEquivOfEq_eval,
    MultidegreeLieFiltration.toOrdinaryOrbit_eval]

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem realSubgroup_closed (a : σ → ℕ) : IsClosed (M.realSubgroup a : Set D.RealGroup) := by
  rw [M.realSubgroup_eq_realificationSubgroup]
  exact NilpotentLieBCHGroup.realificationSubgroup_closed D.basis (M.filtration.layerIdeal a).toLieSubalgebra

theorem realSubgroup_lattice_closed_discrete (a : σ → ℕ) :
    let Λ := D.realLattice.comap (M.realSubgroup a).subtype
    IsClosed (Λ : Set (M.realSubgroup a)) ∧ IsDiscrete (Λ : Set (M.realSubgroup a)) := by
  rw [M.realSubgroup_eq_realificationSubgroup]
  exact NilpotentLieBCHGroup.realificationSubgroup_lattice_closed_discrete D.basis
    (M.filtration.layerIdeal a).toLieSubalgebra D.lattice D.grid D.grid_pos D.outer_grid

omit [T2Space (ℝ ⊗[ℚ] L)] in
theorem realSubgroup_lattice_cocompact (a : σ → ℕ) :
    CompactSpace (M.realSubgroup a ⧸ D.realLattice.comap (M.realSubgroup a).subtype) := by
  rw [M.realSubgroup_eq_realificationSubgroup]
  exact NilpotentLieBCHGroup.realificationSubgroup_lattice_cocompact D.basis
    (M.filtration.layerIdeal a).toLieSubalgebra D.lattice D.grid D.grid_pos D.inner_grid D.outer_grid

end MultidegreeStructure

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

namespace MultidegreeLieFiltration

theorem ordinary_top_eq {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) :
    F.ordinary.layer (∑ i, bound i) = F.layer bound := by
  classical
  apply le_antisymm
  · rw [F.degree_eq]
    apply iSup_le
    intro a
    apply iSup_le
    intro ha
    by_cases hle : a ≤ bound
    · have hsum : (∑ i, a i) = ∑ i, bound i :=
        le_antisymm (Finset.sum_le_sum (fun i _ => hle i)) ha
      have heq : a = bound := funext (fun i =>
        (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum i (Finset.mem_univ i))
      rw [heq]
    · rw [F.terminal a hle]
      exact bot_le
  · exact F.layer_le_ordinary bound

end MultidegreeLieFiltration

namespace RationalFilteredNilmanifold.MultidegreeStructure

theorem realSubgroup_top {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
    (M : D.MultidegreeStructure bound) :
    M.realSubgroup bound = D.filtration.realification.subgroup (∑ i, bound i) := by
  ext x
  change x.coord ∈ (M.filtration.layer bound).baseChange ℝ ↔
    x.coord ∈ (D.filtration.layer (∑ i, bound i)).baseChange ℝ
  rw [← M.ordinary, M.filtration.ordinary_top_eq]

end RationalFilteredNilmanifold.MultidegreeStructure

end Erdos3

end

section

namespace Erdos3

namespace MultidegreeLieFiltration

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

def restrictBound (bound' : σ → ℕ)
    (hzero : ∀ a, ¬a ≤ bound' → F.layer a = ⊥) :
    MultidegreeLieFiltration σ L s bound' where
  ordinary := F.ordinary
  layer := F.layer
  antitone := F.antitone
  zero_eq_top := F.zero_eq_top
  lie_mem := F.lie_mem
  terminal := hzero
  degree_eq := F.degree_eq

noncomputable def restrictBoundRealOrbit (bound' : σ → ℕ)
    (hzero : ∀ a, ¬a ≤ bound' → F.layer a = ⊥)
    (g : F.realification.PolynomialOrbit) :
    (F.restrictBound bound' hzero).realification.PolynomialOrbit := g

theorem restrictBoundRealOrbit_eval (bound' : σ → ℕ)
    (hzero : ∀ a, ¬a ≤ bound' → F.layer a = ⊥)
    (g : F.realification.PolynomialOrbit) (x : σ → ℤ) :
    (F.restrictBound bound' hzero).realification.polynomialOrbitEval x
        (F.restrictBoundRealOrbit bound' hzero g) =
      F.realification.polynomialOrbitEval x g := rfl

end MultidegreeLieFiltration

namespace RationalFilteredNilmanifold.MultidegreeStructure

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

noncomputable def restrictBound (bound' : σ → ℕ) (hbound : bound' ≤ bound)
    (hzero : ∀ a, ¬a ≤ bound' → M.filtration.layer a = ⊥) :
    D.MultidegreeStructure bound' where
  filtration := M.filtration.restrictBound bound' hzero
  ordinary := M.ordinary
  basis a := M.basis (fun i => ⟨(a i).val, lt_of_lt_of_le (a i).isLt (Nat.add_le_add_right (hbound i) 1)⟩)

theorem restrictBound_complexity (bound' : σ → ℕ) (hbound : bound' ≤ bound)
    (hzero : ∀ a, ¬a ≤ bound' → M.filtration.layer a = ⊥)
    {p : ℝ} (hM : M.ComplexityLE p) :
    (M.restrictBound bound' hbound hzero).ComplexityLE p :=
  ⟨hM.1, fun a => hM.2 (fun i =>
    ⟨(a i).val, lt_of_lt_of_le (a i).isLt (Nat.add_le_add_right (hbound i) 1)⟩)⟩

theorem restrictBound_orbitToOrdinary (bound' : σ → ℕ) (hbound : bound' ≤ bound)
    (hzero : ∀ a, ¬a ≤ bound' → M.filtration.layer a = ⊥)
    (g : M.filtration.realification.PolynomialOrbit) :
    (M.restrictBound bound' hbound hzero).orbitToOrdinary
        (M.filtration.restrictBoundRealOrbit bound' hzero g) = M.orbitToOrdinary g := rfl

end RationalFilteredNilmanifold.MultidegreeStructure

end Erdos3

end

section

namespace Erdos3.MultidegreeLieFiltration

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem weightedLayer_eq_finite (c : σ → ℕ) (n : ℕ) :
    F.weightedLayer c n =
      ⨆ a : {a : ∀ i, Fin (bound i + 1) // n ≤ multidegreeWeight c (fun i => (a i).val)},
        F.layerIdeal (fun i => (a.val i).val) := by
  classical
  apply le_antisymm
  · apply iSup_le
    intro a
    by_cases ha : a.val ≤ bound
    · let b : ∀ i, Fin (bound i + 1) := fun i => ⟨a.val i, Nat.lt_succ_of_le (ha i)⟩
      exact le_iSup_of_le ⟨b, a.property⟩ le_rfl
    · intro x hx
      have h : x = 0 := by
        have hx' : x ∈ F.layer a.val := hx
        simpa only [F.terminal a.val ha, Submodule.mem_bot] using hx'
      rw [h]
      exact LieSubmodule.zero_mem _
  · apply iSup_le
    intro a
    exact F.layer_le_weightedLayer c (fun i => (a.val i).val) n a.property

end Erdos3.MultidegreeLieFiltration

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
  (M : D.MultidegreeStructure bound)

theorem weightedLayer_span (c : σ → ℕ) (n : ℕ) :
    (M.filtration.weightedLayer c n).toSubmodule = Submodule.span ℚ
      (Set.range (fun a : Σ a : {a : ∀ i, Fin (bound i + 1) //
          n ≤ multidegreeWeight c (fun i => (a i).val)},
          Fin (finrank ℚ (M.filtration.layer (fun i => (a.val i).val))) =>
        (M.basis a.1.val a.2 : L))) := by
  rw [M.filtration.weightedLayer_eq_finite]
  simp only [LieSubmodule.iSup_toSubmodule]
  apply le_antisymm
  · apply iSup_le
    intro a
    change M.filtration.layer (fun i => (a.val i).val) ≤ _
    rw [← span_submodule_basis _ (M.basis a.val)]
    apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    exact Submodule.subset_span ⟨⟨a, j⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨⟨a, j⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem a (M.basis a.val j).property

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

structure NativeTwoVariableSplit (s d : ℕ) (p epsilon : ℝ)
    (f : (Fin 2 → ℤ) → ℂ) where
  count : ℕ
  count_pos : 0 < count
  count_bound : (count : ℝ) ≤ Real.exp p
  L : Bool → Type
  [lie : ∀ b, LieRing (L b)]
  [algebra : ∀ b, LieAlgebra ℚ (L b)]
  dim : Bool → ℕ
  [topology : ∀ b, TopologicalSpace (ℝ ⊗[ℚ] L b)]
  [topologicalAdd : ∀ b, IsTopologicalAddGroup (ℝ ⊗[ℚ] L b)]
  [continuousSMul : ∀ b, ContinuousSMul ℝ (ℝ ⊗[ℚ] L b)]
  [hausdorff : ∀ b, T2Space (ℝ ⊗[ℚ] L b)]
  model : ∀ b, RationalFilteredNilmanifold (L b) (∑ _ : Fin 2, s) (dim b)
  multi : ∀ b, (model b).MultidegreeStructure (totalDegreeSplitBound s b)
  complexity : ∀ b, (multi b).ComplexityLE p
  dimension_bound : ∀ b, dim b ≤ 2 ^ (2 * s) * d
  orbit : ∀ b, (multi b).filtration.realification.PolynomialOrbit
  test : ∀ b, Fin count → (model b).Niltest (fun _ : Fin 2 => 1)
  test_norm : ∀ b j, (test b j).normBound ≤ 1
  test_complexity : ∀ b j, (test b j).ComplexityLE p
  test_orbit : ∀ b j, (test b j).orbit = (multi b).orbitToOrdinary (orbit b)
  approximation : ∀ x,
    ‖f x - ∑ j, (test false j).eval x * (test true j).eval x‖ ≤ epsilon

end Erdos3

end

section

namespace Erdos3.MultidegreeLieFiltration

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def replicatedLiePermute (e : ReplicatedPermutation bound) :
    F.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1) ≃ₗ⁅ℚ⁆
      F.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1) :=
  F.squarefreeBlockPermute _ (replicatedPermutation bound e) (replicatedPermutation_block bound e)

theorem replicatedLiePermute_one (x : F.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1)) :
    F.replicatedLiePermute 1 x = x := by
  unfold replicatedLiePermute
  simp only [replicatedPermutation_one]
  exact F.squarefreeBlockPermute_one _ x

theorem replicatedLiePermute_mul (e f : ReplicatedPermutation bound)
    (x : F.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1)) :
    F.replicatedLiePermute (e * f) x = F.replicatedLiePermute e (F.replicatedLiePermute f x) := by
  apply Subtype.ext
  change squarefreePermute (replicatedPermutation bound (e * f)) x.val =
    squarefreePermute (replicatedPermutation bound e)
      (squarefreePermute (replicatedPermutation bound f) x.val)
  rw [replicatedPermutation_mul, squarefreePermute_mul]

theorem replicatedLiePermute_top (e : ReplicatedPermutation bound)
    (x : F.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))
    (hx : x ∈ F.squarefreeMultidegreeLayer (fun j : ReplicatedIndex bound => j.1) (fun _ => 1)) :
    F.replicatedLiePermute e x = x :=
  F.squarefreeBlockPermute_eq_self_top _ _ _ x hx

theorem replicatedLiePermute_ordinary_top (e : ReplicatedPermutation bound)
    (x : F.SquarefreeAlgebra (fun j : ReplicatedIndex bound => j.1))
    (hx : x ∈ (F.squarefreeOrdinaryFiltration (fun j : ReplicatedIndex bound => j.1)).layer
      (Fintype.card (ReplicatedIndex bound))) : F.replicatedLiePermute e x = x := by
  have htop := (F.squarefreeMultidegreeFiltration (fun j : ReplicatedIndex bound => j.1)).ordinary_top_eq
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at htop
  change (F.squarefreeOrdinaryFiltration (fun j : ReplicatedIndex bound => j.1)).layer
    (Fintype.card (ReplicatedIndex bound)) =
      F.squarefreeMultidegreeLayer (fun j : ReplicatedIndex bound => j.1) (fun _ => 1) at htop
  apply F.replicatedLiePermute_top e x
  rw [← htop]
  exact hx

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialPatchShearOrbit
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R]

noncomputable def polynomialSubstitutionPoint
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (x : σ → R) : σ → R :=
  fun i => aeval x (F (X i))

theorem polynomialSubstitutionPoint_aeval
    (F : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (x : σ → R) (P : MvPolynomial σ R) :
    aeval (polynomialSubstitutionPoint F x) P = aeval x (F P) := by
  conv_rhs => rw [MvPolynomial.aeval_unique F, MvPolynomial.comp_aeval_apply]
  rfl

theorem polynomialSubstitutionPoint_comp
    (F G : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (x : σ → R) :
    polynomialSubstitutionPoint (F.comp G) x =
      polynomialSubstitutionPoint G (polynomialSubstitutionPoint F x) := by
  funext i
  exact (polynomialSubstitutionPoint_aeval F x (G (X i))).symm

noncomputable def polynomialPointEquiv
    (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) : Equiv.Perm (σ → R) where
  toFun := polynomialSubstitutionPoint e.symm.toAlgHom
  invFun := polynomialSubstitutionPoint e.toAlgHom
  left_inv x := by
    funext i
    change aeval (polynomialSubstitutionPoint e.symm.toAlgHom x) (e (X i)) = x i
    rw [polynomialSubstitutionPoint_aeval]
    change aeval x (e.symm (e (X i))) = x i
    rw [e.symm_apply_apply, aeval_X]
  right_inv x := by
    funext i
    change aeval (polynomialSubstitutionPoint e.toAlgHom x) (e.symm (X i)) = x i
    rw [polynomialSubstitutionPoint_aeval]
    change aeval x (e (e.symm (X i))) = x i
    rw [e.apply_symm_apply, aeval_X]

theorem polynomialPointEquiv_apply
    (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) (x : σ → R) (i : σ) :
    polynomialPointEquiv e x i = aeval x (e.symm (X i)) := rfl

noncomputable def polynomialPointAction :
    (MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) →* Equiv.Perm (σ → R) where
  toFun := polynomialPointEquiv
  map_one' := by
    ext x i
    change aeval x (X i) = x i
    exact aeval_X x i
  map_mul' e f := by
    ext x i
    change aeval x (f.symm (e.symm (X i))) =
      aeval (polynomialSubstitutionPoint f.symm.toAlgHom x) (e.symm (X i))
    exact (polynomialSubstitutionPoint_aeval f.symm.toAlgHom x (e.symm (X i))).symm

noncomputable def weightedLoweringPointAction (w : σ → ℕ) :
    WeightedLoweringAut w R →* Equiv.Perm (σ → R) :=
  polynomialPointAction.comp (weightedLoweringSubgroup w).subtype

theorem polynomial_map_aeval {S : Type*} [CommRing S] (f : R →+* S)
    (x : σ → R) (P : MvPolynomial σ R) :
    aeval (fun i => f (x i)) (MvPolynomial.map f P) = f (aeval x P) := by
  simpa only [MvPolynomial.aeval_eq_eval, Function.comp_def] using
    (MvPolynomial.map_eval f x P).symm

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*} {w : σ → ℕ}

theorem integerCoefficientPolynomials_aeval {P : MvPolynomial σ ℚ}
    (hP : P ∈ integerCoefficientPolynomials σ) (b : σ → ℤ) :
    ∃ z : ℤ, aeval (fun i => (b i : ℚ)) P = (z : ℚ) := by
  obtain ⟨Q, rfl⟩ := (mem_integerCoefficientPolynomials P).mp hP
  exact ⟨aeval b Q, polynomial_map_aeval (Int.castRingHom ℚ) b Q⟩

theorem integerTupleRatCast_injective :
    Function.Injective (fun b : σ → ℤ => fun i => (b i : ℚ)) := by
  intro b c h
  funext i
  have hi : (b i : ℚ) = (c i : ℚ) := congrFun h i
  exact_mod_cast hi

noncomputable def integerWeightedLoweringPoint (e : WeightedLoweringAut w ℚ)
    (he : e ∈ integerWeightedLoweringSubgroup w) (b : σ → ℤ) : σ → ℤ :=
  fun i => Classical.choose (integerCoefficientPolynomials_aeval
    ((integerWeightedLoweringSubgroup w).inv_mem he i) b)

theorem integerWeightedLoweringPoint_cast (e : WeightedLoweringAut w ℚ)
    (he : e ∈ integerWeightedLoweringSubgroup w) (b : σ → ℤ) :
    (fun i => (integerWeightedLoweringPoint e he b i : ℚ)) =
      weightedLoweringPointAction w e (fun i => (b i : ℚ)) := by
  funext i
  exact (Classical.choose_spec (integerCoefficientPolynomials_aeval
    ((integerWeightedLoweringSubgroup w).inv_mem he i) b)).symm

theorem integerWeightedLoweringPoint_inv (e : WeightedLoweringAut w ℚ)
    (he : e ∈ integerWeightedLoweringSubgroup w) (b : σ → ℤ) :
    integerWeightedLoweringPoint e⁻¹ ((integerWeightedLoweringSubgroup w).inv_mem he)
      (integerWeightedLoweringPoint e he b) = b := by
  apply integerTupleRatCast_injective
  change (fun i => (integerWeightedLoweringPoint e⁻¹ _ (integerWeightedLoweringPoint e he b) i : ℚ)) =
    (fun i => (b i : ℚ))
  rw [integerWeightedLoweringPoint_cast, integerWeightedLoweringPoint_cast, map_inv]
  exact (weightedLoweringPointAction w e).symm_apply_apply _

noncomputable def integerWeightedLoweringPointEquiv (e : WeightedLoweringAut w ℚ)
    (he : e ∈ integerWeightedLoweringSubgroup w) : Equiv.Perm (σ → ℤ) where
  toFun := integerWeightedLoweringPoint e he
  invFun := integerWeightedLoweringPoint e⁻¹ ((integerWeightedLoweringSubgroup w).inv_mem he)
  left_inv := integerWeightedLoweringPoint_inv e he
  right_inv b := by
    apply integerTupleRatCast_injective
    change (fun i => (integerWeightedLoweringPoint e he (integerWeightedLoweringPoint e⁻¹ _ b) i : ℚ)) =
      (fun i => (b i : ℚ))
    rw [integerWeightedLoweringPoint_cast, integerWeightedLoweringPoint_cast, map_inv]
    exact (weightedLoweringPointAction w e).apply_symm_apply _

theorem integerWeightedLoweringPointEquiv_cast (e : WeightedLoweringAut w ℚ)
    (he : e ∈ integerWeightedLoweringSubgroup w) (b : σ → ℤ) :
    (fun i => (integerWeightedLoweringPointEquiv e he b i : ℚ)) =
      weightedLoweringPointAction w e (fun i => (b i : ℚ)) :=
  integerWeightedLoweringPoint_cast e he b

end Erdos3

end

section

namespace Erdos3

open MvPolynomial Module

variable {σ : Type*} [Fintype σ] {w : σ → ℕ}

theorem polynomialShear_integral_iff (D : PolynomialShearLieAlgebra w ℚ) :
    (∀ i, D.val (X i) ∈ integerCoefficientPolynomials σ) ↔
      ∀ a : PolynomialShearIndex w, ∃ z : ℤ, (polynomialShearBasis (R := ℚ) w).repr D a = (z : ℚ) := by
  constructor
  · intro h a
    exact (mem_integerCoefficientPolynomials_iff _).mp (h a.1) a.2.val
  · intro h i
    apply (mem_integerCoefficientPolynomials_iff _).mpr
    intro a
    by_cases ha : Finsupp.weight w a + 1 ≤ w i
    · exact h ⟨i, a, ha⟩
    · refine ⟨0, ?_⟩
      apply not_ne_iff.mp
      intro hc
      apply ha
      exact D.property i (MvPolynomial.mem_support_iff.mpr hc)

variable [Fintype (PolynomialShearIndex w)]

theorem polynomialShear_integralVector_iff (D : PolynomialShearLieAlgebra w ℚ) :
    (∀ i, D.val (X i) ∈ integerCoefficientPolynomials σ) ↔
      IntegralVector ((polynomialShearBasis (R := ℚ) w).equivFun D) := by
  rw [polynomialShear_integral_iff]
  constructor
  · intro h
    choose z hz using h
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩ a
    exact ⟨z a, hz a⟩

theorem polynomialShear_denominatorGrid_iff (B : ℕ) (D : PolynomialShearLieAlgebra w ℚ) :
    (polynomialShearBasis (R := ℚ) w).equivFun D ∈ denominatorGrid B ↔
      ∀ i, ((B : ℚ) • D).val (X i) ∈ integerCoefficientPolynomials σ := by
  change IntegralVector ((B : ℚ) • (polynomialShearBasis (R := ℚ) w).equivFun D) ↔ _
  rw [← map_smul]
  exact (polynomialShear_integralVector_iff _).symm

theorem polynomialShear_scaledGrid_normalize (B : ℕ) (hB : 0 < B)
    (D : PolynomialShearLieAlgebra w ℚ)
    (hD : (polynomialShearBasis (R := ℚ) w).equivFun D ∈ scaledIntegerGrid B) :
    ∀ i, ((B : ℚ)⁻¹ • D).val (X i) ∈ integerCoefficientPolynomials σ := by
  obtain ⟨z, hz⟩ := hD
  apply (polynomialShear_integralVector_iff _).mpr
  have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  have hv : (polynomialShearBasis (R := ℚ) w).equivFun ((B : ℚ)⁻¹ • D) = fun i => (z i : ℚ) := by
    rw [map_smul, hz, smul_smul, inv_mul_cancel₀ hBq, one_smul]
  exact ⟨z, congrFun hv⟩

end Erdos3

end

section

namespace Erdos3

open MvPolynomial Module

variable {σ : Type*} {w : σ → ℕ}

theorem polynomialShearMonomial_pderiv (a : PolynomialShearIndex w) :
    (polynomialShearMonomial (R := ℚ) w a).val =
      monomial a.2.val (1 : ℚ) • pderiv a.1 := by
  classical
  apply MvPolynomial.derivation_ext
  intro i
  rw [polynomialShearMonomial_X]
  change (if i = a.1 then monomial a.2.val (1 : ℚ) else 0) =
    monomial a.2.val (1 : ℚ) * pderiv a.1 (X i)
  by_cases h : i = a.1
  · subst i
    simp
  · simp [h]

theorem polynomialShearMonomial_monomial (a : PolynomialShearIndex w)
    (b : σ →₀ ℕ) (c : ℚ) :
    (polynomialShearMonomial (R := ℚ) w a).val (monomial b c) =
      monomial (a.2.val + (b - Finsupp.single a.1 1)) (c * b a.1) := by
  rw [polynomialShearMonomial_pderiv]
  change monomial a.2.val (1 : ℚ) * pderiv a.1 (monomial b c) = _
  rw [pderiv_monomial, monomial_mul_monomial, one_mul]

theorem polynomialShearMonomial_bracket_X [DecidableEq σ] (a b : PolynomialShearIndex w) (i : σ) :
    (⁅polynomialShearMonomial (R := ℚ) w a, polynomialShearMonomial w b⁆).val (X i) =
      (if i = b.1 then monomial (a.2.val + (b.2.val - Finsupp.single a.1 1)) (b.2.val a.1 : ℚ) else 0) -
      (if i = a.1 then monomial (b.2.val + (a.2.val - Finsupp.single b.1 1)) (a.2.val b.1 : ℚ) else 0) := by
  classical
  change ⁅(polynomialShearMonomial (R := ℚ) w a).val,
    (polynomialShearMonomial (R := ℚ) w b).val⁆ (X i) = _
  rw [Derivation.commutator_apply, polynomialShearMonomial_X, polynomialShearMonomial_X]
  split_ifs <;> simp only [map_zero, polynomialShearMonomial_monomial, one_mul]

noncomputable def polynomialShearBracketCoefficient (a b c : PolynomialShearIndex w) : ℤ := by
  classical
  exact (if c.1 = b.1 then
      if a.2.val + (b.2.val - Finsupp.single a.1 1) = c.2.val then (b.2.val a.1 : ℤ) else 0 else 0) -
    (if c.1 = a.1 then
      if b.2.val + (a.2.val - Finsupp.single b.1 1) = c.2.val then (a.2.val b.1 : ℤ) else 0 else 0)

variable [Fintype σ]

theorem polynomialShear_structureConstants (a b c : PolynomialShearIndex w) :
    lieStructureConstants (polynomialShearBasis w) a b c =
      (polynomialShearBracketCoefficient a b c : ℚ) := by
  classical
  rw [lieStructureConstants, polynomialShearBasis_repr,
    polynomialShearBasis_eq_monomial, polynomialShearBasis_eq_monomial,
    polynomialShearMonomial_bracket_X, coeff_sub]
  simp only [polynomialShearBracketCoefficient, Int.cast_sub, Int.cast_ite,
    Int.cast_natCast, Int.cast_zero]
  split_ifs <;> simp_all [coeff_monomial]

omit [Fintype σ] in
theorem polynomialShearBracketCoefficient_natAbs_le (s : ℕ)
    (hpos : ∀ i, 0 < w i) (hw : ∀ i, w i ≤ s) (a b c : PolynomialShearIndex w) :
    (polynomialShearBracketCoefficient a b c).natAbs ≤ 2 * s := by
  classical
  have ha : a.2.val b.1 ≤ s := (Finsupp.le_weight w (hpos b.1).ne' a.2.val).trans
    ((Nat.le_add_right _ 1).trans (a.2.property.trans (hw a.1)))
  have hb : b.2.val a.1 ≤ s := (Finsupp.le_weight w (hpos a.1).ne' b.2.val).trans
    ((Nat.le_add_right _ 1).trans (b.2.property.trans (hw b.1)))
  unfold polynomialShearBracketCoefficient
  have hleft : (if c.1 = b.1 then
      if a.2.val + (b.2.val - Finsupp.single a.1 1) = c.2.val then (b.2.val a.1 : ℤ) else 0 else 0).natAbs ≤ s := by
    split_ifs <;> simp_all
  have hright : (if c.1 = a.1 then
      if b.2.val + (a.2.val - Finsupp.single b.1 1) = c.2.val then (a.2.val b.1 : ℤ) else 0 else 0).natAbs ≤ s := by
    split_ifs <;> simp_all
  exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add hleft hright).trans_eq (by omega))

theorem polynomialShear_structureConstants_height (s : ℕ)
    (hpos : ∀ i, 0 < w i) (hw : ∀ i, w i ≤ s) (a b c : PolynomialShearIndex w) :
    RationalHeightLE (lieStructureConstants (polynomialShearBasis w) a b c) (2 * s + 1) := by
  rw [polynomialShear_structureConstants]
  constructor
  · simpa using (polynomialShearBracketCoefficient_natAbs_le s hpos hw a b c).trans
      (Nat.le_succ (2 * s))
  · simp

end Erdos3

end

section

namespace Erdos3

open MvPolynomial Module
open scoped TensorProduct

variable {σ : Type*}

noncomputable def polynomialShearLattice (w : σ → ℕ) (s : ℕ) (hw : ∀ i, w i ≤ s) :
    Subgroup (polynomialShearFiltration w s hw).Group :=
  (integerWeightedLoweringSubgroup w).comap (polynomialShearBCHEquiv w s hw).toMonoidHom

theorem mem_polynomialShearLattice (w : σ → ℕ) (s : ℕ) (hw : ∀ i, w i ≤ s)
    (g : (polynomialShearFiltration w s hw).Group) :
    g ∈ polynomialShearLattice w s hw ↔
      polynomialShearExpAut g.coord ∈ integerWeightedLoweringSubgroup w := Iff.rfl

variable [Fintype σ] {w : σ → ℕ} [Fintype (PolynomialShearIndex w)]

theorem polynomialShearLattice_inner_grid (s : ℕ) (hw : ∀ i, w i ≤ s) :
    scaledIntegerGrid s.factorial ⊆
      bchSubgroupCoordinates (polynomialShearBasis w) (polynomialShearLattice w s hw) := by
  intro x hx
  let D := (polynomialShearBasis (R := ℚ) w).equivFun.symm x
  have hD : (polynomialShearBasis (R := ℚ) w).equivFun D ∈ scaledIntegerGrid s.factorial := by
    simpa only [D, LinearEquiv.apply_symm_apply] using hx
  have hI := polynomialShear_scaledGrid_normalize s.factorial (Nat.factorial_pos s) D hD
  have he := polynomialShear_factorial_exp_integral s hw ((s.factorial : ℚ)⁻¹ • D) hI
  have hc : (s.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero s)
  rw [smul_smul, mul_inv_cancel₀ hc, one_smul] at he
  exact he

theorem polynomialShearLattice_outer_grid (s : ℕ) (hw : ∀ i, w i ≤ s) :
    bchSubgroupCoordinates (polynomialShearBasis w) (polynomialShearLattice w s hw) ⊆
      denominatorGrid s.factorial := by
  intro x hx
  let D := (polynomialShearBasis (R := ℚ) w).equivFun.symm x
  have hE : polynomialShearExpAut D ∈ integerWeightedLoweringSubgroup w := hx
  have hI (i : σ) := polynomialShear_factorial_log_integral s hw (polynomialShearExpAut D) hE i
  simp only [polynomialShearLog_exp] at hI
  have h := (polynomialShear_denominatorGrid_iff s.factorial D).mpr hI
  simpa only [D, LinearEquiv.apply_symm_apply] using h

noncomputable def polynomialShearRealLattice (s : ℕ) (hw : ∀ i, w i ≤ s) :
    Subgroup (polynomialShearFiltration w s hw).realification.Group :=
  (polynomialShearLattice w s hw).map NilpotentLieBCHGroup.realificationHom

variable [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)]
  [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)]

theorem polynomialShearRealLattice_closed_discrete (s : ℕ) (hw : ∀ i, w i ≤ s) :
    IsClosed (polynomialShearRealLattice s hw : Set (polynomialShearFiltration w s hw).realification.Group) ∧
      IsDiscrete (polynomialShearRealLattice s hw : Set (polynomialShearFiltration w s hw).realification.Group) :=
  NilpotentLieBCHGroup.realification_subgroup_closed_discrete (polynomialShearBasis w)
    (polynomialShearLattice w s hw) s.factorial (Nat.factorial_pos s)
    (polynomialShearLattice_outer_grid s hw)

theorem polynomialShearRealLattice_quotient_compact (s : ℕ) (hw : ∀ i, w i ≤ s) :
    CompactSpace ((polynomialShearFiltration w s hw).realification.Group ⧸ polynomialShearRealLattice s hw) :=
  compactSpace_realification_quotient (polynomialShearBasis w)
    (polynomialShearLattice w s hw) s.factorial (Nat.factorial_pos s)
    (polynomialShearLattice_inner_grid s hw)

end Erdos3

end

section

namespace Erdos3

open Module

variable {σ : Type*} [Fintype σ] (w : σ → ℕ) [Fintype (PolynomialShearIndex w)]

noncomputable def polynomialShearIndexOrder :
    PolynomialShearIndex w ≃ Fin (Fintype.card (PolynomialShearIndex w)) :=
  let ρ := Fintype.equivFin (PolynomialShearIndex w)
  let u := fun j => polynomialShearDeficit w (ρ.symm j)
  ρ.trans (Tuple.sort u).symm

noncomputable def polynomialShearOrderedBasis :
    Basis (Fin (Fintype.card (PolynomialShearIndex w))) ℚ (PolynomialShearLieAlgebra w ℚ) :=
  (polynomialShearBasis w).reindex (polynomialShearIndexOrder w)

noncomputable def polynomialShearOrderedWeight (j : Fin (Fintype.card (PolynomialShearIndex w))) : ℕ :=
  polynomialShearDeficit w ((polynomialShearIndexOrder w).symm j)

omit [Fintype σ] in
theorem polynomialShearOrderedWeight_monotone : Monotone (polynomialShearOrderedWeight w) :=
  Tuple.monotone_sort (fun j => polynomialShearDeficit w ((Fintype.equivFin (PolynomialShearIndex w)).symm j))

omit [Fintype σ] in
theorem polynomialShearOrderedWeight_pos (j : Fin (Fintype.card (PolynomialShearIndex w))) :
    0 < polynomialShearOrderedWeight w j := polynomialShearDeficit_pos w _

omit [Fintype σ] in
theorem polynomialShearOrderedWeight_le (s : ℕ) (hw : ∀ i, w i ≤ s)
    (j : Fin (Fintype.card (PolynomialShearIndex w))) : polynomialShearOrderedWeight w j ≤ s :=
  polynomialShearDeficit_le w s hw _

theorem polynomialShearOrderedBasis_layers (r : ℕ) :
    polynomialShearLayer (R := ℚ) w r = Submodule.span ℚ
      (polynomialShearOrderedBasis w '' {j | r ≤ polynomialShearOrderedWeight w j}) := by
  change polynomialShearLayer w r = Submodule.span ℚ
    (((polynomialShearBasis (R := ℚ) w).reindex (polynomialShearIndexOrder w)) ''
      {j | r ≤ polynomialShearDeficit w ((polynomialShearIndexOrder w).symm j)})
  rw [basis_reindex_span_weights, polynomialShearLayer_span]

theorem polynomialShearOrderedBasis_central (s : ℕ) (hw : ∀ i, w i ≤ s) :
    IsCentralLieBasis (polynomialShearOrderedBasis w) :=
  centralLieBasis_of_sorted_filtration (polynomialShearFiltration w s hw)
    (polynomialShearOrderedBasis w) (polynomialShearOrderedWeight w)
    (polynomialShearOrderedWeight_monotone w) (polynomialShearOrderedBasis_layers w)

theorem polynomialShearOrderedBasis_structure_height (s : ℕ)
    (hpos : ∀ i, 0 < w i) (hw : ∀ i, w i ≤ s) (a b c) :
    RationalHeightLE (lieStructureConstants (polynomialShearOrderedBasis w) a b c) (2 * s + 1) := by
  rw [polynomialShearOrderedBasis, lieStructureConstants_reindex]
  exact polynomialShear_structureConstants_height s hpos hw _ _ _

theorem polynomialShearOrderedBasis_inner_grid (s : ℕ) (hw : ∀ i, w i ≤ s) :
    scaledIntegerGrid s.factorial ⊆
      bchSubgroupCoordinates (polynomialShearOrderedBasis w) (polynomialShearLattice w s hw) :=
  bchSubgroup_inner_grid_reindex (polynomialShearBasis w) (polynomialShearIndexOrder w) _
    (polynomialShearLattice_inner_grid s hw)

theorem polynomialShearOrderedBasis_outer_grid (s : ℕ) (hw : ∀ i, w i ≤ s) :
    bchSubgroupCoordinates (polynomialShearOrderedBasis w) (polynomialShearLattice w s hw) ⊆
      denominatorGrid s.factorial :=
  bchSubgroup_outer_grid_reindex (polynomialShearBasis w) (polynomialShearIndexOrder w) _
    (polynomialShearLattice_outer_grid s hw)

theorem polynomialShearIndex_card_le (s : ℕ) (hpos : ∀ i, 0 < w i) (hw : ∀ i, w i ≤ s) :
    Fintype.card (PolynomialShearIndex w) ≤ Fintype.card σ * (Fintype.card σ + 1) ^ s := by
  rw [← finrank_eq_card_basis (polynomialShearBasis (R := ℚ) w)]
  exact polynomialShear_finrank_le w hpos s hw

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*} [Fintype σ] (w : σ → ℕ) (s : ℕ) (hw : ∀ i, w i ≤ s)

noncomputable def polynomialShearRealPointAction :
    (polynomialShearFiltration w s hw).realification.Group →* Equiv.Perm (σ → ℝ) :=
  (weightedLoweringPointAction w).comp (polynomialShearRealAutEquiv w s hw).toMonoidHom

theorem polynomialShearRealPointAction_rational
    (g : (polynomialShearFiltration w s hw).Group) (x : σ → ℚ) :
    polynomialShearRealPointAction w s hw (NilpotentLieBCHGroup.realificationHom g)
        (fun i => (x i : ℝ)) =
      fun i => (weightedLoweringPointAction w (polynomialShearBCHEquiv w s hw g) x i : ℝ) := by
  funext i
  have h :
      (polynomialShearRealAutEquiv w s hw (NilpotentLieBCHGroup.realificationHom g)).val.symm (X i) =
      MvPolynomial.map (algebraMap ℚ ℝ) ((polynomialShearBCHEquiv w s hw g).val.symm (X i)) := by
    simpa only [map_inv, MvPolynomial.map_X, Subgroup.coe_inv, AlgEquiv.aut_inv] using
      polynomialShearRealAutEquiv_rational w s hw g⁻¹ (X i)
  change aeval (fun j => (x j : ℝ))
      ((polynomialShearRealAutEquiv w s hw (NilpotentLieBCHGroup.realificationHom g)).val.symm (X i)) =
    (aeval x ((polynomialShearBCHEquiv w s hw g).val.symm (X i)) : ℝ)
  rw [h]
  exact polynomial_map_aeval (algebraMap ℚ ℝ) x _

theorem polynomialShearRealLattice_integer_permutation
    (γ : (polynomialShearFiltration w s hw).realification.Group)
    (hγ : γ ∈ polynomialShearRealLattice s hw) :
    ∃ e : Equiv.Perm (σ → ℤ), ∀ b,
      polynomialShearRealPointAction w s hw γ (fun i => (b i : ℝ)) =
        fun i => (e b i : ℝ) := by
  obtain ⟨g, hg, rfl⟩ := hγ
  let e := integerWeightedLoweringPointEquiv (polynomialShearBCHEquiv w s hw g) hg
  refine ⟨e, fun b => ?_⟩
  have h := congrArg (fun x : σ → ℚ => fun i => (x i : ℝ))
    (integerWeightedLoweringPointEquiv_cast (polynomialShearBCHEquiv w s hw g) hg b)
  have hr := polynomialShearRealPointAction_rational w s hw g (fun i => (b i : ℚ))
  simpa only [Rat.cast_intCast] using hr.trans h.symm

end Erdos3

end

section

namespace Erdos3

variable {σ : Type*} [Fintype σ] (w : σ → ℕ) (s : ℕ) (hw : ∀ i, w i ≤ s)

noncomputable def polynomialShearOrbitSum (K : (σ → ℝ) → ℝ)
    (g : (polynomialShearFiltration w s hw).realification.Group) : ℝ :=
  ∑' b : σ → ℤ, K (polynomialShearRealPointAction w s hw g (fun i => (b i : ℝ)))

theorem polynomialShearOrbitSum_lattice (K : (σ → ℝ) → ℝ)
    (g γ : (polynomialShearFiltration w s hw).realification.Group)
    (hγ : γ ∈ polynomialShearRealLattice s hw) :
    polynomialShearOrbitSum w s hw K (g * γ) = polynomialShearOrbitSum w s hw K g := by
  obtain ⟨e, he⟩ := polynomialShearRealLattice_integer_permutation w s hw γ hγ
  unfold polynomialShearOrbitSum
  simp_rw [map_mul, Equiv.Perm.mul_apply, he]
  exact e.tsum_eq (fun b : σ → ℤ => K (polynomialShearRealPointAction w s hw g (fun i => (b i : ℝ))))

noncomputable def polynomialShearQuotientSum (K : (σ → ℝ) → ℝ) :
    ((polynomialShearFiltration w s hw).realification.Group ⧸ polynomialShearRealLattice s hw) → ℝ :=
  Quotient.lift (polynomialShearOrbitSum w s hw K) (fun g h hgh => by
    have hi := polynomialShearOrbitSum_lattice w s hw K g (g⁻¹ * h)
      (QuotientGroup.leftRel_apply.mp hgh)
    simpa only [mul_inv_cancel_left] using hi.symm)

theorem polynomialShearQuotientSum_mk (K : (σ → ℝ) → ℝ)
    (g : (polynomialShearFiltration w s hw).realification.Group) :
    polynomialShearQuotientSum w s hw K (QuotientGroup.mk g) =
      polynomialShearOrbitSum w s hw K g := rfl

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

namespace PolynomialSlots

variable {σ : Type*} {d : ℕ} {w : Fin d → ℕ}

noncomputable def shearGroupLift (A : PolynomialSlots σ d w)
    (s : ℕ) (hw : ∀ i, w i ≤ s) (t : σ → ℝ) :
    (polynomialShearFiltration w s hw).realification.Group :=
  (polynomialShearRealAutEquiv w s hw).symm (A.loweringAt t)⁻¹

theorem shearGroupLift_point (A : PolynomialSlots σ d w)
    (s : ℕ) (hw : ∀ i, w i ≤ s) (t : σ → ℝ) (b : Fin d → ℝ) :
    polynomialShearRealPointAction w s hw (A.shearGroupLift s hw t) b = A.loweringPoint t b := by
  change weightedLoweringPointAction w
    (polynomialShearRealAutEquiv w s hw ((polynomialShearRealAutEquiv w s hw).symm (A.loweringAt t)⁻¹)) b = _
  rw [MulEquiv.apply_symm_apply]
  rfl

end PolynomialSlots

namespace PolynomialPatch

variable {σ : Type*} {s d : ℕ}

noncomputable def shearKernel (A : PolynomialPatch σ s d) (x : Fin d → ℝ) : ℝ :=
  A.kernel.value (fun i => aeval x (A.form.topResidualEquiv (X i)))

noncomputable def shearObservable (A : PolynomialPatch σ s d) :
    ((polynomialShearFiltration A.weight s A.weight_le).realification.Group ⧸
      polynomialShearRealLattice s A.weight_le) → ℝ :=
  polynomialShearQuotientSum A.weight s A.weight_le A.shearKernel

theorem value_eq_shearOrbitSum (A : PolynomialPatch σ s d) (t : σ → ℝ) :
    A.value t = polynomialShearOrbitSum A.weight s A.weight_le A.shearKernel
      (A.form.shearGroupLift s A.weight_le t) := by
  rw [A.value_top_factorization]
  unfold polynomialShearOrbitSum
  simp_rw [PolynomialSlots.shearGroupLift_point]
  rfl

theorem value_eq_shearObservable (A : PolynomialPatch σ s d) (t : σ → ℝ) :
    A.value t = A.shearObservable
      (QuotientGroup.mk (A.form.shearGroupLift s A.weight_le t)) :=
  A.value_eq_shearOrbitSum t

end PolynomialPatch

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {τ : Type*} [Fintype τ] (w : τ → ℕ)

theorem polynomialShearRealificationEquiv_repr (D : ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ) :
    (polynomialShearBasis (R := ℝ) w).repr (polynomialShearRealificationEquiv w D) =
      ((polynomialShearBasis (R := ℚ) w).baseChange ℝ).repr D := by
  have he : polynomialShearRealificationEquiv w D = polynomialShearRealificationLinearEquiv w D :=
    DFunLike.congr_fun (polynomialShearRealificationMap_eq w) D
  rw [he]
  change (polynomialShearBasis (R := ℝ) w).repr
    ((polynomialShearBasis (R := ℝ) w).repr.symm
      (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).repr D)) = _
  exact LinearEquiv.apply_symm_apply _ _

theorem polynomialShearRealificationEquiv_symm_repr (D : PolynomialShearLieAlgebra w ℝ) :
    ((polynomialShearBasis (R := ℚ) w).baseChange ℝ).repr
        ((polynomialShearRealificationEquiv w).symm D) =
      (polynomialShearBasis (R := ℝ) w).repr D := by
  rw [← polynomialShearRealificationEquiv_repr, LieEquiv.apply_symm_apply]

theorem polynomialShearRealAutEquiv_symm_coord (s : ℕ) (hw : ∀ i, w i ≤ s)
    (e : WeightedLoweringAut w ℝ) :
    polynomialShearRealificationEquiv w ((polynomialShearRealAutEquiv w s hw).symm e).coord =
      polynomialShearLog e := by
  change polynomialShearRealificationEquiv w ((polynomialShearRealificationEquiv w).symm
    (polynomialShearLog e)) = _
  exact LieEquiv.apply_symm_apply _ _

namespace PolynomialSlots

variable {σ : Type*} {d : ℕ} {v : Fin d → ℕ}

theorem shearGroupLift_coordinate (A : PolynomialSlots σ d v)
    (s : ℕ) (hv : ∀ i, v i ≤ s) (t : σ → ℝ) (a : PolynomialShearIndex v) :
    ((polynomialShearBasis (R := ℚ) v).baseChange ℝ).repr (A.shearGroupLift s hv t).coord a =
      -(polynomialShearBasis (R := ℝ) v).repr (polynomialShearLog (A.loweringAt t)) a := by
  change ((polynomialShearBasis (R := ℚ) v).baseChange ℝ).repr
    (((polynomialShearRealAutEquiv v s hv).symm (A.loweringAt t)⁻¹).coord) a = _
  rw [map_inv, NilpotentLieBCHGroup.coord_inv, map_neg, Finsupp.neg_apply]
  rw [← polynomialShearRealificationEquiv_repr, polynomialShearRealAutEquiv_symm_coord]

end PolynomialSlots
end Erdos3

end

section

namespace Erdos3.PolynomialSlots

open MvPolynomial Module
open scoped TensorProduct

variable {σ : Type*} {d : ℕ} {w : Fin d → ℕ}

noncomputable def shearCoordinatePolynomial (A : PolynomialSlots σ d w)
    (a : PolynomialShearIndex w) : MvPolynomial σ ℝ :=
  -polynomialSlotCoefficient a.2.val (A.symbolicLogSlot a.1)

theorem shearCoordinatePolynomial_degree (A : PolynomialSlots σ d w) (a : PolynomialShearIndex w) :
    A.shearCoordinatePolynomial a ∈ weightedSupportLE (fun _ : σ => 1) (polynomialShearDeficit w a) := by
  exact (weightedSupportLE _ _).neg_mem
    (polynomialSlotCoefficient_degree (fun _ : σ => 1) w (A.symbolicLogSlot_degree a.1) a.2.val)

theorem shearCoordinatePolynomial_eval (A : PolynomialSlots σ d w)
    (s : ℕ) (hw : ∀ i, w i ≤ s) (t : σ → ℝ) (a : PolynomialShearIndex w) :
    aeval t (A.shearCoordinatePolynomial a) =
      ((polynomialShearBasis (R := ℚ) w).baseChange ℝ).repr (A.shearGroupLift s hw t).coord a := by
  rw [shearGroupLift_coordinate, polynomialShearBasis_repr]
  unfold shearCoordinatePolynomial
  rw [map_neg, polynomialSlotCoefficient_eval]
  change -(patchParameterSpecialization t (A.symbolicLogSlot a.1)).coeff a.2.val = _
  rw [symbolicLogSlot_specialization]

end Erdos3.PolynomialSlots

end

section

namespace Erdos3.PolynomialSlots

open MvPolynomial Module VectorPolynomial
open scoped TensorProduct

variable {σ : Type*} {d : ℕ} {w : Fin d → ℕ} [Fintype (PolynomialShearIndex w)]

noncomputable def shearLogPolynomial (A : PolynomialSlots σ d w) :
    VectorPolynomial σ ℚ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ) :=
  VectorPolynomial.ofCoordinates ((polynomialShearBasis (R := ℚ) w).baseChange ℝ)
    A.shearCoordinatePolynomial

theorem shearLogPolynomial_coordinate (A : PolynomialSlots σ d w) (a : PolynomialShearIndex w) :
    VectorPolynomial.coordinate
      (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).coord a).toAddMonoidHom A.shearLogPolynomial =
      A.shearCoordinatePolynomial a :=
  VectorPolynomial.coordinate_ofCoordinates _ _ _

theorem shearLogPolynomial_adapted (A : PolynomialSlots σ d w)
    (s : ℕ) (hw : ∀ i, w i ≤ s) :
    (polynomialShearFiltration w s hw).realification.Adapted (fun _ : σ => 1) A.shearLogPolynomial := by
  rw [NilpotentLieFiltration.adapted_iff_coefficients]
  intro α
  apply ((polynomialShearFiltration w s hw).real_mem_layer_iff_basis_coordinates
    (polynomialShearBasis (R := ℚ) w) (polynomialShearDeficit w)
    (fun j => polynomialShearLayer_span w j) _ _).mpr
  intro a ha
  change (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).coord a)
    (VectorPolynomial.coefficients A.shearLogPolynomial α) = 0
  have hc := congrArg (fun polynomial : MvPolynomial σ ℝ => polynomial.coeff α)
    (A.shearLogPolynomial_coordinate a)
  rw [VectorPolynomial.coeff_coordinate] at hc
  apply hc.trans
  by_contra h
  have hb : Finsupp.weight (fun _ : σ => 1) α ≤ polynomialShearDeficit w a :=
    A.shearCoordinatePolynomial_degree a (MvPolynomial.mem_support_iff.mpr h)
  exact ha hb

theorem shearLogPolynomial_eval (A : PolynomialSlots σ d w)
    (s : ℕ) (hw : ∀ i, w i ≤ s) (t : σ → ℝ) :
    VectorPolynomial.eval₂ t A.shearLogPolynomial = (A.shearGroupLift s hw t).coord := by
  apply ((polynomialShearBasis (R := ℚ) w).baseChange ℝ).repr.injective
  ext a
  change (((polynomialShearBasis (R := ℚ) w).baseChange ℝ).coord a)
    (VectorPolynomial.eval₂ t A.shearLogPolynomial) = _
  rw [VectorPolynomial.coordinate_eval₂, shearLogPolynomial_coordinate]
  exact A.shearCoordinatePolynomial_eval s hw t a

noncomputable def shearPolynomialOrbit (A : PolynomialSlots σ d w)
    (s : ℕ) (hw : ∀ i, w i ≤ s) :
    (polynomialShearFiltration w s hw).realification.PolynomialOrbit (fun _ : σ => 1) :=
  NilpotentLieFiltration.polynomialOrbitOfLog A.shearLogPolynomial (A.shearLogPolynomial_adapted s hw)

theorem shearPolynomialOrbit_realEval (A : PolynomialSlots σ d w)
    (s : ℕ) (hw : ∀ i, w i ≤ s) (t : σ → ℝ) :
    (polynomialShearFiltration w s hw).realification.polynomialOrbitRealEval
      (fun _ : σ => 1) t (A.shearPolynomialOrbit s hw) = A.shearGroupLift s hw t := by
  apply NilpotentLieBCHGroup.ext
  exact A.shearLogPolynomial_eval s hw t

theorem shearPolynomialOrbit_integerEval (A : PolynomialSlots σ d w)
    (s : ℕ) (hw : ∀ i, w i ≤ s) (t : σ → ℤ) :
    (polynomialShearFiltration w s hw).realification.polynomialOrbitEval
      (fun _ : σ => 1) t (A.shearPolynomialOrbit s hw) =
      A.shearGroupLift s hw (fun i => (t i : ℝ)) := by
  rw [← NilpotentLieFiltration.polynomialOrbitRealEval_integer]
  exact A.shearPolynomialOrbit_realEval s hw _

end Erdos3.PolynomialSlots

end

section

namespace Erdos3.PolynomialPatch

variable {σ : Type*} {s d : ℕ}

noncomputable def shearOrbit (A : PolynomialPatch σ s d) :
    (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fun _ : σ => 1) := by
  letI := polynomialShearIndexFintype A.weight (fun i => A.weight_pos i)
  exact A.form.shearPolynomialOrbit s A.weight_le

theorem shearOrbit_realEval (A : PolynomialPatch σ s d) (t : σ → ℝ) :
    (polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitRealEval
      (fun _ : σ => 1) t A.shearOrbit = A.form.shearGroupLift s A.weight_le t := by
  let := polynomialShearIndexFintype A.weight (fun i => A.weight_pos i)
  exact A.form.shearPolynomialOrbit_realEval s A.weight_le t

theorem shearOrbit_integerEval (A : PolynomialPatch σ s d) (t : σ → ℤ) :
    (polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitEval
      (fun _ : σ => 1) t A.shearOrbit =
      A.form.shearGroupLift s A.weight_le (fun i => (t i : ℝ)) := by
  rw [← NilpotentLieFiltration.polynomialOrbitRealEval_integer, shearOrbit_realEval]

theorem value_eq_shearOrbit_observable (A : PolynomialPatch σ s d) (t : σ → ℝ) :
    A.value t = A.shearObservable (QuotientGroup.mk
      ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitRealEval
        (fun _ : σ => 1) t A.shearOrbit)) := by
  rw [shearOrbit_realEval]
  exact A.value_eq_shearObservable t

theorem value_integer_eq_shearOrbit_observable (A : PolynomialPatch σ s d) (t : σ → ℤ) :
    A.value (fun i => (t i : ℝ)) = A.shearObservable (QuotientGroup.mk
      ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitEval
        (fun _ : σ => 1) t A.shearOrbit)) := by
  rw [shearOrbit_integerEval]
  exact A.value_eq_shearObservable _

end Erdos3.PolynomialPatch

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedLoweringTriangular
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R]

theorem aeval_eq_of_weightedSupportLT {w : σ → ℕ} {n : ℕ} {P : MvPolynomial σ R}
    (hP : P ∈ weightedSupportLT w n) (x y : σ → R)
    (hxy : ∀ i, w i < n → x i = y i) : aeval x P = aeval y P := by
  classical
  rw [← P.support_sum_monomial_coeff]
  simp only [map_sum, aeval_monomial]
  apply Finset.sum_congr rfl
  intro α hα
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact congrArg (fun z => z ^ α i)
    (hxy i ((Finsupp.le_weight_of_ne_zero' w (Finsupp.mem_support_iff.mp hi)).trans_lt (hP hα)))

variable {d : ℕ} {w : Fin d → ℕ}

theorem weightedLoweringSubstitution_difference (e : WeightedLoweringAut w R) (hw : Monotone w)
    (i : Fin d) (x y : Fin d → R) (hxy : ∀ j, j < i → x j = y j) :
    polynomialSubstitutionPoint e.val.toAlgHom x i - x i =
      polynomialSubstitutionPoint e.val.toAlgHom y i - y i := by
  have h := aeval_eq_of_weightedSupportLT (e.property i) x y (fun j hj =>
    hxy j (lt_of_not_ge (fun hij => (not_le_of_gt hj) (hw hij))))
  change aeval x (e.val (X i)) - x i = aeval y (e.val (X i)) - y i
  simpa only [map_sub, aeval_X] using h

theorem weightedLoweringSubstitution_prefix (e : WeightedLoweringAut w R) (hw : Monotone w)
    (i : Fin d) (x y : Fin d → R) (hxy : ∀ j, j < i → x j = y j)
    (j : Fin d) (hj : j < i) :
    polynomialSubstitutionPoint e.val.toAlgHom x j =
      polynomialSubstitutionPoint e.val.toAlgHom y j := by
  have h := weightedLoweringSubstitution_difference e hw j x y
    (fun k hk => hxy k (hk.trans hj))
  rw [hxy j hj] at h
  simpa only [sub_add_cancel] using congrArg (fun z => z + y j) h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerSectionFactorization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem subspaceArrayFunctional_integer_section {I S J : Type*}
    [Fintype I] [Fintype S] [Fintype J] [DecidableEq I] [DecidableEq S]
    (U : Submodule ℝ (J → ℝ)) (E : Matrix S I ℚ) (T : Matrix I S ℚ)
    (hT : E * T * E = E) (frequency : Matrix I J ℤ)
    (M : (S → U) →ₗ[ℝ] ℝ)
    (hfactor : ∀ x, subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) x =
      M (matrixModuleAction (fun s i => (E s i : ℝ)) x)) (x : I → U) :
    subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) x =
      subspaceArrayFunctional U (fun s a => (sectionIntegerFrequency T frequency s a : ℝ))
        (matrixModuleAction (fun s i => (E s i : ℝ)) ((matrixDenominator T : ℝ)⁻¹ • x)) := by
  have hq : (matrixDenominator T : ℝ) ≠ 0 := by
    exact_mod_cast (matrixDenominator_pos T).ne'
  have hreal := real_matrix_image_section E T hT
  have hf := subspaceArrayFunctional_factor_section U
    (fun s i => (E s i : ℝ)) (fun i s => (T i s : ℝ)) hreal
    (fun i a => (frequency i a : ℝ)) M hfactor ((matrixDenominator T : ℝ)⁻¹ • x)
  have hc := congrArg
    (fun B : Matrix S J ℝ => subspaceArrayFunctional U B
      (matrixModuleAction (fun s i => (E s i : ℝ)) ((matrixDenominator T : ℝ)⁻¹ • x)))
    (sectionIntegerFrequency_real T frequency)
  simp only [subspaceArrayFunctional_smul] at hc
  calc
    _ = (matrixDenominator T : ℝ) *
        subspaceArrayFunctional U (fun i a => (frequency i a : ℝ)) ((matrixDenominator T : ℝ)⁻¹ • x) := by
      rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    _ = _ := (congrArg (fun r : ℝ => (matrixDenominator T : ℝ) * r) hf).trans hc.symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportedLieQuotient
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem supportedQuotientBasis_lieStructure (b : Basis ι ℚ L) (I : LieIdeal ℚ L)
    (S : Set ι) (hI : I.toSubmodule = Submodule.span ℚ (b '' S))
    (i j k : {i // i ∉ S}) :
    lieStructureConstants (L := L ⧸ I) (supportedQuotientBasis b I.toSubmodule S hI) i j k =
      lieStructureConstants b i j k := by
  unfold lieStructureConstants
  rw [supportedQuotientBasis_apply, supportedQuotientBasis_apply]
  change (supportedQuotientBasis b I.toSubmodule S hI).repr
    (I.toSubmodule.mkQ ⁅b i, b j⁆) k = _
  exact supportedQuotientBasis_repr_mk b I.toSubmodule S hI _ k

theorem supportedQuotientBasis_projection_height (b : Basis ι ℚ L) (I : LieIdeal ℚ L)
    (S : Set ι) (hI : I.toSubmodule = Submodule.span ℚ (b '' S))
    (i : ι) (j : {i // i ∉ S}) :
    RationalHeightLE ((supportedQuotientBasis b I.toSubmodule S hI).repr
      (lieQuotientMap I (b i)) j) 1 := by
  change RationalHeightLE ((supportedQuotientBasis b I.toSubmodule S hI).repr
    (I.toSubmodule.mkQ (b i)) j) 1
  rw [supportedQuotientBasis_repr_mk]
  exact basis_repr_height_one b i j

namespace NilpotentLieFiltration

variable {s t : ℕ} (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
  (I : LieIdeal ℚ L) (hI : F.layer (t + 1) ≤ I.toSubmodule)
  (S : Set ι) (hspan : I.toSubmodule = Submodule.span ℚ (b '' S))

include hlayers in
theorem supportedQuotientBasis_layers (j : ℕ) :
    (F.quotientLie I hI).layer j = Submodule.span ℚ
      (supportedQuotientBasis b I.toSubmodule S hspan '' {i | j ≤ w i}) := by
  change (F.layer j).map I.toSubmodule.mkQ = _
  rw [hlayers j]
  exact supportedQuotientBasis_map_span b I.toSubmodule S hspan {i | j ≤ w i}

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FilteredSymbolMapCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (f : Basis κ ℚ M) (ν : κ → ℕ)
  (hG : ∀ j, G.layer j = Submodule.span ℚ (f '' {i | j ≤ ν i}))
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j) (w : σ → ℕ)

theorem filteredPolynomialSymbolMap_basis_repr [DecidableEq σ]
    (a : SymbolBasisIndex w ω) (b : SymbolBasisIndex w ν) :
    (G.polynomialSymbolBasis f ν hG w).repr
      (F.filteredPolynomialSymbolMap G φ hφ w (F.polynomialSymbolBasis e ω hF w a)) b =
      if a.val.1 = b.val.1 then f.repr (φ (e a.val.2)) b.val.2 else 0 := by
  rw [F.polynomialSymbolBasis_apply, F.filteredPolynomialSymbolMap_symbol,
    G.polynomialSymbolBasis_repr_map, F.filteredPolynomialMap_coefficient,
    F.adaptedMonomialBasis_coe, coefficients_monomial]
  by_cases hab : a.val.1 = b.val.1
  · simp only [hab, Finsupp.single_eq_same, ite_true]
  · rw [Finsupp.single_eq_of_ne (Ne.symm hab), map_zero, map_zero, Finsupp.zero_apply,
      ite_eq_right hab]

theorem filteredPolynomialSymbolMap_monomial_blocks
    (a : SymbolBasisIndex w ω) (b : SymbolBasisIndex w ν) (hab : b.val.1 ≠ a.val.1) :
    (G.polynomialSymbolBasis f ν hG w).repr
      (F.filteredPolynomialSymbolMap G φ hφ w (F.polynomialSymbolBasis e ω hF w a)) b = 0 := by
  classical
  rw [F.filteredPolynomialSymbolMap_basis_repr G e ω hF f ν hG φ hφ w a b,
    ite_eq_right (Ne.symm hab)]

theorem filteredPolynomialSymbolMap_basis_height {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H)
    (a : SymbolBasisIndex w ω) (b : SymbolBasisIndex w ν) :
    RationalHeightLE ((G.polynomialSymbolBasis f ν hG w).repr
      (F.filteredPolynomialSymbolMap G φ hφ w (F.polynomialSymbolBasis e ω hF w a)) b) H := by
  classical
  rw [F.filteredPolynomialSymbolMap_basis_repr G e ω hF f ν hG φ hφ w a b]
  split_ifs
  · exact hentries b.val.2 a.val.2
  · exact rationalHeightLE_zero hH

end Erdos3.NilpotentLieFiltration

end

end OAI
end

