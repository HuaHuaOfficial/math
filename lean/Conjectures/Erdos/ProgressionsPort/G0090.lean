import Conjectures.Erdos.ProgressionsPort.G0086

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.NativeProductCoefficient
noncomputable section
namespace OAI

section

namespace Erdos3.DegreeRankLieFiltration

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (d : ℕ) (f : Basis ι ℚ (L ⧸ F.layer d 2))

noncomputable def realHorizontalMap :
    (F.layer d 1).baseChange ℝ →ₗ[ℝ] ℝ ⊗[ℚ] F.HigherHorizontal d :=
  ((F.higherHorizontalMk d).baseChange ℝ).comp
    (realificationSubmoduleEquiv (F.layer d 1)).symm.toLinearMap

@[simp] theorem realHorizontalMap_baseChange (v : ℝ ⊗[ℚ] F.layer d 1) :
    F.realHorizontalMap d (realificationSubmoduleEquiv (F.layer d 1) v) =
      (F.higherHorizontalMk d).baseChange ℝ v := by
  exact congrArg ((F.higherHorizontalMk d).baseChange ℝ)
    ((realificationSubmoduleEquiv (F.layer d 1)).symm_apply_apply v)

theorem realHigherHorizontalCoordinates_map (x : (F.layer d 1).baseChange ℝ) :
    F.realHigherHorizontalCoordinates d f (F.realHorizontalMap d x) =
      realRationalCoordinateEquiv ((F.ambientHorizontalCoordinates d f).baseChange ℝ x.val) := by
  obtain ⟨v, rfl⟩ := (realificationSubmoduleEquiv (F.layer d 1)).surjective x
  rw [F.realHorizontalMap_baseChange]
  simp only [realificationSubmoduleEquiv_coe]
  induction v using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realHigherHorizontalCoordinates_mem (x : ℝ ⊗[ℚ] F.HigherHorizontal d) :
    F.realHigherHorizontalCoordinates d f x ∈
      realRationalCoordinateSpan ((F.layer d 1).map (F.ambientHorizontalCoordinates d f)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨v, rfl⟩ := F.higherHorizontalMk_surjective d x
    exact ⟨a ⊗ₜ[ℚ] F.ambientHorizontalCoordinates d f v.val,
      Submodule.tmul_mem_baseChange_of_mem a ⟨v.val, v.property, rfl⟩, rfl⟩
  | add x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy

theorem exists_controlled_horizontal_lifts
    {μ κ σ : Type*} [Fintype μ] [Fintype κ]
    (b : Basis μ ℚ L) (v : κ → L)
    (hv : Submodule.span ℚ (Set.range v) = F.layer d 1)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hvH : ∀ j i, RationalHeightLE (b.repr (v j) i) H)
    (hfH : ∀ j i, RationalHeightLE (F.ambientHorizontalCoordinates d f (v j) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hμ : (Fintype.card μ : ℝ) ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (p + ((p + 2) ^ 3 + (p + 2) ^ 36)) ∧ l ∣ m ∧
      ∀ (α : σ →₀ ℕ), α ≠ 0 → ∀ (x y z : ℝ ⊗[ℚ] F.HigherHorizontal d)
        (a q : ι → ℝ), F.realHigherHorizontalCoordinates d f (x - y - z) = a + q →
        ‖a‖ ≤ Real.exp p / monomialScale T α → q ∈ realDenominatorGrid l →
        ∃ E Q : (F.layer d 1).baseChange ℝ,
          F.realHigherHorizontalCoordinates d f (F.realHorizontalMap d E) = a ∧
          F.realHigherHorizontalCoordinates d f (F.realHorizontalMap d Q) = q ∧
          x - y - F.realHorizontalMap d E - F.realHorizontalMap d Q = z ∧
          ‖(b.baseChange ℝ).equivFun E.val‖ ≤
            Real.exp ((p + 2) ^ 3 + (p + 2) ^ 18 + p) / monomialScale T α ∧
          (b.baseChange ℝ).equivFun Q.val ∈ realDenominatorGrid m := by
  obtain ⟨m, hm, hmp, hlm, hsolve⟩ := exists_controlled_coordinate_lifts b (F.layer d 1) v hv
    (F.ambientHorizontalCoordinates d f) hH hl hvH hfH hp hμ hι hκ hHp hlp T hT
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro α hα x y z a q heq ha hq
  have hsum := F.realHigherHorizontalCoordinates_mem d f (x - y - z)
  rw [heq] at hsum
  obtain ⟨E, Q, hE, hQ, hEa, hQq, hslow, hgrid⟩ := hsolve α hα a q hsum ha hq
  let E' : (F.layer d 1).baseChange ℝ := ⟨E, hE⟩
  let Q' : (F.layer d 1).baseChange ℝ := ⟨Q, hQ⟩
  have hEa' : F.realHigherHorizontalCoordinates d f (F.realHorizontalMap d E') = a :=
    (F.realHigherHorizontalCoordinates_map d f E').trans hEa
  have hQq' : F.realHigherHorizontalCoordinates d f (F.realHorizontalMap d Q') = q :=
    (F.realHigherHorizontalCoordinates_map d f Q').trans hQq
  refine ⟨E', Q', hEa', hQq', ?_, hslow, hgrid⟩
  apply F.realHigherHorizontalCoordinates_injective d f
  simp only [map_sub] at heq ⊢
  rw [hEa', hQq']
  linear_combination heq

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem real_firstProjection_mem {V : Type*} [AddCommGroup V] [Module ℚ V]
    (J : Submodule ℚ (Fin 4 → V)) {x : ℝ ⊗[ℚ] (Fin 4 → V)}
    (hx : x ∈ J.baseChange ℝ) :
    (LinearMap.proj (0 : Fin 4)).baseChange ℝ x ∈ (fourFirstProjection J).baseChange ℝ := by
  rw [fourFirstProjection, realification_map]
  exact ⟨x, hx, rfl⟩

namespace DegreeRankLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (d : ℕ)

noncomputable def realFourLayerComponent (k : Fin 4) :
    (F.fourHorizontalLayer d).baseChange ℝ →ₗ[ℝ] (F.layer d 1).baseChange ℝ :=
  (((LinearMap.proj k).baseChange ℝ).comp ((F.fourHorizontalLayer d).baseChange ℝ).subtype).codRestrict
    ((F.layer d 1).baseChange ℝ) (fun x => baseChange_mem_of_mapsTo
      (F.fourHorizontalLayer d) (F.layer d 1) (LinearMap.proj k)
      (fun v hv => (F.mem_fourHorizontalLayer d v).mp hv k) x.property)

@[simp] theorem realFourLayerComponent_coe (k : Fin 4) (x : (F.fourHorizontalLayer d).baseChange ℝ) :
    (F.realFourLayerComponent d k x).val = (LinearMap.proj k).baseChange ℝ x.val := rfl

theorem realFourLayerComponent_horizontal (k : Fin 4) (x : (F.fourHorizontalLayer d).baseChange ℝ) :
    (LinearMap.proj k).baseChange ℝ (F.realFourHorizontalMap d x) =
      F.realHorizontalMap d (F.realFourLayerComponent d k x) := by
  obtain ⟨y, rfl⟩ := (realificationSubmoduleEquiv (F.fourHorizontalLayer d)).surjective x
  rw [F.realFourHorizontalMap_baseChange]
  induction y using TensorProduct.inductionOn with
  | tmul a v =>
    let u : F.layer d 1 := ⟨v.val k, (F.mem_fourHorizontalLayer d v.val).mp v.property k⟩
    have heq : F.realFourLayerComponent d k
        (realificationSubmoduleEquiv (F.fourHorizontalLayer d) (a ⊗ₜ[ℚ] v)) =
        realificationSubmoduleEquiv (F.layer d 1) (a ⊗ₜ[ℚ] u) := by
      apply Subtype.ext
      rfl
    rw [heq, F.realHorizontalMap_baseChange]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realFourLayerComponent_norm_bound {ι : Type*} [Fintype ι] (b : Basis ι ℚ L)
    (k : Fin 4) (x : (F.fourHorizontalLayer d).baseChange ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ j, |((Pi.basis (fun _ : Fin 4 => b)).baseChange ℝ).repr x.val j| ≤ B) :
    ‖(b.baseChange ℝ).equivFun (F.realFourLayerComponent d k x).val‖ ≤ B := by
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  change |(b.baseChange ℝ).repr ((LinearMap.proj k).baseChange ℝ x.val) i| ≤ B
  rw [real_pi_projection_coordinates]
  exact hx ⟨k, i⟩

theorem realFourLayerComponent_grid {ι : Type*} (b : Basis ι ℚ L)
    (k : Fin 4) (x : (F.fourHorizontalLayer d).baseChange ℝ) (l : ℕ)
    (hx : (fun j => ((Pi.basis (fun _ : Fin 4 => b)).baseChange ℝ).repr x.val j) ∈ realDenominatorGrid l) :
    (fun i => (b.baseChange ℝ).repr (F.realFourLayerComponent d k x).val i) ∈ realDenominatorGrid l := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨fun i => z ⟨k, i⟩, ?_⟩
  funext i
  exact (congrFun hz ⟨k, i⟩).trans (congrArg (fun a : ℝ => (l : ℝ) * a)
    (real_pi_projection_coordinates b x.val k i).symm)

end DegreeRankLieFiltration
end Erdos3

end

section

namespace Erdos3.DegreeRankLieFiltration

open scoped TensorProduct

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

theorem realHorizontalMap_surjective (d : ℕ) :
    Function.Surjective (F.realHorizontalMap d) := by
  intro x
  obtain ⟨v, hv⟩ := LinearMap.baseChange_surjective ℝ (F.higherHorizontalMk_surjective d) x
  exact ⟨realificationSubmoduleEquiv (F.layer d 1) v,
    (F.realHorizontalMap_baseChange d v).trans hv⟩

theorem realHorizontalMap_ambient (d : ℕ) (x : (F.layer d 1).baseChange ℝ) :
    (F.higherHorizontalAmbient d).baseChange ℝ (F.realHorizontalMap d x) =
      (F.layer d 2).mkQ.baseChange ℝ x.val := by
  obtain ⟨v, rfl⟩ := (realificationSubmoduleEquiv (F.layer d 1)).surjective x
  rw [F.realHorizontalMap_baseChange]
  simp only [realificationSubmoduleEquiv_coe]
  induction v using TensorProduct.inductionOn with
  | tmul a v => rfl
  | add v w hv hw => simp only [map_add, hv, hw]

theorem realHorizontalMap_eq (d : ℕ) (x y : (F.layer d 1).baseChange ℝ) :
    F.realHorizontalMap d x = F.realHorizontalMap d y ↔
      x.val - y.val ∈ (F.layer d 2).baseChange ℝ := by
  rw [← realification_mkQ_eq_zero_iff, map_sub, sub_eq_zero]
  constructor
  · intro h
    rw [← F.realHorizontalMap_ambient d x, ← F.realHorizontalMap_ambient d y, h]
  · intro h
    apply F.real_higherHorizontalAmbient_injective d
    rwa [F.realHorizontalMap_ambient, F.realHorizontalMap_ambient]

noncomputable def realHorizontalRepresentative (d : ℕ)
    (x : ℝ ⊗[ℚ] F.HigherHorizontal d) : (F.layer d 1).baseChange ℝ := by
  classical
  exact if x = 0 then 0 else Classical.choose (F.realHorizontalMap_surjective d x)

@[simp] theorem realHorizontalRepresentative_zero (d : ℕ) :
    F.realHorizontalRepresentative d 0 = 0 := by
  classical
  simp only [realHorizontalRepresentative, ↓reduceIte]

theorem realHorizontalMap_representative (d : ℕ) (x : ℝ ⊗[ℚ] F.HigherHorizontal d) :
    F.realHorizontalMap d (F.realHorizontalRepresentative d x) = x := by
  classical
  by_cases hx : x = 0
  · simp only [hx, realHorizontalRepresentative_zero, map_zero]
  · simpa only [realHorizontalRepresentative, ite_eq_right hx] using
      Classical.choose_spec (F.realHorizontalMap_surjective d x)

noncomputable def realHorizontalTreeValue (d : I → ℕ) (a : FreeMagma I)
    (v : ∀ i, ℝ ⊗[ℚ] F.HigherHorizontal (d i)) : ℝ ⊗[ℚ] L :=
  lieTreeEval (fun i => (F.realHorizontalRepresentative (d i) (v i)).val) a

theorem realHorizontalTreeValue_map (d : I → ℕ) (a : FreeMagma I)
    (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (v : ∀ i, (F.layer (d i) 1).baseChange ℝ) :
    F.realHorizontalTreeValue d a (fun i => F.realHorizontalMap (d i) (v i)) =
      lieTreeEval (fun i => (v i).val) a := by
  apply F.realification.top_lieTreeEval_congr _ _ d
    (fun i => (F.realHorizontalRepresentative (d i) (F.realHorizontalMap (d i) (v i))).property)
    (fun i => (v i).property) _ a hd hr
  intro i
  exact (F.realHorizontalMap_eq (d i) _ _).mp (F.realHorizontalMap_representative _ _)

theorem realHorizontalTreeValue_zero_of_leaf (d : I → ℕ) (a : FreeMagma I)
    (v : ∀ i, ℝ ⊗[ℚ] F.HigherHorizontal (d i)) {i : I}
    (hi : i ∈ lieTreeSupport a) (hv : v i = 0) : F.realHorizontalTreeValue d a v = 0 := by
  apply lieTreeEval_eq_zero_of_leaf _ a hi
  simp only [hv, realHorizontalRepresentative_zero, ZeroMemClass.coe_zero]

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

theorem rankLayerCoefficient_tensor_coe (w : σ → ℕ) (α : σ →₀ ℕ)
    (x : ℝ ⊗[ℚ] F.associatedDegree.adaptedLieSubalgebra w) :
    (F.layer (Finsupp.weight w α) 1).subtype.baseChange ℝ
        ((F.rankLayerCoefficient w α).baseChange ℝ x) =
      coefficients (F.associatedDegree.realAdaptedPolynomialMap w x) α := by
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    simp only [LinearMap.baseChange_tmul, Submodule.subtype_apply,
      F.rankLayerCoefficient_coe, F.associatedDegree.realAdaptedPolynomialMap_coefficient_tmul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem rankLayerCoefficient_tensor_horizontal (w : σ → ℕ) (α : σ →₀ ℕ)
    (x : ℝ ⊗[ℚ] F.associatedDegree.adaptedLieSubalgebra w) :
    (F.higherHorizontalMk (Finsupp.weight w α)).baseChange ℝ
        ((F.rankLayerCoefficient w α).baseChange ℝ x) =
      (F.higherHorizontalCoefficient w α).baseChange ℝ x := by
  induction x using TensorProduct.inductionOn with
  | tmul a p => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem nativeHorizontalCoefficientHom_eq_realHorizontalMap (hs : 1 ≤ s)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (α : σ →₀ ℕ)
    (g : F.associatedDegree.realification.PolynomialOrbit w)
    (v : (F.layer (Finsupp.weight w α) 1).baseChange ℝ)
    (hv : v.val = coefficients g.log α) :
    Multiplicative.toAdd (F.nativeHorizontalCoefficientHom hs b ω hF w α g) =
      F.realHorizontalMap (Finsupp.weight w α) v := by
  obtain ⟨x, hx⟩ := F.associatedDegree.realAdaptedPolynomialTensor_surjective w b ω hF
    (⟨g.log, g.property⟩ : F.associatedDegree.realification.adaptedLieSubalgebra w)
  have hlog : g.log = F.associatedDegree.realAdaptedPolynomialMap w x :=
    (congrArg Subtype.val hx).symm
  have heq : v = realificationSubmoduleEquiv (F.layer (Finsupp.weight w α) 1)
      ((F.rankLayerCoefficient w α).baseChange ℝ x) := by
    apply Subtype.ext
    rw [realificationSubmoduleEquiv_coe, F.rankLayerCoefficient_tensor_coe, hv, hlog]
  rw [F.nativeHorizontalCoefficientHom_tensor hs b ω hF w α g x hlog, heq,
    F.realHorizontalMap_baseChange, F.rankLayerCoefficient_tensor_horizontal]

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (d : ℕ)

def horizontalPreimage (U : Submodule ℚ (F.HigherHorizontal d)) : Submodule ℚ L :=
  (U.comap (F.higherHorizontalMk d)).map (F.layer d 1).subtype

theorem horizontalPreimage_le (U : Submodule ℚ (F.HigherHorizontal d)) :
    F.horizontalPreimage d U ≤ F.layer d 1 := by
  rintro x ⟨v, _, rfl⟩
  exact v.property

theorem horizontalPreimage_mono {U V : Submodule ℚ (F.HigherHorizontal d)} (h : U ≤ V) :
    F.horizontalPreimage d U ≤ F.horizontalPreimage d V :=
  Submodule.map_mono (Submodule.comap_mono h)

theorem mem_horizontalPreimage (U : Submodule ℚ (F.HigherHorizontal d))
    (v : F.layer d 1) :
    v.val ∈ F.horizontalPreimage d U ↔ F.higherHorizontalMk d v ∈ U := by
  constructor
  · rintro ⟨w, hw, h⟩
    have he : w = v := Subtype.ext h
    exact he ▸ hw
  · intro hv
    exact ⟨v, hv, rfl⟩

theorem horizontalPreimage_coordinates {ι : Type*} [Fintype ι]
    (f : Basis ι ℚ (L ⧸ F.layer d 2)) (U : Submodule ℚ (F.HigherHorizontal d)) :
    F.horizontalPreimage d U = F.layer d 1 ⊓
      (U.map (F.higherHorizontalCoordinates d f)).comap (F.ambientHorizontalCoordinates d f) := by
  ext x
  constructor
  · intro hx
    have hxl := F.horizontalPreimage_le d U hx
    exact ⟨hxl, ⟨F.higherHorizontalMk d ⟨x, hxl⟩,
      (F.mem_horizontalPreimage d U ⟨x, hxl⟩).mp hx, rfl⟩⟩
  · rintro ⟨hxl, y, hy, he⟩
    apply (F.mem_horizontalPreimage d U ⟨x, hxl⟩).mpr
    have he' : y = F.higherHorizontalMk d ⟨x, hxl⟩ :=
      F.higherHorizontalCoordinates_injective d f he
    exact he' ▸ hy

theorem mem_real_horizontalPreimage (U : Submodule ℚ (F.HigherHorizontal d))
    (v : (F.layer d 1).baseChange ℝ) :
    v.val ∈ (F.horizontalPreimage d U).baseChange ℝ ↔
      F.realHorizontalMap d v ∈ U.baseChange ℝ := by
  obtain ⟨x, rfl⟩ := (realificationSubmoduleEquiv (F.layer d 1)).surjective v
  rw [F.realHorizontalMap_baseChange, realificationSubmoduleEquiv_coe,
    horizontalPreimage, realification_map, realification_comap]
  constructor
  · rintro ⟨y, hy, he⟩
    have hyx : y = x := realification_subtype_injective (F.layer d 1) he
    exact hyx ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem native_coefficient_mem_horizontalPreimage {σ ι : Type*} (hs : 1 ≤ s)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (α : σ →₀ ℕ)
    (g : F.associatedDegree.realification.PolynomialOrbit w)
    (U : Submodule ℚ (F.HigherHorizontal (Finsupp.weight w α))) :
    coefficients g.log α ∈ (F.horizontalPreimage (Finsupp.weight w α) U).baseChange ℝ ↔
      Multiplicative.toAdd (F.nativeHorizontalCoefficientHom hs b ω hF w α g) ∈
        U.baseChange ℝ := by
  obtain ⟨x, hx⟩ := F.associatedDegree.realAdaptedPolynomialTensor_surjective w b ω hF
    (⟨g.log, g.property⟩ : F.associatedDegree.realification.adaptedLieSubalgebra w)
  have hlog : g.log = F.associatedDegree.realAdaptedPolynomialMap w x :=
    (congrArg Subtype.val hx).symm
  let v := realificationSubmoduleEquiv (F.layer (Finsupp.weight w α) 1)
    ((F.rankLayerCoefficient w α).baseChange ℝ x)
  have hv : v.val = coefficients g.log α := by
    rw [hlog]
    exact F.rankLayerCoefficient_tensor_coe w α x
  rw [F.nativeHorizontalCoefficientHom_eq_realHorizontalMap hs b ω hF w α g v hv,
    ← hv, F.mem_real_horizontalPreimage]

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

theorem polynomialOrbit_coefficient_mem_rank_one (w : σ → ℕ) (α : σ →₀ ℕ)
    (g : F.associatedDegree.realification.PolynomialOrbit w) :
    coefficients g.log α ∈ (F.layer (Finsupp.weight w α) 1).baseChange ℝ := by
  have h := (F.associatedDegree.realification.adapted_iff_coefficients w g.log).mp g.adapted α
  change coefficients g.log α ∈ (F.layer (Finsupp.weight w α) 0).baseChange ℝ at h
  rwa [F.rank_zero_eq_one] at h

theorem polynomialOrbit_log_mul_mod_rank_two (hs : 1 ≤ s)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (α : σ →₀ ℕ)
    (g h : F.associatedDegree.realification.PolynomialOrbit w) :
    coefficients (g * h).log α - (coefficients g.log α + coefficients h.log α) ∈
      (F.layer (Finsupp.weight w α) 2).baseChange ℝ := by
  let x : (F.layer (Finsupp.weight w α) 1).baseChange ℝ :=
    ⟨coefficients g.log α, F.polynomialOrbit_coefficient_mem_rank_one w α g⟩
  let y : (F.layer (Finsupp.weight w α) 1).baseChange ℝ :=
    ⟨coefficients h.log α, F.polynomialOrbit_coefficient_mem_rank_one w α h⟩
  let z : (F.layer (Finsupp.weight w α) 1).baseChange ℝ :=
    ⟨coefficients (g * h).log α, F.polynomialOrbit_coefficient_mem_rank_one w α (g * h)⟩
  apply (F.realHorizontalMap_eq (Finsupp.weight w α) z (x + y)).mp
  rw [← F.nativeHorizontalCoefficientHom_eq_realHorizontalMap hs b ω hF w α (g * h) z rfl,
    map_mul]
  change Multiplicative.toAdd (F.nativeHorizontalCoefficientHom hs b ω hF w α g) +
      Multiplicative.toAdd (F.nativeHorizontalCoefficientHom hs b ω hF w α h) = _
  rw [F.nativeHorizontalCoefficientHom_eq_realHorizontalMap hs b ω hF w α g x rfl,
    F.nativeHorizontalCoefficientHom_eq_realHorizontalMap hs b ω hF w α h y rfl, map_add]

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s n r : ℕ}
  {E : RationalFilteredNilmanifold L s n} (T : E.DegreeRankStructure r)

theorem orbit_log_mul_mod_rank_two (hs : 1 ≤ s) (c : Basis ι ℚ L) (τ : ι → ℕ)
    (hF : ∀ j, T.filtration.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (w : σ → ℕ) (α : σ →₀ ℕ) (g h : E.filtration.realification.PolynomialOrbit w) :
    coefficients (g * h).log α - (coefficients g.log α + coefficients h.log α) ∈
      (T.filtration.layer (Finsupp.weight w α) 2).baseChange ℝ := by
  have hp := T.filtration.polynomialOrbit_log_mul_mod_rank_two hs c τ hF w α
    (T.orbitEquiv w g) (T.orbitEquiv w h)
  have hprod : ((T.orbitEquiv w g) * (T.orbitEquiv w h)).log = (g * h).log :=
    (congrArg (fun z => z.log) (map_mul (T.orbitEquiv w) g h).symm).trans
      (T.orbitEquiv_log w (g * h))
  have heq := congrArg₂ (fun x y => x - y) (congrArg (fun z => coefficients z α) hprod)
    (congrArg₂ (fun x y => x + y)
      (congrArg (fun z => coefficients z α) (T.orbitEquiv_log w g))
      (congrArg (fun z => coefficients z α) (T.orbitEquiv_log w h)))
  exact (congrArg (fun z => z ∈ (T.filtration.layer (Finsupp.weight w α) 2).baseChange ℝ) heq).mp hp

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.RealLayerHorizontalFrequency
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

theorem realification_range {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (f : V →ₗ[ℚ] W) :
    (LinearMap.range f).baseChange ℝ = LinearMap.range (f.baseChange ℝ) := by
  rw [← Submodule.map_top, realification_map, Submodule.baseChange_top, Submodule.map_top]

theorem real_lieTreeEval_hom {I L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] (φ : L →ₗ⁅ℚ⁆ M)
    (v : I → ℝ ⊗[ℚ] L) (a : FreeMagma I) :
    lieTreeEval (fun i => realificationLieHom φ (v i)) a =
      realificationLieHom φ (lieTreeEval v a) := by
  induction a using FreeMagma.rec with
  | of i => rfl
  | mul a b ha hb => simp only [lieTreeEval, ha, hb, LieHom.map_lie]

namespace DegreeRankLieFiltration

variable {I L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s r : ℕ} (F : DegreeRankLieFiltration L s r) (A : ℕ → Submodule ℚ M)
  (φ : M →ₗ⁅ℚ⁆ (Fin 4 → L))
  (hφ : ∀ d x, x ∈ A d → ∀ k, φ x k ∈ F.layer d 1)

include hφ

theorem real_layerProjection_mem (d : ℕ) (k : Fin 4) (x : ℝ ⊗[ℚ] M)
    (hx : x ∈ (A d).baseChange ℝ) :
    realificationLieHom ((liePiEval k).comp φ) x ∈ (F.layer d 1).baseChange ℝ :=
  baseChange_mem_of_mapsTo (A d) (F.layer d 1) ((liePiEval k).comp φ).toLinearMap
    (fun x hx => hφ d x hx k) hx

noncomputable def realLayerProjection (d : ℕ) (k : Fin 4) :
    (A d).baseChange ℝ →ₗ[ℝ] (F.layer d 1).baseChange ℝ :=
  (((realificationLieHom ((liePiEval k).comp φ)).toLinearMap).comp
    ((A d).baseChange ℝ).subtype).codRestrict ((F.layer d 1).baseChange ℝ)
    (fun x => F.real_layerProjection_mem A φ hφ d k x.val x.property)

theorem real_layerHorizontalMap_component (d : ℕ) (k : Fin 4) (x : ℝ ⊗[ℚ] A d) :
    (LinearMap.proj k).baseChange ℝ ((F.layerHorizontalMap A φ hφ d).baseChange ℝ x) =
      F.realHorizontalMap d
        (F.realLayerProjection A φ hφ d k (realificationSubmoduleEquiv (A d) x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    let y : F.layer d 1 := ⟨φ x.val k, hφ d x.val x.property k⟩
    have heq : F.realLayerProjection A φ hφ d k
        (realificationSubmoduleEquiv (A d) (a ⊗ₜ[ℚ] x)) =
        realificationSubmoduleEquiv (F.layer d 1) (a ⊗ₜ[ℚ] y) := by
      apply Subtype.ext
      rfl
    rw [heq, F.realHorizontalMap_baseChange]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem real_layerHorizontalImage_frequency
    (η : L →ₗ[ℚ] ℚ) (d : I → ℕ) (a : FreeMagma I)
    (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (hker : ∀ u : I → ℝ ⊗[ℚ] M, (∀ i, u i ∈ (A (d i)).baseChange ℝ) →
      realifyFunctional η (realificationLieHom ((liePiEval 0).comp φ) (lieTreeEval u a)) +
      realifyFunctional η (realificationLieHom ((liePiEval 1).comp φ) (lieTreeEval u a)) -
      realifyFunctional η (realificationLieHom ((liePiEval 2).comp φ) (lieTreeEval u a)) -
      realifyFunctional η (realificationLieHom ((liePiEval 3).comp φ) (lieTreeEval u a)) = 0)
    (v : ∀ i, ℝ ⊗[ℚ] (Fin 4 → F.HigherHorizontal (d i)))
    (hv : ∀ i, v i ∈ (F.layerHorizontalImage A φ hφ (d i)).baseChange ℝ) :
    realifyFunctional η (F.realHorizontalTreeValue d a (fun i => (LinearMap.proj (0 : Fin 4)).baseChange ℝ (v i))) +
    realifyFunctional η (F.realHorizontalTreeValue d a (fun i => (LinearMap.proj (1 : Fin 4)).baseChange ℝ (v i))) -
    realifyFunctional η (F.realHorizontalTreeValue d a (fun i => (LinearMap.proj (2 : Fin 4)).baseChange ℝ (v i))) -
    realifyFunctional η (F.realHorizontalTreeValue d a (fun i => (LinearMap.proj (3 : Fin 4)).baseChange ℝ (v i))) = 0 := by
  classical
  have hlift (i : I) : ∃ w : ℝ ⊗[ℚ] A (d i),
      (F.layerHorizontalMap A φ hφ (d i)).baseChange ℝ w = v i := by
    have h := hv i
    rw [layerHorizontalImage, realification_range] at h
    exact h
  choose w hw using hlift
  let u (i : I) := realificationSubmoduleEquiv (A (d i)) (w i)
  have hmap (k : Fin 4) :
      (fun i => F.realHorizontalMap (d i) (F.realLayerProjection A φ hφ (d i) k (u i))) =
        (fun i => (LinearMap.proj k).baseChange ℝ (v i)) := by
    funext i
    exact (F.real_layerHorizontalMap_component A φ hφ (d i) k (w i)).symm.trans
      (congrArg ((LinearMap.proj k).baseChange ℝ) (hw i))
  have hvalue (k : Fin 4) :
      F.realHorizontalTreeValue d a (fun i => (LinearMap.proj k).baseChange ℝ (v i)) =
        realificationLieHom ((liePiEval k).comp φ) (lieTreeEval (fun i => (u i).val) a) := by
    rw [← hmap k, F.realHorizontalTreeValue_map d a hd hr]
    exact real_lieTreeEval_hom ((liePiEval k).comp φ) (fun i => (u i).val) a
  rw [hvalue 0, hvalue 1, hvalue 2, hvalue 3]
  exact hker (fun i => (u i).val) (fun i => (u i).property)

end DegreeRankLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativeCoefficientKernel
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem realifyFunctional_lieTreeEval_rational (η : L →ₗ[ℚ] ℚ) (v : I → L) (a : FreeMagma I) :
    realifyFunctional η (lieTreeEval (fun i => rationalLieInclusion (v i)) a) =
      (η (lieTreeEval v a) : ℝ) := by
  rw [lieTreeEval_hom rationalLieInclusion v a]
  simp only [rationalLieInclusion_apply, realifyFunctional_tmul, one_mul]

theorem rational_lieTree_kernel_of_real (A : I → Submodule ℚ L)
    (η : L →ₗ[ℚ] ℚ) (a : FreeMagma I)
    (hker : ∀ z : I → ℝ ⊗[ℚ] L, (∀ i, z i ∈ (A i).baseChange ℝ) →
      realifyFunctional η (lieTreeEval z a) = 0)
    (v : I → L) (hv : ∀ i, v i ∈ A i) : η (lieTreeEval v a) = 0 := by
  have h := hker (fun i => rationalLieInclusion (v i))
    (fun i => Submodule.tmul_mem_baseChange_of_mem (1 : ℝ) (hv i))
  rw [realifyFunctional_lieTreeEval_rational] at h
  exact_mod_cast h

end Erdos3

end

section

namespace Erdos3.NativeRankInterval

open RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  (I : NativeRankInterval W out H t branch p q) (i : Fin I.expansion.count)
  (U : LieSubalgebra ℚ (pi (I.productModels i)).filtration.AssociatedGraded)

noncomputable def refilteredHorizontalImage (d : ℕ) :
    Submodule ℚ (Fin 4 → W.rank.filtration.HigherHorizontal d) :=
  W.rank.filtration.layerHorizontalImage
    ((pi (I.productModels i)).filtration.gradedRefiltrationLayer U)
    (I.rankProjection i) (I.rankProjection_mem_refiltered i U) d

theorem refilteredHorizontalImage_frequency {J : Type*} (d : J → ℕ) (a : FreeMagma J)
    (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (hker : ∀ z : J → ℝ ⊗[ℚ]
        (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k),
      (∀ j, z j ∈ (pi (I.productModels i)).filtration.realGradedRefiltrationLayer U (d j)) →
      realifyFunctional (piFrequency (I.productFrequencies i)) (lieTreeEval z a) = 0)
    (v : ∀ j, Fin 4 → W.rank.filtration.HigherHorizontal (d j))
    (hv : ∀ j, v j ∈ I.refilteredHorizontalImage i U (d j)) :
    W.vertical.frequency (W.rank.filtration.horizontalTreeValue d a (fun j => v j 0)) +
      W.vertical.frequency (W.rank.filtration.horizontalTreeValue d a (fun j => v j 1)) -
      W.vertical.frequency (W.rank.filtration.horizontalTreeValue d a (fun j => v j 2)) -
      W.vertical.frequency (W.rank.filtration.horizontalTreeValue d a (fun j => v j 3)) = 0 := by
  apply W.rank.filtration.layerHorizontalImage_frequency
    ((pi (I.productModels i)).filtration.gradedRefiltrationLayer U)
    (I.rankProjection i) (I.rankProjection_mem_refiltered i U) W.vertical.frequency d a hd hr ?_ v hv
  intro u hu
  rw [← I.rankProjection_frequency i]
  exact rational_lieTree_kernel_of_real
    (fun j => (pi (I.productModels i)).filtration.gradedRefiltrationLayer U (d j))
    (piFrequency (I.productFrequencies i)) a hker u hu

theorem refiltered_sunflower_bracket {J : Type*} (d : J → ℕ) (a : FreeMagma J)
    (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (hker : ∀ z : J → ℝ ⊗[ℚ]
        (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k),
      (∀ j, z j ∈ (pi (I.productModels i)).filtration.realGradedRefiltrationLayer U (d j)) →
      realifyFunctional (piFrequency (I.productFrequencies i)) (lieTreeEval z a) = 0)
    (v : ∀ j, W.rank.filtration.HigherHorizontal (d j))
    (hv : ∀ j, v j ∈ fourFirstProjection (I.refilteredHorizontalImage i U (d j)))
    (j k : J) (hjk : j ≠ k) (hj : j ∈ lieTreeSupport a) (hk : k ∈ lieTreeSupport a)
    (hvj : v j ∈ fourDependentProjection (I.refilteredHorizontalImage i U (d j)))
    (hvk : v k ∈ fourDependentProjection (I.refilteredHorizontalImage i U (d k))) :
    W.vertical.frequency (W.rank.filtration.horizontalTreeValue d a v) = 0 :=
  four_dependent_inputs_vanish (lieTreeSupport a) (W.rank.filtration.horizontalTreeValue d a)
    (fun u j hj hu => W.rank.filtration.horizontalTreeValue_zero_of_leaf d a u (i := j) hj hu)
    W.vertical.frequency (map_zero _) (fun j => I.refilteredHorizontalImage i U (d j))
    (I.refilteredHorizontalImage_frequency i U d a hd hr hker) v hv j k hjk hj hk hvj hvk

theorem refiltered_sunflower_representatives {J : Type*} (d : J → ℕ) (a : FreeMagma J)
    (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (hker : ∀ z : J → ℝ ⊗[ℚ]
        (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k),
      (∀ j, z j ∈ (pi (I.productModels i)).filtration.realGradedRefiltrationLayer U (d j)) →
      realifyFunctional (piFrequency (I.productFrequencies i)) (lieTreeEval z a) = 0)
    (v : ∀ j, W.rank.filtration.layer (d j) 1)
    (hv : ∀ j, W.rank.filtration.higherHorizontalMk (d j) (v j) ∈
      fourFirstProjection (I.refilteredHorizontalImage i U (d j)))
    (j k : J) (hjk : j ≠ k) (hj : j ∈ lieTreeSupport a) (hk : k ∈ lieTreeSupport a)
    (hvj : W.rank.filtration.higherHorizontalMk (d j) (v j) ∈
      fourDependentProjection (I.refilteredHorizontalImage i U (d j)))
    (hvk : W.rank.filtration.higherHorizontalMk (d k) (v k) ∈
      fourDependentProjection (I.refilteredHorizontalImage i U (d k))) :
    W.vertical.frequency (lieTreeEval (fun j => (v j).val) a) = 0 := by
  have h := I.refiltered_sunflower_bracket i U d a hd hr hker
    (fun j => W.rank.filtration.higherHorizontalMk (d j) (v j)) hv j k hjk hj hk hvj hvk
  rwa [W.rank.filtration.horizontalTreeValue_mk d a hd hr v] at h

def SunflowerKernel : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℕ) (a : FreeMagma (Fin n)),
    lieTreeWeight d a = s → a.length = r →
    ∀ v : ∀ j, W.rank.filtration.HigherHorizontal (d j),
      (∀ j, v j ∈ fourFirstProjection (I.refilteredHorizontalImage i U (d j))) →
      ∀ j k, j ≠ k → j ∈ lieTreeSupport a → k ∈ lieTreeSupport a →
      v j ∈ fourDependentProjection (I.refilteredHorizontalImage i U (d j)) →
      v k ∈ fourDependentProjection (I.refilteredHorizontalImage i U (d k)) →
      W.vertical.frequency (W.rank.filtration.horizontalTreeValue d a v) = 0

def BracketKernel : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℕ) (a : FreeMagma (Fin n)),
    lieTreeWeight d a = s → a.length = r →
    ∀ z : Fin n → ℝ ⊗[ℚ]
      (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k),
    (∀ j, z j ∈ (pi (I.productModels i)).filtration.realGradedRefiltrationLayer U (d j)) →
    realifyFunctional (piFrequency (I.productFrequencies i)) (lieTreeEval z a) = 0

theorem sunflowerKernel_of_real (hker : I.BracketKernel i U) :
    I.SunflowerKernel i U := by
  intro n d a hd hr v hv j k hjk hj hk hvj hvk
  exact I.refiltered_sunflower_bracket i U d a hd hr (hker n d a hd hr) v hv j k hjk hj hk hvj hvk

end Erdos3.NativeRankInterval

end

section

namespace Erdos3.NativeRankInterval

open RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  (I : NativeRankInterval W out H t branch p q) (i : Fin I.expansion.count)
  (U : LieSubalgebra ℚ (pi (I.productModels i)).filtration.AssociatedGraded)

noncomputable def refilteredProjectionImage (d : ℕ) : Submodule ℚ (Fin 4 → W.L) :=
  ((pi (I.productModels i)).filtration.gradedRefiltrationLayer U d).map (I.rankProjection i).toLinearMap

theorem refilteredHorizontalImage_eq (d : ℕ) :
    I.refilteredHorizontalImage i U d =
      W.rank.filtration.horizontalImageOfSubmodule (I.refilteredProjectionImage i U d) d :=
  W.rank.filtration.layerHorizontalImage_eq_of_submodule
    ((pi (I.productModels i)).filtration.gradedRefiltrationLayer U)
    (I.rankProjection i) (I.rankProjection_mem_refiltered i U) d

end Erdos3.NativeRankInterval

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_rank_interval_sunflower (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {b p : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool},
      0 ≤ p → b ≤ p → (I : NativeRankInterval W out H t branch p p) →
      Real.exp ((p + C) ^ C) ≤ (I.length : ℝ) →
      ∃ i : Fin I.expansion.count,
        ∃ R₀ : ((I.expansion.model i).raiseStep (Nat.sub_le s 1)).DegreeRankStructure r,
          R₀.ComplexityLE ((p + C) ^ C) ∧ R₀.realSubgroup s r = ⊥ ∧
          ∃ F : (piRank (I.productModels i) (I.productRanks i R₀)).AdaptedData,
            F.rank.ComplexityLE ((p + C) ^ C) ∧
            (∀ j k, rationalLogHeight ((pi (I.productModels i)).basis.repr (F.basis j) k) ≤
              (p + C) ^ C) ∧
            (∀ k j, rationalLogHeight (F.basis.repr ((pi (I.productModels i)).basis k) j) ≤
              (p + C) ^ C) ∧
            ∃ (l : ℕ) (U : LieSubalgebra ℚ (pi (I.productModels i)).filtration.AssociatedGraded)
              (v : Fin (finrank ℚ (∀ k : Option (Fin 4),
                optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k)) →
                (pi (I.productModels i)).filtration.AssociatedGraded),
              0 < l ∧ (l : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              Submodule.span ℚ (Set.range v) = U.toSubmodule ∧
              BasisGradedSubmodule
                ((pi (I.productModels i)).filtration.associatedGradedBasis F.basis F.weight F.layers)
                F.weight U.toSubmodule ∧
              (∀ j k, rationalLogHeight
                (((pi (I.productModels i)).filtration.associatedGradedBasis F.basis F.weight F.layers).repr
                  (v j) k) ≤ (p + C) ^ C) ∧
              I.BracketKernel i U ∧ I.SunflowerKernel i U ∧
              (pi (I.productModels i)).filtration.SymbolFactorizationIn F.basis F.weight F.layers
                (fun _ : Unit => (I.length : ℝ)) (I.productSymbol i F.basis F.weight F.layers)
                ((p + C) ^ C) l U := by
  obtain ⟨C, hC, hfactor⟩ := exists_rank_interval_factorization s hs
  refine ⟨C, hC, ?_⟩
  intro r N _ b p W out H t branch hp hbp I hlarge
  obtain ⟨i, R₀, hR₀, hzero, F, hF, hforward, hback, hfact⟩ := hfactor hp hbp I hlarge
  obtain ⟨l, U, v, hl, hlp, hv, hU, hheight, hker, hinside⟩ :=
    DegreeRankStructure.ControlledRankBracketFactorization.exists_in F.rank F.weight F.layers hfact
  exact ⟨i, R₀, hR₀, hzero, F, hF, hforward, hback, l, U, v, hl, hlp, hv, hU, hheight,
    hker, I.sunflowerKernel_of_real i U hker, hinside⟩

end Erdos3

end

section

namespace Erdos3.NativeRankInterval

open RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  (I : NativeRankInterval W out H t branch p q) (i : Fin I.expansion.count)

theorem real_rankProjection_frequency
    (x : ℝ ⊗[ℚ] (∀ k : Option (Fin 4),
      optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k)) :
    realifyFunctional (piFrequency (I.productFrequencies i)) x =
      realifyFunctional W.vertical.frequency (realificationLieHom ((liePiEval 0).comp (I.rankProjection i)) x) +
      realifyFunctional W.vertical.frequency (realificationLieHom ((liePiEval 1).comp (I.rankProjection i)) x) -
      realifyFunctional W.vertical.frequency (realificationLieHom ((liePiEval 2).comp (I.rankProjection i)) x) -
      realifyFunctional W.vertical.frequency (realificationLieHom ((liePiEval 3).comp (I.rankProjection i)) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    simp only [realificationLieHom_tmul, realifyFunctional_tmul, LieHom.comp_apply,
      liePiEval_apply, I.rankProjection_frequency, Rat.cast_add, Rat.cast_sub, mul_add, mul_sub]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    ring

theorem real_refilteredHorizontalImage_frequency
    (U : LieSubalgebra ℚ (pi (I.productModels i)).filtration.AssociatedGraded)
    {J : Type*} (d : J → ℕ) (a : FreeMagma J)
    (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (hker : ∀ z : J → ℝ ⊗[ℚ]
        (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k),
      (∀ j, z j ∈ (pi (I.productModels i)).filtration.realGradedRefiltrationLayer U (d j)) →
      realifyFunctional (piFrequency (I.productFrequencies i)) (lieTreeEval z a) = 0)
    (v : ∀ j, ℝ ⊗[ℚ] (Fin 4 → W.rank.filtration.HigherHorizontal (d j)))
    (hv : ∀ j, v j ∈ (I.refilteredHorizontalImage i U (d j)).baseChange ℝ) :
    realifyFunctional W.vertical.frequency (W.rank.filtration.realHorizontalTreeValue d a
      (fun j => (LinearMap.proj (0 : Fin 4)).baseChange ℝ (v j))) +
    realifyFunctional W.vertical.frequency (W.rank.filtration.realHorizontalTreeValue d a
      (fun j => (LinearMap.proj (1 : Fin 4)).baseChange ℝ (v j))) -
    realifyFunctional W.vertical.frequency (W.rank.filtration.realHorizontalTreeValue d a
      (fun j => (LinearMap.proj (2 : Fin 4)).baseChange ℝ (v j))) -
    realifyFunctional W.vertical.frequency (W.rank.filtration.realHorizontalTreeValue d a
      (fun j => (LinearMap.proj (3 : Fin 4)).baseChange ℝ (v j))) = 0 := by
  apply W.rank.filtration.real_layerHorizontalImage_frequency
    ((pi (I.productModels i)).filtration.gradedRefiltrationLayer U)
    (I.rankProjection i) (I.rankProjection_mem_refiltered i U)
    W.vertical.frequency d a hd hr ?_ v hv
  intro z hz
  rw [← I.real_rankProjection_frequency i]
  exact hker z hz

end Erdos3.NativeRankInterval

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

namespace NativeDegreeRankFamily

noncomputable def fourRankBasis {s r : ℕ} {A : Type*} {p : ℝ} (W : NativeDegreeRankFamily s r A p) :
    Basis (Σ _ : Fin 4, Fin W.dim) ℚ (Fin 4 → W.L) :=
  Pi.basis (fun _ : Fin 4 => W.model.basis)

end NativeDegreeRankFamily

namespace NativeRankInterval

variable {s r N : ℕ} [NeZero N] {b p q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  (I : NativeRankInterval W out H t branch p q) (i : Fin I.expansion.count)

theorem rankProjection_coordinates
    (x : ∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k)
    (j : Σ _ : Fin 4, Fin W.dim) :
    W.fourRankBasis.repr (I.rankProjection i x) j =
      (pi (I.productModels i)).basis.repr x
        ((Fintype.equivFin (Σ k : Option (Fin 4),
          Fin (optionDimension (I.expansion.dim i) (fun _ : Fin 4 => W.dim) k)))
          ⟨some ((![1, 2, 0, 3] : Fin 4 → Fin 4) j.1), j.2⟩) := by
  change (Pi.basis (fun _ : Fin 4 => W.model.basis)).repr (I.rankProjection i x) j = _
  rw [Pi.basis_repr]
  let k : Σ a : Option (Fin 4), Fin (optionDimension (I.expansion.dim i) (fun _ : Fin 4 => W.dim) a) :=
    ⟨some ((![1, 2, 0, 3] : Fin 4 → Fin 4) j.1), j.2⟩
  have hk := (Fintype.equivFin _).symm_apply_apply k
  have h := productFinBasis_repr (I.productModels i) x ((Fintype.equivFin _) k)
  have heq := congrArg (fun z : Σ a : Option (Fin 4),
      Fin (optionDimension (I.expansion.dim i) (fun _ : Fin 4 => W.dim) a) =>
    (I.productModels i z.1).basis.repr (x z.1) z.2) hk
  exact (h.trans heq).symm

theorem rankProjection_coordinates_logHeight
    (x : ∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k)
    {P : ℝ} (hx : ∀ j, rationalLogHeight ((pi (I.productModels i)).basis.repr x j) ≤ P)
    (j : Σ _ : Fin 4, Fin W.dim) :
    rationalLogHeight (W.fourRankBasis.repr (I.rankProjection i x) j) ≤ P := by
  rw [I.rankProjection_coordinates i x j]
  exact hx _

end NativeRankInterval

end Erdos3

end

section

namespace Erdos3.NativeRankInterval

open Module RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  (I : NativeRankInterval W out H t branch p q) (i : Fin I.expansion.count)

theorem refilteredProjectionImage_mem_candidates
    (R₀ : ((I.expansion.model i).raiseStep (Nat.sub_le s 1)).DegreeRankStructure r)
    (F : (piRank (I.productModels i) (I.productRanks i R₀)).AdaptedData)
    (U : LieSubalgebra ℚ (pi (I.productModels i)).filtration.AssociatedGraded)
    (v : Fin (finrank ℚ (∀ k : Option (Fin 4),
      optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k)) →
      (pi (I.productModels i)).filtration.AssociatedGraded)
    (hspan : Submodule.span ℚ (Set.range v) = U.toSubmodule)
    {P : ℝ} (hP : 0 ≤ P) (hF : F.rank.ComplexityLE P)
    (hforward : ∀ j k, rationalLogHeight ((pi (I.productModels i)).basis.repr (F.basis j) k) ≤ P)
    (hv : ∀ j k, rationalLogHeight
      (((pi (I.productModels i)).filtration.associatedGradedBasis F.basis F.weight F.layers).repr
        (v j) k) ≤ P) (d : ℕ) :
    I.refilteredProjectionImage i U d ∈
      heightBoundedSubspaces W.fourRankBasis (Fintype.card (Σ _ : Fin 4, Fin W.dim))
        ⌈Real.exp (refiltrationCoordinateBudget P)⌉₊ := by
  have hdim : (Fintype.card (Fin (finrank ℚ (∀ k : Option (Fin 4),
      optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k))) : ℝ) ≤ P := by
    simpa only [Fintype.card_fin] using hF.1.1
  obtain ⟨a, ha⟩ := (pi (I.productModels i)).filtration.exists_refiltration_bases_in_coordinates
    F.basis F.weight F.layers (pi (I.productModels i)).basis U v hspan hP hdim hdim hv hforward d
  let z := fun j => I.rankProjection i (a j).val
  have hz : Submodule.span ℚ (Set.range z) = I.refilteredProjectionImage i U d := by
    have hsource := span_submodule_basis ((pi (I.productModels i)).filtration.gradedRefiltrationLayer U d) a
    calc
      _ = (Submodule.span ℚ (Set.range (fun j => (a j).val))).map (I.rankProjection i).toLinearMap := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      _ = _ := congrArg (fun K => K.map (I.rankProjection i).toLinearMap) hsource
  apply bounded_submodule_spanning_mem_candidates W.fourRankBasis _ z hz
    (one_le_ceil_exp (refiltrationCoordinateBudget P))
  intro j k
  apply rationalHeightLE_ceil_exp
  exact I.rankProjection_coordinates_logHeight i (a j).val (ha j) k

end Erdos3.NativeRankInterval

end

section

namespace Erdos3.NativeRankInterval

open Module RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  (I : NativeRankInterval W out H t branch p q) (i : Fin I.expansion.count)

theorem real_rankProjection_coordinates
    (x : ℝ ⊗[ℚ] (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k))
    (j : Σ _ : Fin 4, Fin W.dim) :
    (W.fourRankBasis.baseChange ℝ).repr ((I.rankProjection i).toLinearMap.baseChange ℝ x) j =
      ((pi (I.productModels i)).basis.baseChange ℝ).repr x
        ((Fintype.equivFin (Σ k : Option (Fin 4),
          Fin (optionDimension (I.expansion.dim i) (fun _ : Fin 4 => W.dim) k)))
          ⟨some ((![1, 2, 0, 3] : Fin 4 → Fin 4) j.1), j.2⟩) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    simp only [LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul]
    exact congrArg (fun q : ℚ => q • a) (I.rankProjection_coordinates i x j)
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem real_rankProjection_abs_bound
    (x : ℝ ⊗[ℚ] (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k))
    {B : ℝ} (hx : ∀ j, |((pi (I.productModels i)).basis.baseChange ℝ).repr x j| ≤ B)
    (j : Σ _ : Fin 4, Fin W.dim) :
    |(W.fourRankBasis.baseChange ℝ).repr ((I.rankProjection i).toLinearMap.baseChange ℝ x) j| ≤ B := by
  rw [I.real_rankProjection_coordinates i]
  exact hx _

theorem real_rankProjection_grid (l : ℕ)
    (x : ℝ ⊗[ℚ] (∀ k : Option (Fin 4), optionLieSpace (I.expansion.L i) (fun _ : Fin 4 => W.L) k))
    (hx : (fun j => ((pi (I.productModels i)).basis.baseChange ℝ).repr x j) ∈ realDenominatorGrid l) :
    (fun j => (W.fourRankBasis.baseChange ℝ).repr
      ((I.rankProjection i).toLinearMap.baseChange ℝ x) j) ∈ realDenominatorGrid l := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨fun j => a ((Fintype.equivFin (Σ k : Option (Fin 4),
    Fin (optionDimension (I.expansion.dim i) (fun _ : Fin 4 => W.dim) k)))
      ⟨some ((![1, 2, 0, 3] : Fin 4 → Fin 4) j.1), j.2⟩), ?_⟩
  funext j
  exact (congrFun ha _).trans
    (congrArg (fun y : ℝ => (l : ℝ) * y) (I.real_rankProjection_coordinates i x j)).symm

end Erdos3.NativeRankInterval

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

namespace NativeRankInterval

variable {s r N : ℕ} [NeZero N] {b p q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}

structure SunflowerWitness (I : NativeRankInterval W out H t branch p q) (P : ℝ) where
  index : Fin I.expansion.count
  lowerRank : ((I.expansion.model index).raiseStep (Nat.sub_le s 1)).DegreeRankStructure r
  lower_complexity : lowerRank.ComplexityLE P
  lower_top : lowerRank.realSubgroup s r = ⊥
  adapted : (piRank (I.productModels index) (I.productRanks index lowerRank)).AdaptedData
  adapted_complexity : adapted.rank.ComplexityLE P
  forward : ∀ j k, rationalLogHeight ((pi (I.productModels index)).basis.repr (adapted.basis j) k) ≤ P
  backward : ∀ k j, rationalLogHeight (adapted.basis.repr ((pi (I.productModels index)).basis k) j) ≤ P
  denominator : ℕ
  subalgebra : LieSubalgebra ℚ (pi (I.productModels index)).filtration.AssociatedGraded
  spanning : Fin (finrank ℚ (∀ k : Option (Fin 4),
    optionLieSpace (I.expansion.L index) (fun _ : Fin 4 => W.L) k)) →
    (pi (I.productModels index)).filtration.AssociatedGraded
  denominator_pos : 0 < denominator
  denominator_bound : (denominator : ℝ) ≤ Real.exp P
  span : Submodule.span ℚ (Set.range spanning) = subalgebra.toSubmodule
  graded : BasisGradedSubmodule
    ((pi (I.productModels index)).filtration.associatedGradedBasis adapted.basis adapted.weight adapted.layers)
    adapted.weight subalgebra.toSubmodule
  height : ∀ j k, rationalLogHeight
    (((pi (I.productModels index)).filtration.associatedGradedBasis adapted.basis adapted.weight adapted.layers).repr
      (spanning j) k) ≤ P
  bracket : I.BracketKernel index subalgebra
  sunflower : I.SunflowerKernel index subalgebra
  factorization : (pi (I.productModels index)).filtration.SymbolFactorizationIn
    adapted.basis adapted.weight adapted.layers (fun _ : Unit => (I.length : ℝ))
    (I.productSymbol index adapted.basis adapted.weight adapted.layers) P denominator subalgebra

namespace SunflowerWitness

variable {I : NativeRankInterval W out H t branch p q} {P : ℝ} (D : I.SunflowerWitness P)

noncomputable def projection (d : ℕ) : Submodule ℚ (Fin 4 → W.L) :=
  I.refilteredProjectionImage D.index D.subalgebra d

theorem projection_mem_candidates (hP : 0 ≤ P) (d : ℕ) :
    D.projection d ∈ heightBoundedSubspaces W.fourRankBasis (Fintype.card (Σ _ : Fin 4, Fin W.dim))
      ⌈Real.exp (refiltrationCoordinateBudget P)⌉₊ :=
  I.refilteredProjectionImage_mem_candidates D.index D.lowerRank D.adapted D.subalgebra
    D.spanning D.span hP D.adapted_complexity D.forward D.height d

theorem horizontalImage_eq (d : ℕ) :
    I.refilteredHorizontalImage D.index D.subalgebra d =
      W.rank.filtration.horizontalImageOfSubmodule (D.projection d) d :=
  I.refilteredHorizontalImage_eq D.index D.subalgebra d

end SunflowerWitness

end NativeRankInterval

theorem exists_rank_sunflower_witness (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {b p : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool},
      0 ≤ p → b ≤ p → (I : NativeRankInterval W out H t branch p p) →
      Real.exp ((p + C) ^ C) ≤ (I.length : ℝ) →
      Nonempty (I.SunflowerWitness ((p + C) ^ C)) := by
  obtain ⟨C, hC, hexists⟩ := exists_rank_interval_sunflower s hs
  refine ⟨C, hC, ?_⟩
  intro r N _ b p W out H t branch hp hbp I hlarge
  obtain ⟨i, R₀, hR₀, hzero, F, hF, hforward, hback, l, U, v, hl, hlp, hv, hU, hheight,
    hker, hsunflower, hinside⟩ := hexists hp hbp I hlarge
  exact ⟨{
    index := i
    lowerRank := R₀
    lower_complexity := hR₀
    lower_top := hzero
    adapted := F
    adapted_complexity := hF
    forward := hforward
    backward := hback
    denominator := l
    subalgebra := U
    spanning := v
    denominator_pos := hl
    denominator_bound := hlp
    span := hv
    graded := hU
    height := hheight
    bracket := hker
    sunflower := hsunflower
    factorization := hinside
  }⟩

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_common_rank_projection_family
    {α : Type*} {s r N : ℕ} [NeZero N] {b p q P : ℝ}
    {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
    {H : Finset (ZMod N)} {t : α → ZMod N × ZMod N × ZMod N} {branch : Bool}
    (I : ∀ a, NativeRankInterval W out H (t a) branch p q)
    (S : Finset α) (hS : S.Nonempty) (hP : 0 ≤ P)
    (D : ∀ a ∈ S, (I a).SunflowerWitness P) :
    ∃ (K : Fin (s + 1) → Submodule ℚ (Fin 4 → W.L)) (T : Finset α),
      T ⊆ S ∧ T.Nonempty ∧
      Real.exp (-(3 * (Fintype.card (Σ _ : Fin 4, Fin W.dim) : ℝ) *
        Fintype.card (Σ _ : Fin 4, Fin W.dim) * (refiltrationCoordinateBudget P + 2)) * (s + 1)) *
        S.card ≤ (T.card : ℝ) ∧
      (∀ d, K d ∈ heightBoundedSubspaces W.fourRankBasis (Fintype.card (Σ _ : Fin 4, Fin W.dim))
        ⌈Real.exp (refiltrationCoordinateBudget P)⌉₊) ∧
      ∀ a ∈ T, ∃ E : (I a).SunflowerWitness P,
        (∀ d : Fin (s + 1), E.projection d.val = K d) ∧
        ∀ d : Fin (s + 1), (I a).refilteredHorizontalImage E.index E.subalgebra d.val =
          W.rank.filtration.horizontalImageOfSubmodule (K d) d.val := by
  classical
  let code (a : α) : Fin (s + 1) → Submodule ℚ (Fin 4 → W.L) :=
    if ha : a ∈ S then fun d => (D a ha).projection d.val else 0
  have hcode (a : α) (ha : a ∈ S) : code a = fun d => (D a ha).projection d.val := by
    simp only [code, dite_eq_left ha]
  have hmem : ∀ a ∈ S, ∀ d, code a d ∈
      heightBoundedSubspaces W.fourRankBasis (Fintype.card (Σ _ : Fin 4, Fin W.dim))
        ⌈Real.exp (refiltrationCoordinateBudget P)⌉₊ := by
    intro a ha d
    rw [hcode a ha]
    exact (D a ha).projection_mem_candidates hP d.val
  obtain ⟨a₀, ha₀, T, hTS, haT, hcommon, hsize⟩ := exists_common_height_bounded_subspace_family
    W.fourRankBasis S hS code (Fintype.card (Σ _ : Fin 4, Fin W.dim))
    (refiltrationCoordinateBudget_nonneg hP) hmem
  refine ⟨code a₀, T, hTS, ⟨a₀, haT⟩, ?_, hmem a₀ ha₀, ?_⟩
  · simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hsize
  · intro a ha
    let E := D a (hTS ha)
    have heq (d : Fin (s + 1)) : E.projection d.val = code a₀ d := by
      have h := congrFun (hcommon a ha) d
      rwa [hcode a (hTS ha)] at h
    exact ⟨E, heq, fun d => (E.horizontalImage_eq d.val).trans (congrArg
      (fun B => W.rank.filtration.horizontalImageOfSubmodule B d.val) (heq d))⟩

end Erdos3

end

section

namespace Erdos3.NativeRankInterval

open RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  (I : NativeRankInterval W out H t branch p q)

noncomputable def projectedCoefficient (i : Fin I.expansion.count) (α : Unit →₀ ℕ) :
    (pi (I.productModels i)).filtration.PolynomialSymbol (fun _ : Unit => 1) →ₗ[ℚ]
      (Fin 4 → W.rank.filtration.HigherHorizontal (Finsupp.weight (fun _ : Unit => 1) α)) :=
  W.rank.filtration.projectedHorizontalSymbolCoefficient (pi (I.productModels i)).filtration
    (I.rankProjection i) (I.rankProjection_mem_layer i) (fun _ => 1) α

namespace SunflowerWitness

variable {I} {P : ℝ} (D : I.SunflowerWitness P)

theorem exists_projected_corrections (hs : 1 ≤ s) :
    ∃ E R : (pi (I.productModels D.index)).filtration.RealPolynomialSymbolGroup (fun _ : Unit => 1),
      (pi (I.productModels D.index)).filtration.SymbolSlowBound
        D.adapted.basis D.adapted.weight D.adapted.layers (fun _ => 1)
        (fun _ => (I.length : ℝ)) (Real.exp P) E ∧
      (pi (I.productModels D.index)).filtration.SymbolRationalGrid
        D.adapted.basis D.adapted.weight D.adapted.layers (fun _ => 1) D.denominator R ∧
      ∀ α : Unit →₀ ℕ,
        (I.projectedCoefficient D.index α).baseChange ℝ
            (I.productSymbol D.index D.adapted.basis D.adapted.weight D.adapted.layers).coord -
          (I.projectedCoefficient D.index α).baseChange ℝ E.coord -
          (I.projectedCoefficient D.index α).baseChange ℝ R.coord ∈
        (I.refilteredHorizontalImage D.index D.subalgebra (Finsupp.weight (fun _ : Unit => 1) α)).baseChange ℝ := by
  exact W.rank.filtration.projectedHorizontal_factorization (pi (I.productModels D.index)).filtration
    (I.rankProjection D.index) (I.rankProjection_mem_layer D.index) hs
    D.adapted.basis D.adapted.weight D.adapted.layers (fun _ => (I.length : ℝ))
    (I.productSymbol D.index D.adapted.basis D.adapted.weight D.adapted.layers)
    P D.denominator D.subalgebra D.factorization

end SunflowerWitness

end Erdos3.NativeRankInterval

end

section

namespace Erdos3.NativeRankInterval.SunflowerWitness

open RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  {I : NativeRankInterval W out H t branch p q}

noncomputable def mono (D : I.SunflowerWitness P) (hPQ : P ≤ Q) : I.SunflowerWitness Q :=
  { D with
    lower_complexity := D.lower_complexity.mono D.lowerRank hPQ
    adapted_complexity := D.adapted_complexity.mono D.adapted.rank hPQ
    forward := fun j k => (D.forward j k).trans hPQ
    backward := fun k j => (D.backward k j).trans hPQ
    denominator_bound := D.denominator_bound.trans (Real.exp_le_exp.mpr hPQ)
    height := fun j k => (D.height j k).trans hPQ
    factorization := NilpotentLieFiltration.SymbolFactorizationIn.mono
      (pi (I.productModels D.index)).filtration D.adapted.basis D.adapted.weight D.adapted.layers
      D.factorization hPQ (fun _ => by exact_mod_cast I.length_pos) }

theorem mono_projection (D : I.SunflowerWitness P) (hPQ : P ≤ Q) (d : ℕ) :
    (D.mono hPQ).projection d = D.projection d := rfl

end Erdos3.NativeRankInterval.SunflowerWitness

end

section

namespace Erdos3.NativeRankInterval.SunflowerWitness

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  {I : NativeRankInterval W out H t branch p q} (D : I.SunflowerWitness P)

noncomputable def projectedRepresentative
    (X : (pi (I.productModels D.index)).filtration.RealPolynomialSymbolGroup (fun _ : Unit => 1))
    (α : Unit →₀ ℕ) : ℝ ⊗[ℚ] (Fin 4 → W.L) :=
  (I.rankProjection D.index).toLinearMap.baseChange ℝ
    (coefficients ((pi (I.productModels D.index)).filtration.realSymbolRepresentative
      D.adapted.basis D.adapted.weight D.adapted.layers (fun _ => 1) X.coord) α)

noncomputable def projectedDenominator : ℕ :=
  matrixDenominator (fun i j => (pi (I.productModels D.index)).basis.repr (D.adapted.basis j) i) *
    D.denominator

theorem projectedDenominator_pos : 0 < D.projectedDenominator :=
  Nat.mul_pos (matrixDenominator_pos _) D.denominator_pos

theorem projectedDenominator_bound (hP : 0 ≤ P) :
    (D.projectedDenominator : ℝ) ≤ Real.exp ((P + 2) ^ 3 + P) := by
  have hdim := D.adapted_complexity.1.1
  apply NilpotentLieFiltration.original_coordinate_denominator_bound D.adapted.basis
    (pi (I.productModels D.index)).basis hP
  · simpa only [Fintype.card_fin] using hdim
  · simpa only [← finrank_eq_card_basis (pi (I.productModels D.index)).basis] using hdim
  · exact D.forward
  · exact D.denominator_bound

theorem projectedRepresentative_slow (hP : 0 ≤ P)
    (E : (pi (I.productModels D.index)).filtration.RealPolynomialSymbolGroup (fun _ : Unit => 1))
    (hE : (pi (I.productModels D.index)).filtration.SymbolSlowBound
      D.adapted.basis D.adapted.weight D.adapted.layers (fun _ => 1)
      (fun _ => (I.length : ℝ)) (Real.exp P) E) (α : Unit →₀ ℕ) (j : Σ _ : Fin 4, Fin W.dim) :
    |(W.fourRankBasis.baseChange ℝ).repr (D.projectedRepresentative E α) j| ≤
      Real.exp ((P + 3) ^ 2) / monomialScale (fun _ : Unit => (I.length : ℝ)) α := by
  apply I.real_rankProjection_abs_bound D.index
  intro k
  apply (pi (I.productModels D.index)).filtration.realSymbolRepresentative_slow_original_coordinates
    D.adapted.basis D.adapted.weight D.adapted.layers (pi (I.productModels D.index)).basis
    (fun _ : Unit => 1) (fun _ => (I.length : ℝ)) (fun _ => by exact_mod_cast I.length_pos) hP
  · simpa only [Fintype.card_fin] using D.adapted_complexity.1.1
  · exact D.forward
  · exact hE

theorem projectedRepresentative_grid
    (R : (pi (I.productModels D.index)).filtration.RealPolynomialSymbolGroup (fun _ : Unit => 1))
    (hR : (pi (I.productModels D.index)).filtration.SymbolRationalGrid
      D.adapted.basis D.adapted.weight D.adapted.layers (fun _ => 1) D.denominator R)
    (α : Unit →₀ ℕ) :
    (fun j => (W.fourRankBasis.baseChange ℝ).repr (D.projectedRepresentative R α) j) ∈
      realDenominatorGrid D.projectedDenominator := by
  unfold projectedDenominator projectedRepresentative
  have hgrid := (pi (I.productModels D.index)).filtration.realSymbolRepresentative_original_grid
    D.adapted.basis D.adapted.weight D.adapted.layers (pi (I.productModels D.index)).basis
    (fun _ : Unit => 1) D.denominator R hR α
  have hp := I.real_rankProjection_grid D.index
    (matrixDenominator (fun i j => (pi (I.productModels D.index)).basis.repr (D.adapted.basis j) i) *
      D.denominator)
    (coefficients ((pi (I.productModels D.index)).filtration.realSymbolRepresentative
      D.adapted.basis D.adapted.weight D.adapted.layers (fun _ => 1) R.coord) α) hgrid
  convert hp using 2

end Erdos3.NativeRankInterval.SunflowerWitness

end

section

namespace Erdos3.NativeRankInterval.SunflowerWitness

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  {I : NativeRankInterval W out H t branch p q} (D : I.SunflowerWitness P)

theorem projectedRepresentative_mem
    (X : (pi (I.productModels D.index)).filtration.RealPolynomialSymbolGroup (fun _ : Unit => 1))
    (α : Unit →₀ ℕ) : D.projectedRepresentative X α ∈
      (W.rank.filtration.fourHorizontalLayer (Finsupp.weight (fun _ : Unit => 1) α)).baseChange ℝ := by
  have h := W.rank.filtration.real_projectedCoefficient_mem (pi (I.productModels D.index)).filtration
    (I.rankProjection D.index) (I.rankProjection_mem_layer D.index)
    D.adapted.basis D.adapted.weight D.adapted.layers (fun _ => 1) α
    ((pi (I.productModels D.index)).filtration.realAdaptedSymbolRepresentative
      D.adapted.basis D.adapted.weight D.adapted.layers (fun _ => 1) X.coord)
  convert h using 2
  dsimp only [projectedRepresentative, NilpotentLieFiltration.realAdaptedSymbolRepresentative]

noncomputable def projectedRepresentativeLayer
    (X : (pi (I.productModels D.index)).filtration.RealPolynomialSymbolGroup (fun _ : Unit => 1))
    (α : Unit →₀ ℕ) :
    (W.rank.filtration.fourHorizontalLayer (Finsupp.weight (fun _ : Unit => 1) α)).baseChange ℝ :=
  ⟨D.projectedRepresentative X α, D.projectedRepresentative_mem X α⟩

theorem projectedRepresentative_horizontal
    (X : (pi (I.productModels D.index)).filtration.RealPolynomialSymbolGroup (fun _ : Unit => 1))
    (α : Unit →₀ ℕ) :
    W.rank.filtration.realFourHorizontalMap (Finsupp.weight (fun _ : Unit => 1) α)
        (D.projectedRepresentativeLayer X α) =
      (I.projectedCoefficient D.index α).baseChange ℝ X.coord := by
  have h := W.rank.filtration.real_projectedCoefficient_horizontal
    (pi (I.productModels D.index)).filtration (I.rankProjection D.index)
    (I.rankProjection_mem_layer D.index) D.adapted.basis D.adapted.weight D.adapted.layers
    (fun _ => 1) α ((pi (I.productModels D.index)).filtration.realAdaptedSymbolRepresentative
      D.adapted.basis D.adapted.weight D.adapted.layers (fun _ => 1) X.coord)
    (D.projectedRepresentativeLayer X α) (by
      dsimp only [projectedRepresentativeLayer, projectedRepresentative,
        NilpotentLieFiltration.realAdaptedSymbolRepresentative])
  rwa [NilpotentLieFiltration.realPolynomialSymbolMap_representative] at h

noncomputable def projectedOrbitCoefficient (α : Unit →₀ ℕ) :
    (W.rank.filtration.fourHorizontalLayer (Finsupp.weight (fun _ : Unit => 1) α)).baseChange ℝ :=
  ⟨(I.rankProjection D.index).toLinearMap.baseChange ℝ (coefficients (I.productOrbit D.index).log α),
    W.rank.filtration.real_projectedCoefficient_mem (pi (I.productModels D.index)).filtration
      (I.rankProjection D.index) (I.rankProjection_mem_layer D.index)
      D.adapted.basis D.adapted.weight D.adapted.layers (fun _ => 1) α
      ⟨(I.productOrbit D.index).log, (I.productOrbit D.index).property⟩⟩

@[simp] theorem projectedOrbitCoefficient_coe (α : Unit →₀ ℕ) :
    (D.projectedOrbitCoefficient α : ℝ ⊗[ℚ] (Fin 4 → W.L)) =
      (I.rankProjection D.index).toLinearMap.baseChange ℝ
        (coefficients (I.productOrbit D.index).log α) := rfl

theorem projectedOrbitCoefficient_horizontal (α : Unit →₀ ℕ) :
    W.rank.filtration.realFourHorizontalMap (Finsupp.weight (fun _ : Unit => 1) α)
        (D.projectedOrbitCoefficient α) =
      (I.projectedCoefficient D.index α).baseChange ℝ
        (I.productSymbol D.index D.adapted.basis D.adapted.weight D.adapted.layers).coord := by
  exact W.rank.filtration.real_projectedCoefficient_horizontal
    (pi (I.productModels D.index)).filtration (I.rankProjection D.index)
    (I.rankProjection_mem_layer D.index) D.adapted.basis D.adapted.weight D.adapted.layers
    (fun _ => 1) α ⟨(I.productOrbit D.index).log, (I.productOrbit D.index).property⟩
    (D.projectedOrbitCoefficient α) rfl

end Erdos3.NativeRankInterval.SunflowerWitness

end

section

namespace Erdos3.NativeRankInterval.SunflowerWitness

open Module RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {κ : Type*} {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  {I : NativeRankInterval W out H t branch p q} (D : I.SunflowerWitness P)
  (hs : 1 ≤ s) (c : Basis κ ℚ W.L) (τ : κ → ℕ)
  (hG : ∀ j, W.rank.filtration.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))

theorem projectedSymbol_native_component (α : Unit →₀ ℕ) (k : Fin 4) :
    (LinearMap.proj k).baseChange ℝ
        ((I.projectedCoefficient D.index α).baseChange ℝ
          (I.productSymbol D.index D.adapted.basis D.adapted.weight D.adapted.layers).coord) =
      W.horizontalCoefficient hs c τ hG α
        (rankQuadrupleParameters t ((![1, 2, 0, 3] : Fin 4 → Fin 4) k)) := by
  have h := W.rank.filtration.projectedHorizontalSymbolCoefficient_native
    (pi (I.productModels D.index)).filtration (I.rankProjection D.index)
    (I.rankProjection_mem_layer D.index) hs D.adapted.basis D.adapted.weight D.adapted.layers
    c τ hG (fun _ : Unit => 1) α
    ⟨(I.productOrbit D.index).log, (I.productOrbit D.index).property⟩
    (W.rank.orbitEquiv (fun _ => 1)
      (W.fourPointFactors out (rankQuadrupleParameters t) (cyclicBranchOffset t.1 branch)
        ((![1, 2, 0, 3] : Fin 4 → Fin 4) k)).orbit) k (by
      exact (I.rankProjection_component_log D.index k).trans
        (W.rank.orbitEquiv_log (fun _ : Unit => 1)
          (W.fourPointFactors out (rankQuadrupleParameters t) (cyclicBranchOffset t.1 branch)
            ((![1, 2, 0, 3] : Fin 4 → Fin 4) k)).orbit).symm)
  exact h.trans (W.fourPoint_horizontalCoefficient hs c τ hG out
    (rankQuadrupleParameters t) (cyclicBranchOffset t.1 branch) α
    ((![1, 2, 0, 3] : Fin 4 → Fin 4) k))

theorem projectedOrbitCoefficient_native_component (α : Unit →₀ ℕ) (k : Fin 4) :
    (LinearMap.proj k).baseChange ℝ
        (W.rank.filtration.realFourHorizontalMap (Finsupp.weight (fun _ : Unit => 1) α)
          (D.projectedOrbitCoefficient α)) =
      W.horizontalCoefficient hs c τ hG α
        (rankQuadrupleParameters t ((![1, 2, 0, 3] : Fin 4 → Fin 4) k)) := by
  exact (congrArg ((LinearMap.proj k).baseChange ℝ) (D.projectedOrbitCoefficient_horizontal α)).trans
    (D.projectedSymbol_native_component hs c τ hG α k)

end Erdos3.NativeRankInterval.SunflowerWitness

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

namespace NativeDegreeRankFamily

variable {A κ : Type*} {s r : ℕ} {b : ℝ} (W : NativeDegreeRankFamily s r A b)

theorem logCoefficient_mem_rank_one (α : Unit →₀ ℕ) (a : A) :
    coefficients (W.orbit a).log α ∈
      (W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 1).baseChange ℝ := by
  have h := W.rank.filtration.polynomialOrbit_coefficient_mem_rank_one (fun _ : Unit => 1) α
    (W.rank.orbitEquiv (fun _ : Unit => 1) (W.orbit a))
  exact (congrArg (fun z => coefficients z α ∈
    (W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 1).baseChange ℝ)
    (W.rank.orbitEquiv_log (fun _ : Unit => 1) (W.orbit a))).mp h

theorem horizontalCoefficient_real_log (hs : 1 ≤ s) (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j =
      Submodule.span ℚ (c '' {i | j ≤ τ i})) (α : Unit →₀ ℕ) (a : A)
    (v : (W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 1).baseChange ℝ)
    (hv : v.val = coefficients (W.orbit a).log α) :
    W.horizontalCoefficient hs c τ hG α a =
      W.rank.filtration.realHorizontalMap (Finsupp.weight (fun _ : Unit => 1) α) v := by
  apply W.rank.filtration.nativeHorizontalCoefficientHom_eq_realHorizontalMap hs c τ hG
    (fun _ : Unit => 1) α (W.rank.orbitEquiv (fun _ : Unit => 1) (W.orbit a)) v
  exact hv.trans (congrArg (fun z => coefficients z α)
    (W.rank.orbitEquiv_log (fun _ : Unit => 1) (W.orbit a))).symm

end NativeDegreeRankFamily

namespace NativeRankInterval.SunflowerWitness

variable {κ : Type*} {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  {I : NativeRankInterval W out H t branch p q} (D : I.SunflowerWitness P)

theorem projectedOrbitCoefficient_native_log_mod_kernel
    (hs : 1 ≤ s) (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j =
      Submodule.span ℚ (c '' {i | j ≤ τ i})) (α : Unit →₀ ℕ) (k : Fin 4) :
    (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)) (D.projectedOrbitCoefficient α).val k -
      coefficients (W.orbit (rankQuadrupleParameters t ((![1, 2, 0, 3] : Fin 4 → Fin 4) k))).log α ∈
        (W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2).baseChange ℝ := by
  let a := rankQuadrupleParameters t ((![1, 2, 0, 3] : Fin 4 → Fin 4) k)
  let v := W.rank.filtration.realFourLayerComponent (Finsupp.weight (fun _ : Unit => 1) α) k
    (D.projectedOrbitCoefficient α)
  let z : (W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 1).baseChange ℝ :=
    ⟨coefficients (W.orbit a).log α, W.logCoefficient_mem_rank_one α a⟩
  have heq : W.rank.filtration.realHorizontalMap (Finsupp.weight (fun _ : Unit => 1) α) v =
      W.rank.filtration.realHorizontalMap (Finsupp.weight (fun _ : Unit => 1) α) z :=
    (W.rank.filtration.realFourLayerComponent_horizontal _ k (D.projectedOrbitCoefficient α)).symm.trans
      ((D.projectedOrbitCoefficient_native_component hs c τ hG α k).trans
        (W.horizontalCoefficient_real_log hs c τ hG α a z rfl))
  have h := (W.rank.filtration.realHorizontalMap_eq _ v z).mp heq
  simpa only [v, z, a, W.rank.filtration.realFourLayerComponent_coe, real_four_projection] using h

end NativeRankInterval.SunflowerWitness
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankOrbitCoefficientCorrections
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankInterval.SunflowerWitness

open Module RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  {I : NativeRankInterval W out H t branch p q} (D : I.SunflowerWitness P)

theorem exists_bounded_coefficient_corrections (hs : 1 ≤ s) (hP : 0 ≤ P) :
    ∃ E R : ∀ α : Unit →₀ ℕ,
        (W.rank.filtration.fourHorizontalLayer (Finsupp.weight (fun _ : Unit => 1) α)).baseChange ℝ,
      (∀ α j, |(W.fourRankBasis.baseChange ℝ).repr (E α).val j| ≤
        Real.exp ((P + 3) ^ 2) / monomialScale (fun _ : Unit => (I.length : ℝ)) α) ∧
      (∀ α, (fun j => (W.fourRankBasis.baseChange ℝ).repr (R α).val j) ∈
        realDenominatorGrid D.projectedDenominator) ∧
      ∀ α, W.rank.filtration.realFourHorizontalMap (Finsupp.weight (fun _ : Unit => 1) α)
          (D.projectedOrbitCoefficient α - E α - R α) ∈
        (I.refilteredHorizontalImage D.index D.subalgebra
          (Finsupp.weight (fun _ : Unit => 1) α)).baseChange ℝ := by
  obtain ⟨E, R, hE, hR, hres⟩ := D.exists_projected_corrections hs
  refine ⟨D.projectedRepresentativeLayer E, D.projectedRepresentativeLayer R, ?_, ?_, ?_⟩
  · intro α j
    exact D.projectedRepresentative_slow hP E hE α j
  · intro α
    exact D.projectedRepresentative_grid R hR α
  · intro α
    let f := W.rank.filtration.realFourHorizontalMap (Finsupp.weight (fun _ : Unit => 1) α)
    have hinner := (map_sub f (D.projectedOrbitCoefficient α) (D.projectedRepresentativeLayer E α)).trans
      (congrArg₂ (fun x y => x - y) (D.projectedOrbitCoefficient_horizontal α)
        (D.projectedRepresentative_horizontal E α))
    have heq := (map_sub f (D.projectedOrbitCoefficient α - D.projectedRepresentativeLayer E α)
      (D.projectedRepresentativeLayer R α)).trans
        (congrArg₂ (fun x y => x - y) hinner (D.projectedRepresentative_horizontal R α))
    exact (congrArg (fun v => v ∈ (I.refilteredHorizontalImage D.index D.subalgebra
      (Finsupp.weight (fun _ : Unit => 1) α)).baseChange ℝ) heq).mpr (hres α)

end Erdos3.NativeRankInterval.SunflowerWitness

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CommonRankCoefficientCorrections
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_common_rank_relation_budget (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → p + (p + c) ^ c ≤ (p + C) ^ C := by
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Polynomial.X + (Polynomial.X + Polynomial.C c) ^ c)
  exact ⟨C, hC, fun p hp => by simpa [Polynomial.eval₂_pow] using hbudget p hp⟩

theorem exists_native_common_rank_budget (a c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let q := p + (p + a) ^ a + 2
      q ≤ (p + C) ^ C ∧ (q + c) ^ c ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let Y := X + (X + Polynomial.C a) ^ a + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Y + (Y + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro p hp q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpow : 0 ≤ (q + c) ^ c := by positivity
  have hsum : q + (q + c) ^ c ≤ (p + C) ^ C := by
    simpa [X, Y, q, Polynomial.eval₂_pow] using hbudget p hp
  constructor <;> linarith only [hq, hpow, hsum]

end Erdos3

end

section

namespace Erdos3

theorem exists_rank_common_data_budget (s c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (p + c) ^ c ≤ (p + C) ^ C ∧
      3 * (4 * p) * (4 * p) * (refiltrationCoordinateBudget ((p + c) ^ c) + 2) * (s + 1) ≤
        (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let Y := (X + Polynomial.C c) ^ c
  let A := ((Y + 1 + (Y + 3) ^ 7 + 2) ^ 9 + Y + 4) ^ 4
  let P := Y + 3 * (4 * X) * (4 * X) * (A + 2) * Polynomial.C (s + 1)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hY : 0 ≤ (p + c) ^ c := by positivity
  have hA := refiltrationCoordinateBudget_nonneg hY
  have hcost : 0 ≤ 3 * (4 * p) * (4 * p) *
      (refiltrationCoordinateBudget ((p + c) ^ c) + 2) * (s + 1) := by positivity
  have hsum : (p + c) ^ c + 3 * (4 * p) * (4 * p) *
      (refiltrationCoordinateBudget ((p + c) ^ c) + 2) * (s + 1) ≤ (p + C) ^ C := by
    simpa [P, A, Y, X, refiltrationCoordinateBudget, Polynomial.eval₂_pow] using hbound p hp
  constructor <;> linarith

end Erdos3

end

section

namespace Erdos3

open RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_common_rank_interval_data (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {α : Type*} {r N : ℕ} [NeZero N] {b p : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {t : α → ZMod N × ZMod N × ZMod N} {branch : Bool},
      0 ≤ p → b ≤ p → (I : ∀ a, NativeRankInterval W out H (t a) branch p p) →
      (S : Finset α) → S.Nonempty →
      (∀ a ∈ S, Real.exp ((p + C) ^ C) ≤ ((I a).length : ℝ)) →
      ∃ (K : Fin (s + 1) → Submodule ℚ (Fin 4 → W.L)) (T : Finset α),
        T ⊆ S ∧ T.Nonempty ∧ Real.exp (-((p + C) ^ C)) * S.card ≤ (T.card : ℝ) ∧
        (∀ d, K d ∈ heightBoundedSubspaces W.fourRankBasis (Fintype.card (Σ _ : Fin 4, Fin W.dim))
          ⌈Real.exp (refiltrationCoordinateBudget ((p + C) ^ C))⌉₊) ∧
        ∀ a ∈ T, ∃ E : (I a).SunflowerWitness ((p + C) ^ C),
          (∀ d : Fin (s + 1), E.projection d.val = K d) ∧
          ∀ d : Fin (s + 1), (I a).refilteredHorizontalImage E.index E.subalgebra d.val =
            W.rank.filtration.horizontalImageOfSubmodule (K d) d.val := by
  obtain ⟨c, _, hwitness⟩ := exists_rank_sunflower_witness s hs
  obtain ⟨C, hC, hbudget⟩ := exists_rank_common_data_budget s c
  refine ⟨C, hC, ?_⟩
  intro α r N _ b p W out H t branch hp hbp I S hS hlarge
  let P := (p + c) ^ c
  have hP : 0 ≤ P := by dsimp [P]; positivity
  obtain ⟨hPC, hcostC⟩ := hbudget p hp
  have hQ : 0 ≤ (p + C) ^ C := hP.trans hPC
  have hex (a : α) (ha : a ∈ S) : Nonempty ((I a).SunflowerWitness P) :=
    hwitness hp hbp (I a) ((Real.exp_le_exp.mpr hPC).trans (hlarge a ha))
  let D (a : α) (ha : a ∈ S) := Classical.choice (hex a ha)
  obtain ⟨K, T, hTS, hT, hsize, _, hdata⟩ := exists_common_rank_projection_family I S hS hP D
  have hdim : (W.dim : ℝ) ≤ p := W.complexity.1.1.trans hbp
  have hcard : Fintype.card (Σ _ : Fin 4, Fin W.dim) = 4 * W.dim := by simp
  have hn : (Fintype.card (Σ _ : Fin 4, Fin W.dim) : ℝ) ≤ 4 * p := by
    rw [hcard, Nat.cast_mul]
    norm_num
    linarith
  have hA := refiltrationCoordinateBudget_nonneg hP
  have hcost : 3 * (Fintype.card (Σ _ : Fin 4, Fin W.dim) : ℝ) *
      Fintype.card (Σ _ : Fin 4, Fin W.dim) * (refiltrationCoordinateBudget P + 2) * (s + 1) ≤
      (p + C) ^ C := by
    apply le_trans _ hcostC
    change 3 * (Fintype.card (Σ _ : Fin 4, Fin W.dim) : ℝ) *
      Fintype.card (Σ _ : Fin 4, Fin W.dim) * (refiltrationCoordinateBudget P + 2) * (s + 1) ≤
      3 * (4 * p) * (4 * p) * (refiltrationCoordinateBudget P + 2) * (s + 1)
    gcongr
  have hnew (a : α) (ha : a ∈ T) : ∃ E : (I a).SunflowerWitness ((p + C) ^ C),
      (∀ d : Fin (s + 1), E.projection d.val = K d) ∧
      ∀ d : Fin (s + 1), (I a).refilteredHorizontalImage E.index E.subalgebra d.val =
        W.rank.filtration.horizontalImageOfSubmodule (K d) d.val := by
    obtain ⟨E, hproj, hhor⟩ := hdata a ha
    exact ⟨E.mono hPC, hproj, hhor⟩
  refine ⟨K, T, hTS, hT, ?_, ?_, hnew⟩
  · apply le_trans _ hsize
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith
  · obtain ⟨a, ha⟩ := hT
    obtain ⟨E, hproj, _⟩ := hnew a ha
    intro d
    rw [← hproj d]
    exact E.projection_mem_candidates hQ d.val

end Erdos3

end

section

namespace Erdos3

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

namespace NativeRankRelation

variable {s r N : ℕ} [NeZero N] {b p q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)}

structure CommonData (R : NativeRankRelation W out H p q) (P : ℝ) where
  quadruples : Finset (ZMod N × ZMod N × ZMod N)
  subset : quadruples ⊆ R.quadruples
  nonempty : quadruples.Nonempty
  density : Real.exp (-P) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ quadruples.card
  spaces : Fin (s + 1) → Submodule ℚ (Fin 4 → W.L)
  witness : ∀ t, (ht : t ∈ quadruples) → (R.interval ⟨t, subset ht⟩).SunflowerWitness P
  projection : ∀ t (ht : t ∈ quadruples) (d : Fin (s + 1)),
    (witness t ht).projection d.val = spaces d

namespace CommonData

variable {R : NativeRankRelation W out H p q} {P Q : ℝ} (D : R.CommonData P)

theorem spaces_mem_candidates (hP : 0 ≤ P) (d : Fin (s + 1)) :
    D.spaces d ∈ heightBoundedSubspaces W.fourRankBasis (Fintype.card (Σ _ : Fin 4, Fin W.dim))
      ⌈Real.exp (refiltrationCoordinateBudget P)⌉₊ := by
  obtain ⟨t, ht⟩ := D.nonempty
  rw [← D.projection t ht d]
  exact (D.witness t ht).projection_mem_candidates hP d.val

theorem horizontalImage_eq (t : ZMod N × ZMod N × ZMod N) (ht : t ∈ D.quadruples)
    (d : Fin (s + 1)) :
    (R.interval ⟨t, D.subset ht⟩).refilteredHorizontalImage
      (D.witness t ht).index (D.witness t ht).subalgebra d.val =
        W.rank.filtration.horizontalImageOfSubmodule (D.spaces d) d.val := by
  rw [(D.witness t ht).horizontalImage_eq, D.projection t ht d]

noncomputable def mono (hPQ : P ≤ Q) : R.CommonData Q :=
  { D with
    density := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hPQ))
      (by positivity)).trans D.density
    witness := fun t ht => (D.witness t ht).mono hPQ
    projection := fun t ht d => D.projection t ht d }

theorem mono_quadruples (hPQ : P ≤ Q) : (D.mono hPQ).quadruples = D.quadruples := rfl

theorem mono_spaces (hPQ : P ≤ Q) : (D.mono hPQ).spaces = D.spaces := rfl

end CommonData

end NativeRankRelation

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}

theorem exists_common_denominator (D : R.CommonData P) (hP : 0 ≤ P) :
    ∃ (E : R.CommonData (2 * P)) (l : ℕ),
      E.quadruples ⊆ D.quadruples ∧ E.spaces = D.spaces ∧ 0 < l ∧ (l : ℝ) ≤ Real.exp P ∧
      ∀ t (ht : t ∈ E.quadruples), (E.witness t ht).denominator = l := by
  classical
  let code (t : ZMod N × ZMod N × ZMod N) :=
    if ht : t ∈ D.quadruples then (D.witness t ht).denominator else 1
  let A := (Finset.Icc 1 ⌊Real.exp P⌋₊ : Finset ℕ)
  have hcode (t) (ht : t ∈ D.quadruples) : code t ∈ (A : Set ℕ) := by
    simp only [code, dite_eq_left ht, Finset.mem_coe, A, Finset.mem_Icc]
    exact ⟨(D.witness t ht).denominator_pos, Nat.le_floor (D.witness t ht).denominator_bound⟩
  have hcount : ((A : Set ℕ).ncard : ℝ) ≤ Real.exp P := by
    simpa only [Set.ncard_coe_finset, A, Nat.card_Icc, Nat.add_sub_cancel] using
      Nat.floor_le (Real.exp_pos P).le
  obtain ⟨l, hl, T, hTD, hT, hconst, hsize⟩ := exists_exponential_constant_fiber
    D.quadruples D.nonempty code A A.finite_toSet hcode hcount
  have hPP : P ≤ 2 * P := by linarith
  let E : R.CommonData (2 * P) := {
    quadruples := T
    subset := hTD.trans D.subset
    nonempty := hT
    density := by
      calc
        Real.exp (-(2 * P)) * (Fintype.card (ZMod N) : ℝ) ^ 3 =
            Real.exp (-P) * (Real.exp (-P) * (Fintype.card (ZMod N) : ℝ) ^ 3) := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring
        _ ≤ Real.exp (-P) * D.quadruples.card :=
          mul_le_mul_of_nonneg_left D.density (Real.exp_pos _).le
        _ ≤ T.card := hsize
    spaces := D.spaces
    witness := fun t ht => (D.witness t (hTD ht)).mono hPP
    projection := fun t ht d => D.projection t (hTD ht) d }
  have hl' : 1 ≤ l ∧ l ≤ ⌊Real.exp P⌋₊ := Finset.mem_Icc.mp hl
  refine ⟨E, l, hTD, rfl, hl'.1,
    (Nat.cast_le.mpr hl'.2).trans (Nat.floor_le (Real.exp_pos P).le), ?_⟩
  intro t ht
  change (D.witness t (hTD ht)).denominator = l
  simpa only [code, dite_eq_left (hTD ht)] using hconst t ht

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

noncomputable def horizontal (d : Fin (s + 1)) :
    Submodule ℚ (Fin 4 → W.rank.filtration.HigherHorizontal d.val) :=
  W.rank.filtration.horizontalImageOfSubmodule (D.spaces d) d.val

theorem horizontal_frequency (n : ℕ) (d : Fin n → Fin (s + 1)) (a : FreeMagma (Fin n))
    (hd : lieTreeWeight (fun j => (d j).val) a = s) (hr : a.length = r)
    (v : ∀ j, Fin 4 → W.rank.filtration.HigherHorizontal (d j).val)
    (hv : ∀ j, v j ∈ D.horizontal (d j)) :
    W.vertical.frequency (W.rank.filtration.horizontalTreeValue (fun j => (d j).val) a
        (fun j => v j 0)) +
      W.vertical.frequency (W.rank.filtration.horizontalTreeValue (fun j => (d j).val) a
        (fun j => v j 1)) -
      W.vertical.frequency (W.rank.filtration.horizontalTreeValue (fun j => (d j).val) a
        (fun j => v j 2)) -
      W.vertical.frequency (W.rank.filtration.horizontalTreeValue (fun j => (d j).val) a
        (fun j => v j 3)) = 0 := by
  obtain ⟨t, ht⟩ := D.nonempty
  apply (R.interval ⟨t, D.subset ht⟩).refilteredHorizontalImage_frequency
    (D.witness t ht).index (D.witness t ht).subalgebra (fun j => (d j).val) a hd hr
    ((D.witness t ht).bracket n (fun j => (d j).val) a hd hr) v
  intro j
  rw [D.horizontalImage_eq t ht (d j)]
  exact hv j

theorem sunflower_bracket (n : ℕ) (d : Fin n → Fin (s + 1)) (a : FreeMagma (Fin n))
    (hd : lieTreeWeight (fun j => (d j).val) a = s) (hr : a.length = r)
    (v : ∀ j, W.rank.filtration.HigherHorizontal (d j).val)
    (hv : ∀ j, v j ∈ fourFirstProjection (D.horizontal (d j)))
    (j k : Fin n) (hjk : j ≠ k) (hj : j ∈ lieTreeSupport a) (hk : k ∈ lieTreeSupport a)
    (hvj : v j ∈ fourDependentProjection (D.horizontal (d j)))
    (hvk : v k ∈ fourDependentProjection (D.horizontal (d k))) :
    W.vertical.frequency (W.rank.filtration.horizontalTreeValue (fun j => (d j).val) a v) = 0 :=
  four_dependent_inputs_vanish (lieTreeSupport a)
    (W.rank.filtration.horizontalTreeValue (fun j => (d j).val) a)
    (fun u j hj hu => W.rank.filtration.horizontalTreeValue_zero_of_leaf
      (fun j => (d j).val) a u (i := j) hj hu)
    W.vertical.frequency (map_zero _) (fun j => D.horizontal (d j))
    (D.horizontal_frequency n d a hd hr) v hv j k hjk hj hk hvj hvk

theorem sunflower_representatives (n : ℕ) (d : Fin n → Fin (s + 1)) (a : FreeMagma (Fin n))
    (hd : lieTreeWeight (fun j => (d j).val) a = s) (hr : a.length = r)
    (v : ∀ j, W.rank.filtration.layer (d j).val 1)
    (hv : ∀ j, W.rank.filtration.higherHorizontalMk (d j).val (v j) ∈
      fourFirstProjection (D.horizontal (d j)))
    (j k : Fin n) (hjk : j ≠ k) (hj : j ∈ lieTreeSupport a) (hk : k ∈ lieTreeSupport a)
    (hvj : W.rank.filtration.higherHorizontalMk (d j).val (v j) ∈
      fourDependentProjection (D.horizontal (d j)))
    (hvk : W.rank.filtration.higherHorizontalMk (d k).val (v k) ∈
      fourDependentProjection (D.horizontal (d k))) :
    W.vertical.frequency (lieTreeEval (fun j => (v j).val) a) = 0 := by
  have h := D.sunflower_bracket n d a hd hr
    (fun j => W.rank.filtration.higherHorizontalMk (d j).val (v j)) hv j k hjk hj hk hvj hvk
  rwa [W.rank.filtration.horizontalTreeValue_mk (fun j => (d j).val) a hd hr v] at h

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_common_rank_relation (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {b p : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)}, 0 ≤ p → b ≤ p →
      (R : NativeRankRelation W out H p p) →
      Real.exp ((p + C) ^ C) ≤ N → Nonempty (R.CommonData ((p + C) ^ C)) := by
  classical
  obtain ⟨c, _, hcommon⟩ := exists_common_rank_interval_data s hs
  obtain ⟨C, hC, hbudget⟩ := exists_common_rank_relation_budget c
  refine ⟨C, hC, ?_⟩
  intro r N _ b p W out H hp hbp R hN
  let A := (p + c) ^ c
  have hsum : p + A ≤ (p + C) ^ C := hbudget p hp
  have hAQ : A ≤ (p + C) ^ C := by linarith
  obtain ⟨t₀, ht₀⟩ := R.quadruples_nonempty
  let : Nonempty R.quadruples := ⟨⟨t₀, ht₀⟩⟩
  have hlong (t : R.quadruples) (_ht : t ∈ (Finset.univ : Finset R.quadruples)) :
      Real.exp ((p + c) ^ c) ≤ ((R.interval t).length : ℝ) :=
    (R.interval t).length_exp_lower_bound ((Real.exp_le_exp.mpr hsum).trans hN)
  obtain ⟨K, T, _, hT, hsize, _, hdata⟩ :=
    hcommon hp hbp R.interval Finset.univ Finset.univ_nonempty hlong
  let e : R.quadruples ↪ (ZMod N × ZMod N × ZMod N) :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let Q := T.map e
  have hQR : Q ⊆ R.quadruples := by
    intro t ht
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ht
    exact u.property
  have hQ : Q.Nonempty := by
    obtain ⟨u, hu⟩ := hT
    exact ⟨e u, Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩
  have hsize' : Real.exp (-A) * (R.quadruples.card : ℝ) ≤ (T.card : ℝ) := by
    simpa only [Finset.card_univ, Fintype.card_coe] using hsize
  have hdensity : Real.exp (-(p + A)) * (Fintype.card (ZMod N) : ℝ) ^ 3 ≤ Q.card := by
    calc
      _ = Real.exp (-A) * (Real.exp (-p) * (Fintype.card (ZMod N) : ℝ) ^ 3) := by
        rw [show -(p + A) = -A + -p by ring, Real.exp_add]
        ring
      _ ≤ Real.exp (-A) * R.quadruples.card :=
        mul_le_mul_of_nonneg_left R.density (Real.exp_pos _).le
      _ ≤ T.card := hsize'
      _ = Q.card := by simp only [Q, Finset.card_map]
  have hwitness (t : ZMod N × ZMod N × ZMod N) (ht : t ∈ Q) :
      ∃ E : (R.interval ⟨t, hQR ht⟩).SunflowerWitness ((p + C) ^ C),
        ∀ d : Fin (s + 1), E.projection d.val = K d := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨E, hproj, _⟩ := hdata u hu
    exact ⟨E.mono hAQ, hproj⟩
  refine ⟨{
    quadruples := Q
    subset := hQR
    nonempty := hQ
    density := ?_
    spaces := K
    witness := fun t ht => Classical.choose (hwitness t ht)
    projection := fun t ht => Classical.choose_spec (hwitness t ht) }⟩
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hsum))
    (by positivity)).trans hdensity

end Erdos3

end

section

namespace Erdos3

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_common_rank_relation (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
      Real.exp ((p + C) ^ C) ≤ N →
      ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)) (q : ℝ),
        H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧
        Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (H.card : ℝ) ∧
        p ≤ q ∧ q ≤ (p + C) ^ C ∧
        ∃ R : NativeRankRelation W.family out H q q,
          Nonempty (R.CommonData ((p + C) ^ C)) := by
  obtain ⟨a, _, hrelation⟩ := exists_native_rank_relation s
  obtain ⟨c, _, hcommon⟩ := exists_common_rank_relation s hs
  obtain ⟨C, hC, hbudget⟩ := exists_native_common_rank_budget a c
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf hN
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  let q := p + (p + a) ^ a + 2
  have hpow : 0 ≤ (p + a) ^ a := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hbase : (p + a) ^ a ≤ q := by dsimp [q]; linarith
  obtain ⟨hqC, hcommonC⟩ := hbudget p hp
  obtain ⟨out, H, hHW, hH, hshort, hHsize, ⟨R⟩⟩ := hrelation W hf
  let R' : NativeRankRelation W.family out H q q := R.mono hbase hbase
  obtain ⟨D⟩ := hcommon hq hpq R' ((Real.exp_le_exp.mpr hcommonC).trans hN)
  refine ⟨out, H, q, hHW, hH, hshort, ?_, hpq, hqC, R', ⟨D.mono hcommonC⟩⟩
  exact (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (hbase.trans hqC))) (Nat.cast_nonneg _)).trans hHsize

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}

theorem exists_bounded_coefficient_corrections (D : R.CommonData P) (hs : 1 ≤ s) (hP : 0 ≤ P)
    (t : ZMod N × ZMod N × ZMod N) (ht : t ∈ D.quadruples) :
    let I := R.interval ⟨t, D.subset ht⟩
    let V : I.SunflowerWitness P := D.witness t ht
    ∃ E Q : ∀ α : Unit →₀ ℕ,
        (W.rank.filtration.fourHorizontalLayer (Finsupp.weight (fun _ : Unit => 1) α)).baseChange ℝ,
      (∀ α j, |(W.fourRankBasis.baseChange ℝ).repr (E α).val j| ≤
        Real.exp ((P + 3) ^ 2) / monomialScale (fun _ : Unit => (I.length : ℝ)) α) ∧
      (∀ α, (fun j => (W.fourRankBasis.baseChange ℝ).repr (Q α).val j) ∈
        realDenominatorGrid V.projectedDenominator) ∧
      ∀ (α : Unit →₀ ℕ) (hα : Finsupp.weight (fun _ : Unit => 1) α ≤ s),
        W.rank.filtration.realFourHorizontalMap (Finsupp.weight (fun _ : Unit => 1) α)
            (V.projectedOrbitCoefficient α - E α - Q α) ∈
          (D.horizontal ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩).baseChange ℝ := by
  intro I V
  obtain ⟨E, Q, hE, hQ, hres⟩ := V.exists_bounded_coefficient_corrections hs hP
  refine ⟨E, Q, hE, hQ, ?_⟩
  intro α hα
  exact (congrArg (fun U => _ ∈ U.baseChange ℝ)
    (D.horizontalImage_eq t ht ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩)).mp
    (hres α)

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankHorizontalRepresentatives
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s n r : ℕ}
  {D : RationalFilteredNilmanifold L s n} (R : D.DegreeRankStructure r)

theorem exists_rank_two_basis (d : Fin (s + 1)) (hd : 1 ≤ d.val) {p : ℝ}
    (hR : R.ComplexityLE p) :
    ∃ b : Basis (Fin (finrank ℚ (R.filtration.layer d.val 2))) ℚ (R.filtration.layer d.val 2),
      ∀ j k, rationalLogHeight (D.basis.repr (b j : L) k) ≤ p := by
  by_cases hs : 2 < s + 1
  · exact ⟨R.basis d ⟨2, hs⟩, hR.2 d ⟨2, hs⟩⟩
  · have hbot : R.filtration.layer d.val 2 = ⊥ := by
      apply bot_unique
      calc
        R.filtration.layer d.val 2 ≤ R.filtration.layer s (r + 1) :=
          R.filtration.lex_antitone (Or.inr ⟨by omega, by have hr := R.filtration.rank_le_degree; omega⟩)
        _ = ⊥ := R.filtration.terminal
    let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
    let b := Module.finBasis ℚ (R.filtration.layer d.val 2)
    refine ⟨b, fun j k => ?_⟩
    have hb : (b j : L) = 0 := by
      have h := (b j).property
      simpa only [hbot, Submodule.mem_bot] using h
    rw [hb]
    simpa [rationalLogHeight] using (Nat.cast_nonneg n).trans hR.1.1

theorem exists_horizontal_ambient_basis (d : Fin (s + 1)) (hd : 1 ≤ d.val)
    {p : ℝ} (hp : 0 ≤ p) (hR : R.ComplexityLE p) :
    ∃ H : ℕ, 1 ≤ H ∧ (H : ℝ) ≤ Real.exp ((p + 3) ^ 7) ∧
      ∃ m : ℕ, m ≤ n ∧ ∃ f : Basis (Fin m) ℚ (L ⧸ R.filtration.layer d.val 2),
        ∀ i j, RationalHeightLE (f.repr ((R.filtration.layer d.val 2).mkQ (D.basis j)) i) H := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  obtain ⟨b, hb⟩ := R.exists_rank_two_basis d hd hR
  have hdim : (finrank ℚ (R.filtration.layer d.val 2) : ℝ) ≤ p + 1 := by
    calc
      _ ≤ (finrank ℚ L : ℝ) := by exact_mod_cast Submodule.finrank_le (R.filtration.layer d.val 2)
      _ = n := by rw [finrank_eq_card_basis D.basis, Fintype.card_fin]
      _ ≤ p + 1 := hR.1.1.trans (by linarith)
  obtain ⟨H, hH, hHp, m, hm, f, hf⟩ := exists_submodule_quotient_basis_exp D.basis
    (R.filtration.layer d.val 2) (fun j => (b j : L))
    (span_submodule_basis (R.filtration.layer d.val 2) b) (one_le_ceil_exp p)
    (fun j k => rationalHeightLE_ceil_exp (hb j k)) (by linarith : 0 ≤ p + 1)
    (by simpa only [Fintype.card_fin] using hdim) (ceil_exp_le_exp_add_one hp)
  refine ⟨H, hH, ?_, m, ?_, f, hf⟩
  · convert hHp using 2
    ring
  · simpa only [Fintype.card_fin] using hm

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

open Module
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s n r : ℕ}
  {D : RationalFilteredNilmanifold L s n} (R : D.DegreeRankStructure r)

theorem exists_controlled_horizontal_representatives
    {σ : Type*} (d : Fin (s + 1)) (hd : 1 ≤ d.val)
    {p : ℝ} (hp : 0 ≤ p) (hR : R.ComplexityLE p)
    {t : ℕ} (ht : t ≤ n) (f : Basis (Fin t) ℚ (L ⧸ R.filtration.layer d.val 2))
    (hf : ∀ i j, rationalLogHeight (f.repr ((R.filtration.layer d.val 2).mkQ (D.basis j)) i) ≤ p)
    {l : ℕ} (hl : 0 < l) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget ((p + 3) ^ 4)) ≤ T i) :
    let P : ℝ := (p + 3) ^ 4
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (P + ((P + 2) ^ 3 + (P + 2) ^ 36)) ∧ l ∣ m ∧
      ∀ (α : σ →₀ ℕ), α ≠ 0 →
        ∀ (x y z : ℝ ⊗[ℚ] R.filtration.HigherHorizontal d.val) (a q : Fin t → ℝ),
        R.filtration.realHigherHorizontalCoordinates d.val f (x - y - z) = a + q →
        ‖a‖ ≤ Real.exp P / monomialScale T α → q ∈ realDenominatorGrid l →
        ∃ E Q : (R.filtration.layer d.val 1).baseChange ℝ,
          R.filtration.realHigherHorizontalCoordinates d.val f
            (R.filtration.realHorizontalMap d.val E) = a ∧
          R.filtration.realHigherHorizontalCoordinates d.val f
            (R.filtration.realHorizontalMap d.val Q) = q ∧
          x - y - R.filtration.realHorizontalMap d.val E -
            R.filtration.realHorizontalMap d.val Q = z ∧
          ‖(D.basis.baseChange ℝ).equivFun E.val‖ ≤
            Real.exp ((P + 2) ^ 3 + (P + 2) ^ 18 + P) / monomialScale T α ∧
          (D.basis.baseChange ℝ).equivFun Q.val ∈ realDenominatorGrid m := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let b := R.basis d ⟨1, by omega⟩
  let v : Fin (finrank ℚ (R.filtration.layer d.val 1)) → L := fun j => b j
  let K := ⌈Real.exp p⌉₊
  let H := max K ((n + 1) * (K * K) ^ n)
  let P : ℝ := (p + 3) ^ 4
  have hP : p + 1 ≤ P := by
    simpa only [P, show p + 1 + 2 = p + 3 by ring] using
      le_power_budget (p := p + 1) (by linarith) (by decide : 1 ≤ 4)
  have hpP : p ≤ P := (by linarith : p ≤ p + 1).trans hP
  have hn : (n : ℝ) ≤ p := hR.1.1
  have hvdim : finrank ℚ (R.filtration.layer d.val 1) ≤ n := by
    simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using
      Submodule.finrank_le (R.filtration.layer d.val 1)
  have hH : 1 ≤ H := (one_le_ceil_exp p).trans (Nat.le_max_left _ _)
  have hHP : (H : ℝ) ≤ Real.exp P := by
    change ((max K (replicatedFrequencyHeight n K) : ℕ) : ℝ) ≤ Real.exp P
    rw [Nat.cast_max]
    exact max_le ((ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr hP))
      (replicatedFrequencyHeight_ceil_exp n hp hn)
  have hvH : ∀ j i, RationalHeightLE (D.basis.repr (v j) i) H := by
    intro j i
    exact (rationalHeightLE_ceil_exp (hR.2 d ⟨1, by omega⟩ j i)).mono (Nat.le_max_left _ _)
  have hfH : ∀ j i,
      RationalHeightLE (R.filtration.ambientHorizontalCoordinates d.val f (v j) i) H := by
    intro j i
    have h := linearMap_coordinate_height D.basis f (R.filtration.layer d.val 2).mkQ
      (fun j i => rationalHeightLE_ceil_exp (hf i j)) (v j)
      (fun i => rationalHeightLE_ceil_exp (hR.2 d ⟨1, by omega⟩ j i)) i
    exact (show RationalHeightLE
      (R.filtration.ambientHorizontalCoordinates d.val f (v j) i)
      ((n + 1) * (K * K) ^ n) from by
        simpa only [Fintype.card_fin, DegreeRankLieFiltration.ambientHorizontalCoordinates,
          LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.equivFun_apply] using h).mono
        (Nat.le_max_right _ _)
  exact R.filtration.exists_controlled_horizontal_lifts d.val f D.basis v
    (span_submodule_basis _ b) hH hl hvH hfH (hp.trans hpP)
    (by simpa only [Fintype.card_fin] using hn.trans hpP)
    (by simpa only [Fintype.card_fin] using (Nat.cast_le.mpr ht).trans (hn.trans hpP))
    (by simpa only [Fintype.card_fin] using (Nat.cast_le.mpr hvdim).trans (hn.trans hpP))
    hHP (hlp.trans (Real.exp_le_exp.mpr hpP)) T hT

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankNativeCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankInterval.SunflowerWitness

open Module RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {ι κ : Type*} [Fintype ι] {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  {I : NativeRankInterval W out H t branch p q}

theorem projectedOrbitCoefficient_native_coordinates (D : I.SunflowerWitness P)
    (hs : 1 ≤ s) (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (α : Unit →₀ ℕ)
    (f : Basis ι ℚ (W.L ⧸ W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2))
    (k : Fin 4) (i : ι) :
    W.rank.filtration.realFourAmbientCoordinates (Finsupp.weight (fun _ : Unit => 1) α) f
        (D.projectedOrbitCoefficient α).val ⟨k, i⟩ =
      (f.baseChange ℝ).repr
        ((W.rank.filtration.higherHorizontalAmbient (Finsupp.weight (fun _ : Unit => 1) α)).baseChange ℝ
          (W.horizontalCoefficient hs c τ hG α
            (rankQuadrupleParameters t ((![1, 2, 0, 3] : Fin 4 → Fin 4) k)))) i := by
  have hmap := congrFun (W.rank.filtration.realFourHorizontalCoordinates_map
    (Finsupp.weight (fun _ : Unit => 1) α) f (D.projectedOrbitCoefficient α)).symm ⟨k, i⟩
  have hcomponent := W.rank.filtration.realFourHorizontalCoordinates_component
    (Finsupp.weight (fun _ : Unit => 1) α) f
    (W.rank.filtration.realFourHorizontalMap (Finsupp.weight (fun _ : Unit => 1) α)
      (D.projectedOrbitCoefficient α)) k i
  exact hmap.trans (hcomponent.trans (congrArg
    (fun x => (f.baseChange ℝ).repr
      ((W.rank.filtration.higherHorizontalAmbient (Finsupp.weight (fun _ : Unit => 1) α)).baseChange ℝ x) i)
    (D.projectedOrbitCoefficient_native_component hs c τ hG α k)))

end Erdos3.NativeRankInterval.SunflowerWitness

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonUniformCoefficientCorrections
noncomputable section
namespace OAI

section

namespace Erdos3

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

namespace NativeRankInterval.SunflowerWitness

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {t : ZMod N × ZMod N × ZMod N} {branch : Bool}
  {I : NativeRankInterval W out H t branch p q}

theorem mono_projectedDenominator (D : I.SunflowerWitness P) (hPQ : P ≤ Q) :
    (D.mono hPQ).projectedDenominator = D.projectedDenominator := rfl

end NativeRankInterval.SunflowerWitness

namespace NativeRankRelation.CommonData

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}

theorem exists_common_projected_denominator (D : R.CommonData P) (hP : 0 ≤ P) :
    ∃ (E : R.CommonData ((P + 2) ^ 3 + 2 * P)) (l : ℕ),
      E.quadruples ⊆ D.quadruples ∧ E.spaces = D.spaces ∧ 0 < l ∧
      (l : ℝ) ≤ Real.exp ((P + 2) ^ 3 + P) ∧
      ∀ t (ht : t ∈ E.quadruples), (E.witness t ht).projectedDenominator = l := by
  classical
  let B := (P + 2) ^ 3 + P
  let code (t : ZMod N × ZMod N × ZMod N) :=
    if ht : t ∈ D.quadruples then (D.witness t ht).projectedDenominator else 1
  let A := (Finset.Icc 1 ⌊Real.exp B⌋₊ : Finset ℕ)
  have hcode (t) (ht : t ∈ D.quadruples) : code t ∈ (A : Set ℕ) := by
    simp only [code, dite_eq_left ht, Finset.mem_coe, A, Finset.mem_Icc]
    exact ⟨(D.witness t ht).projectedDenominator_pos,
      Nat.le_floor ((D.witness t ht).projectedDenominator_bound hP)⟩
  have hcount : ((A : Set ℕ).ncard : ℝ) ≤ Real.exp B := by
    simpa only [Set.ncard_coe_finset, A, Nat.card_Icc, Nat.add_sub_cancel] using
      Nat.floor_le (Real.exp_pos B).le
  obtain ⟨l, hl, T, hTD, hT, hconst, hsize⟩ := exists_exponential_constant_fiber
    D.quadruples D.nonempty code A A.finite_toSet hcode hcount
  have hPP : P ≤ (P + 2) ^ 3 + 2 * P := by
    have hcube : 0 ≤ (P + 2) ^ 3 := by positivity
    linarith
  let E : R.CommonData ((P + 2) ^ 3 + 2 * P) := {
    quadruples := T
    subset := hTD.trans D.subset
    nonempty := hT
    density := by
      calc
        Real.exp (-((P + 2) ^ 3 + 2 * P)) * (Fintype.card (ZMod N) : ℝ) ^ 3 =
            Real.exp (-B) * (Real.exp (-P) * (Fintype.card (ZMod N) : ℝ) ^ 3) := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          dsimp only [B]
          ring
        _ ≤ Real.exp (-B) * D.quadruples.card :=
          mul_le_mul_of_nonneg_left D.density (Real.exp_pos _).le
        _ ≤ T.card := hsize
    spaces := D.spaces
    witness := fun t ht => (D.witness t (hTD ht)).mono hPP
    projection := fun t ht d => D.projection t (hTD ht) d }
  have hl' : 1 ≤ l ∧ l ≤ ⌊Real.exp B⌋₊ := Finset.mem_Icc.mp hl
  refine ⟨E, l, hTD, rfl, hl'.1,
    (Nat.cast_le.mpr hl'.2).trans (Nat.floor_le (Real.exp_pos B).le), ?_⟩
  intro t ht
  change ((D.witness t (hTD ht)).mono hPP).projectedDenominator = l
  rw [NativeRankInterval.SunflowerWitness.mono_projectedDenominator]
  simpa only [code, dite_eq_left (hTD ht)] using hconst t ht

end NativeRankRelation.CommonData

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}

theorem exists_uniform_coefficient_corrections (D : R.CommonData P) (hs : 1 ≤ s) (hP : 0 ≤ P) :
    let B := (P + 2) ^ 3 + 2 * P
    ∃ (C : R.CommonData B) (l : ℕ), C.quadruples ⊆ D.quadruples ∧ C.spaces = D.spaces ∧
      0 < l ∧ (l : ℝ) ≤ Real.exp ((P + 2) ^ 3 + P) ∧
      ∀ t (ht : t ∈ C.quadruples),
        let I := R.interval ⟨t, C.subset ht⟩
        let V : I.SunflowerWitness B := C.witness t ht
        ∃ E Q : ∀ α : Unit →₀ ℕ,
            (W.rank.filtration.fourHorizontalLayer (Finsupp.weight (fun _ : Unit => 1) α)).baseChange ℝ,
          (∀ α j, |(W.fourRankBasis.baseChange ℝ).repr (E α).val j| ≤
            Real.exp ((B + 3) ^ 2) / monomialScale (fun _ : Unit => (I.length : ℝ)) α) ∧
          (∀ α, (fun j => (W.fourRankBasis.baseChange ℝ).repr (Q α).val j) ∈
            realDenominatorGrid l) ∧
          ∀ (α : Unit →₀ ℕ) (hα : Finsupp.weight (fun _ : Unit => 1) α ≤ s),
            W.rank.filtration.realFourHorizontalMap (Finsupp.weight (fun _ : Unit => 1) α)
                (V.projectedOrbitCoefficient α - E α - Q α) ∈
              (C.horizontal ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩).baseChange ℝ := by
  intro B
  obtain ⟨C, l, hCD, hspaces, hl, hbound, hdenom⟩ := D.exists_common_projected_denominator hP
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨C, l, hCD, hspaces, hl, hbound, ?_⟩
  intro t ht I V
  obtain ⟨E, Q, hE, hQ, hres⟩ := C.exists_bounded_coefficient_corrections hs hB t ht
  refine ⟨E, Q, hE, ?_, hres⟩
  intro α
  simpa only [hdenom t ht] using hQ α

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CommonNativeCoordinateCorrections
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open Module RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {κ : Type*} [Fintype κ] {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem spaces_le_fourHorizontalLayer (d : Fin (s + 1)) :
    D.spaces d ≤ W.rank.filtration.fourHorizontalLayer d.val := by
  obtain ⟨t, ht⟩ := D.nonempty
  rw [← D.projection t ht d]
  let I := R.interval ⟨t, D.subset ht⟩
  let V : I.SunflowerWitness P := D.witness t ht
  change I.refilteredProjectionImage V.index V.subalgebra d.val ≤ _
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact (W.rank.filtration.mem_fourHorizontalLayer d.val _).mpr
    (I.rankProjection_mem_refiltered V.index V.subalgebra d.val y hy)

noncomputable def coordinateSpace (d : Fin (s + 1))
    (f : Basis κ ℚ (W.L ⧸ W.rank.filtration.layer d.val 2)) :
    Submodule ℚ (Fin 4 → κ → ℚ) :=
  (D.horizontal d).map (W.rank.filtration.fourHorizontalCoordinates d.val f)

theorem coordinateSpace_eq_map (d : Fin (s + 1))
    (f : Basis κ ℚ (W.L ⧸ W.rank.filtration.layer d.val 2)) :
    D.coordinateSpace d f = (D.spaces d).map (W.rank.filtration.fourAmbientCoordinates d.val f) :=
  W.rank.filtration.horizontalImage_coordinates d.val f (D.spaces d) (D.spaces_le_fourHorizontalLayer d)

theorem exists_coordinate_generators (hP : 0 ≤ P) (d : Fin (s + 1))
    (f : Basis κ ℚ (W.L ⧸ W.rank.filtration.layer d.val 2)) {K : ℕ}
    (hf : ∀ i j, RationalHeightLE
      (f.repr ((W.rank.filtration.layer d.val 2).mkQ (W.model.basis j)) i) K) :
    ∃ v : Fin (Fintype.card (Σ _ : Fin 4, Fin W.dim)) → (Fin 4 → κ → ℚ),
      Submodule.span ℚ (Set.range v) = D.coordinateSpace d f ∧
      ∀ a k i, RationalHeightLE (v a k i)
        ((W.dim + 1) * (⌈Real.exp (refiltrationCoordinateBudget P)⌉₊ * K) ^ W.dim) := by
  obtain ⟨v, hspan, hv⟩ := (mem_heightBoundedSubspaces W.fourRankBasis _ _ _).mp
    (D.spaces_mem_candidates hP d)
  let φ := W.rank.filtration.fourAmbientCoordinates d.val f
  refine ⟨fun a => φ (v a), ?_, ?_⟩
  · rw [D.coordinateSpace_eq_map, ← hspan, Submodule.map_span, ← Set.range_comp]
    rfl
  · intro a k i
    have hv' (j : Fin 4) (l : Fin W.dim) :
        RationalHeightLE (W.model.basis.repr (v a j) l)
          ⌈Real.exp (refiltrationCoordinateBudget P)⌉₊ := by
      simpa only [NativeDegreeRankFamily.fourRankBasis, Pi.basis_repr] using hv a ⟨j, l⟩
    simpa only [Fintype.card_fin] using W.rank.filtration.fourAmbientCoordinates_height
      d.val f W.model.basis hf (v a) hv' k i

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}

theorem exists_bounded_coordinate_generators (D : R.CommonData P) (hP : 0 ≤ P) (hbP : b ≤ P)
    (d : Fin (s + 1)) (hd : 1 ≤ d.val) :
    ∃ m : ℕ, m ≤ W.dim ∧ ∃ f : Basis (Fin m) ℚ (W.L ⧸ W.rank.filtration.layer d.val 2),
      (∀ i j, rationalLogHeight (f.repr ((W.rank.filtration.layer d.val 2).mkQ (W.model.basis j)) i) ≤
        (P + 3) ^ 7) ∧
      ∃ v : Fin (Fintype.card (Σ _ : Fin 4, Fin W.dim)) → (Fin 4 → Fin m → ℚ),
        Submodule.span ℚ (Set.range v) = D.coordinateSpace d f ∧
        ∀ a k i, rationalLogHeight (v a k i) ≤ horizontalCoordinateBudget P := by
  obtain ⟨K, hK, hKp, m, hm, f, hf⟩ :=
    W.rank.exists_horizontal_ambient_basis d hd hP (W.complexity.mono W.rank hbP)
  obtain ⟨v, hv, hheight⟩ := D.exists_coordinate_generators hP d f hf
  have hdim : (W.dim : ℝ) ≤ P := W.complexity.1.1.trans hbP
  have hbound := horizontalCoordinateHeight_bound hP W.dim
    ⌈Real.exp (refiltrationCoordinateBudget P)⌉₊ K hdim
    (ceil_exp_le_exp_add_one (refiltrationCoordinateBudget_nonneg hP)) hKp
  refine ⟨m, hm, f, (fun i j => rationalLogHeight_le_of_height (hf i j) hKp), v, hv, ?_⟩
  intro a k i
  exact rationalLogHeight_le_of_height (hheight a k i) hbound

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {κ : Type*} [Fintype κ] {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (d : Fin (s + 1)) (f : Basis κ ℚ (W.L ⧸ W.rank.filtration.layer d.val 2))

noncomputable def realCoordinateSpace : Submodule ℝ ((Σ _ : Fin 4, κ) → ℝ) :=
  ((D.coordinateSpace d f).baseChange ℝ).map
    (DegreeRankLieFiltration.realFourCoordinateEquiv (ι := κ)).toLinearMap

theorem realCoordinateSpace_eq_image :
    D.realCoordinateSpace d f =
      ((D.horizontal d).baseChange ℝ).map (W.rank.filtration.realFourHorizontalCoordinates d.val f) :=
  (W.rank.filtration.realFourHorizontalCoordinates_image d.val f (D.horizontal d)).symm

theorem realCoordinateSpace_mem
    (x : (W.rank.filtration.fourHorizontalLayer d.val).baseChange ℝ)
    (hx : W.rank.filtration.realFourHorizontalMap d.val x ∈ (D.horizontal d).baseChange ℝ) :
    W.rank.filtration.realFourAmbientCoordinates d.val f x.val ∈ D.realCoordinateSpace d f := by
  rw [D.realCoordinateSpace_eq_image, ← W.rank.filtration.realFourHorizontalCoordinates_map d.val f x]
  exact ⟨_, hx, rfl⟩

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {κ : Type*} [Fintype κ] {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}

theorem exists_coordinate_corrections (D : R.CommonData P) (hs : 1 ≤ s) (hP : 0 ≤ P)
    (t : ZMod N × ZMod N × ZMod N) (ht : t ∈ D.quadruples)
    (α : Unit →₀ ℕ) (hα : Finsupp.weight (fun _ : Unit => 1) α ≤ s)
    (f : Basis κ ℚ (W.L ⧸ W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2))
    {K : ℕ} (hf : ∀ i j, RationalHeightLE
      (f.repr ((W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2).mkQ (W.model.basis j)) i) K) :
    let I := R.interval ⟨t, D.subset ht⟩
    let V : I.SunflowerWitness P := D.witness t ht
    ∃ E Q : (Σ _ : Fin 4, κ) → ℝ,
      (∀ j, |E j| ≤ ((W.dim : ℝ) + 1) * (K + 1) *
        (Real.exp ((P + 3) ^ 2) / monomialScale (fun _ : Unit => (I.length : ℝ)) α)) ∧
      Q ∈ realDenominatorGrid (matrixDenominator (quotientCoordinateMatrix W.model.basis f) * V.projectedDenominator) ∧
      W.rank.filtration.realFourAmbientCoordinates (Finsupp.weight (fun _ : Unit => 1) α) f
          (V.projectedOrbitCoefficient α).val - E - Q ∈
        D.realCoordinateSpace ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩ f := by
  intro I V
  obtain ⟨E, Q, hE, hQ, hres⟩ := D.exists_bounded_coefficient_corrections hs hP t ht
  let φ := W.rank.filtration.realFourAmbientCoordinates (Finsupp.weight (fun _ : Unit => 1) α) f
  refine ⟨φ (E α).val, φ (Q α).val, ?_, ?_, ?_⟩
  · intro j
    have hscale := monomialScale_pos (fun _ : Unit => (I.length : ℝ))
      (fun _ => by exact_mod_cast I.length_pos) α
    have hbound := W.rank.filtration.realFourAmbientCoordinates_bound
      (Finsupp.weight (fun _ : Unit => 1) α) f W.model.basis hf (E α).val
      (div_nonneg (Real.exp_pos _).le hscale.le) (hE α) j.1 j.2
    simpa only [Fintype.card_fin] using hbound
  · exact W.rank.filtration.realFourAmbientCoordinates_grid
      (Finsupp.weight (fun _ : Unit => 1) α) f W.model.basis V.projectedDenominator (Q α).val (hQ α)
  · have h := D.realCoordinateSpace_mem
      ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩ f
      (V.projectedOrbitCoefficient α - E α - Q α) (hres α hα)
    change φ ((V.projectedOrbitCoefficient α).val - (E α).val - (Q α).val) ∈ _ at h
    simpa only [map_sub] using h

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {ι κ : Type*} [Fintype ι] {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}

theorem exists_uniform_native_coordinate_corrections
    (D : R.CommonData P) (hs : 1 ≤ s) (hP : 0 ≤ P)
    (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i})) :
    let B := (P + 2) ^ 3 + 2 * P
    ∃ (C : R.CommonData B) (l : ℕ), C.quadruples ⊆ D.quadruples ∧ C.spaces = D.spaces ∧
      0 < l ∧ (l : ℝ) ≤ Real.exp ((P + 2) ^ 3 + P) ∧
      ∀ (α : Unit →₀ ℕ) (hα : Finsupp.weight (fun _ : Unit => 1) α ≤ s)
        (f : Basis ι ℚ (W.L ⧸ W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2))
        (K : ℕ),
        (∀ i j, RationalHeightLE
          (f.repr ((W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2).mkQ
            (W.model.basis j)) i) K) →
        ∀ t (ht : t ∈ C.quadruples),
          let I := R.interval ⟨t, C.subset ht⟩
          ∃ E Q : (Σ _ : Fin 4, ι) → ℝ,
            (∀ j, |E j| ≤ ((W.dim : ℝ) + 1) * (K + 1) *
              (Real.exp ((B + 3) ^ 2) / monomialScale (fun _ : Unit => (I.length : ℝ)) α)) ∧
            Q ∈ realDenominatorGrid (matrixDenominator (quotientCoordinateMatrix W.model.basis f) * l) ∧
            ((fun j : Σ _ : Fin 4, ι => (f.baseChange ℝ).repr
              ((W.rank.filtration.higherHorizontalAmbient (Finsupp.weight (fun _ : Unit => 1) α)).baseChange ℝ
                (W.horizontalCoefficient hs c τ hG α
                  (rankQuadrupleParameters t ((![1, 2, 0, 3] : Fin 4 → Fin 4) j.1)))) j.2) - E - Q) ∈
              realFourCoordinateSpan
                (C.coordinateSpace ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩ f) := by
  intro B
  obtain ⟨C, l, hCD, hspaces, hl, hlp, hdenom⟩ := D.exists_common_projected_denominator hP
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨C, l, hCD, hspaces, hl, hlp, ?_⟩
  intro α hα f K hf t ht I
  obtain ⟨E, Q, hE, hQ, hres⟩ := C.exists_coordinate_corrections hs hB t ht α hα f hf
  refine ⟨E, Q, hE, ?_, ?_⟩
  · change Q ∈ realDenominatorGrid
      (matrixDenominator (quotientCoordinateMatrix W.model.basis f) * (C.witness t ht).projectedDenominator) at hQ
    simpa only [hdenom t ht] using hQ
  · have hcoeff : W.rank.filtration.realFourAmbientCoordinates
        (Finsupp.weight (fun _ : Unit => 1) α) f ((C.witness t ht).projectedOrbitCoefficient α).val =
        (fun j : Σ _ : Fin 4, ι => (f.baseChange ℝ).repr
          ((W.rank.filtration.higherHorizontalAmbient (Finsupp.weight (fun _ : Unit => 1) α)).baseChange ℝ
            (W.horizontalCoefficient hs c τ hG α
              (rankQuadrupleParameters t ((![1, 2, 0, 3] : Fin 4 → Fin 4) j.1)))) j.2) := by
      funext j
      exact (C.witness t ht).projectedOrbitCoefficient_native_coordinates hs c τ hG α f j.1 j.2
    rw [hcoeff] at hres
    exact hres

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedNativeDependentApproximations
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

def fourSparseAnchorChange (h : G) : (G × G) ≃ (G × G) where
  toFun u := (u.1, u.1 - u.2 + h)
  invFun u := (u.1, u.1 - u.2 + h)
  left_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · rfl
    · dsimp
      abel_nf
  right_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · rfl
    · dsimp
      abel_nf

theorem exists_simultaneous_four_point_anchors (T : Finset (G × G × G)) {δ : ℝ}
    (hδ : 0 < δ) (hsize : δ * (Fintype.card G : ℝ) ^ 3 ≤ T.card) :
    ∃ (a b c d : G) (S : Finset G), S.Nonempty ∧
      δ ^ 2 * Fintype.card G ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, (b - h, b, a) ∈ T ∧ (c - d, h + (c - d), c) ∈ T := by
  classical
  let w (t : G × G × G) : ℝ := if t ∈ T then 1 else 0
  let f (u : G × G) (h : G) := w (u.2 - h, u.2, u.1)
  let g (u : G × G) (h : G) := w (u.1 - u.2, h + (u.1 - u.2), u.1)
  have hmarginal (h : G) : (𝔼 u, f u h) = 𝔼 u, g u h := by
    apply Fintype.expect_equiv (fourSparseAnchorChange h)
    intro u
    change w (u.2 - h, u.2, u.1) =
      w (u.1 - (u.1 - u.2 + h), h + (u.1 - (u.1 - u.2 + h)), u.1)
    congr 1
    apply Prod.ext
    · abel_nf
    · apply Prod.ext
      · abel_nf
      · rfl
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hmean : δ ≤ 𝔼 h, 𝔼 u, f u h := by
    have htotal : δ ≤ 𝔼 t, w t := by
      rw [Fintype.expect_eq_sum_div_card]
      have hsum : (∑ t, w t) = (T.card : ℝ) := by simp [w]
      rw [hsum]
      have hcard : (Fintype.card (G × G × G) : ℝ) = (Fintype.card G : ℝ) ^ 3 := by
        simp only [Fintype.card_prod, Nat.cast_mul]
        ring
      rw [hcard]
      exact (le_div_iff₀ (by positivity)).mpr hsize
    have he : (𝔼 u : (G × G) × G, f u.1 u.2) = 𝔼 t, w t := by
      apply Fintype.expect_equiv (fourSparse12Equiv G).symm
      intro u
      rfl
    have hsplit : (𝔼 u : (G × G) × G, f u.1 u.2) = 𝔼 u, 𝔼 h, f u h := by
      simpa only [Finset.univ_product_univ] using
        (Finset.expect_product' (Finset.univ : Finset (G × G)) (Finset.univ : Finset G) f)
    rw [Finset.expect_comm, ← hsplit, he]
    exact htotal
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, hpair⟩ :=
    exists_common_slice_of_equal_marginals f g hδ.le hmarginal hmean
  let S := Finset.univ.filter (fun h => (b - h, b, a) ∈ T ∧ (c - d, h + (c - d), c) ∈ T)
  have hind (h : G) : f (a, b) h * g (c, d) h = if h ∈ S then 1 else 0 := by
    simp only [f, g, w, S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp_all
  have hSsize : δ ^ 2 * Fintype.card G ≤ (S.card : ℝ) := by
    simp_rw [hind] at hpair
    rw [Fintype.expect_eq_sum_div_card] at hpair
    have hsum : (∑ h : G, if h ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by simp
    rw [hsum] at hpair
    exact (le_div_iff₀ hG).mp hpair
  have hpos : (0 : ℝ) < S.card := (mul_pos (sq_pos_of_pos hδ) hG).trans_le hSsize
  exact ⟨a, b, c, d, S, Finset.card_pos.mp (by exact_mod_cast hpos), hSsize,
    fun h hh => (Finset.mem_filter.mp hh).2⟩

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}

structure SparseAnchors (D : R.CommonData P) where
  anchors12 : ZMod N × ZMod N
  anchors13 : ZMod N × ZMod N
  shifts : Finset (ZMod N)
  nonempty : shifts.Nonempty
  density : Real.exp (-(2 * P)) * Fintype.card (ZMod N) ≤ (shifts.card : ℝ)
  relations : ∀ h ∈ shifts,
    (anchors12.2 - h, anchors12.2, anchors12.1) ∈ D.quadruples ∧
      (anchors13.1 - anchors13.2, h + (anchors13.1 - anchors13.2), anchors13.1) ∈ D.quadruples

theorem exists_sparse_anchors (D : R.CommonData P) : Nonempty D.SparseAnchors := by
  obtain ⟨a, b, c, d, S, hS, hsize, hmem⟩ :=
    exists_simultaneous_four_point_anchors D.quadruples (Real.exp_pos _) D.density
  refine ⟨{
    anchors12 := (a, b)
    anchors13 := (c, d)
    shifts := S
    nonempty := hS
    density := ?_
    relations := hmem }⟩
  simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_neg] using hsize

namespace SparseAnchors

variable {D : R.CommonData P} (A : D.SparseAnchors)

theorem shifts_subset : A.shifts ⊆ H := by
  intro h hh
  have hmem := (A.relations h hh).1
  have hsecond := (R.interval ⟨_, D.subset hmem⟩).second_mem
  simpa using hsecond

theorem anchors_mem : A.anchors12.1 ∈ H ∧ A.anchors12.2 ∈ H ∧
    A.anchors13.1 ∈ H ∧ A.anchors13.2 ∈ H := by
  obtain ⟨h, hh⟩ := A.nonempty
  have h12 := (A.relations h hh).1
  have h13 := (A.relations h hh).2
  have hfirst := (R.interval ⟨_, D.subset h12⟩).first_mem
  have hthird := (R.interval ⟨_, D.subset h12⟩).third_mem
  have hthird' := (R.interval ⟨_, D.subset h13⟩).third_mem
  have hfourth := (R.interval ⟨_, D.subset h13⟩).fourth_mem
  exact ⟨hthird, hfirst, hthird', by simpa using hfourth⟩

theorem partners_mem (h : ZMod N) (hh : h ∈ A.shifts) :
    A.anchors12.1 - (A.anchors12.2 - h) ∈ H ∧ h + (A.anchors13.1 - A.anchors13.2) ∈ H := by
  exact ⟨(R.interval ⟨_, D.subset (A.relations h hh).1⟩).fourth_mem,
    (R.interval ⟨_, D.subset (A.relations h hh).2⟩).first_mem⟩

end SparseAnchors

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData.SparseAnchors

open Module RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {κ : Type*} {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} {D : R.CommonData P}

theorem exists_anchor_representative_corrections
    (A : D.SparseAnchors) (h₀ : ZMod N) (hh₀ : h₀ ∈ A.shifts)
    (hs : 1 ≤ s) (hp : 0 ≤ p) (hP : 0 ≤ P)
    (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (n : ℕ) (hdenom : ∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator ∣ n) :
    ∃ E Q : ∀ α : Unit →₀ ℕ,
        (W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 1).baseChange ℝ,
      (∀ α, Finsupp.weight (fun _ : Unit => 1) α ≤ s →
        ‖(W.model.basis.baseChange ℝ).equivFun (E α).val‖ ≤
          Real.exp ((P + 3) ^ 2 + (s : ℝ) * p) / monomialScale (fun _ : Unit => (N : ℝ)) α) ∧
      (∀ α, (W.model.basis.baseChange ℝ).equivFun (Q α).val ∈ realDenominatorGrid n) ∧
      ∀ α (hα : Finsupp.weight (fun _ : Unit => 1) α ≤ s),
        W.horizontalCoefficient hs c τ hG α h₀ -
            W.rank.filtration.realHorizontalMap (Finsupp.weight (fun _ : Unit => 1) α) (E α) -
            W.rank.filtration.realHorizontalMap (Finsupp.weight (fun _ : Unit => 1) α) (Q α) ∈
          (fourFirstProjection (D.horizontal
            ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩)).baseChange ℝ := by
  let t := (A.anchors12.2 - h₀, A.anchors12.2, A.anchors12.1)
  have ht : t ∈ D.quadruples := (A.relations h₀ hh₀).1
  let I := R.interval ⟨t, D.subset ht⟩
  let V : I.SunflowerWitness P := D.witness t ht
  obtain ⟨E, Q, hE, hQ, hres⟩ := D.exists_bounded_coefficient_corrections hs hP t ht
  refine ⟨fun α => W.rank.filtration.realFourLayerComponent _ 0 (E α),
    fun α => W.rank.filtration.realFourLayerComponent _ 0 (Q α), ?_, ?_, ?_⟩
  · intro α hα
    have he := W.rank.filtration.realFourLayerComponent_norm_bound
      (Finsupp.weight (fun _ : Unit => 1) α) W.model.basis 0 (E α)
      (div_nonneg (Real.exp_nonneg _) (monomialScale_pos _
        (fun _ => by exact_mod_cast I.length_pos) α).le) (hE α)
    have hb := I.norm_bound_on_modulus hp α hα (Real.exp_nonneg ((P + 3) ^ 2))
      ((W.model.basis.baseChange ℝ).equivFun
        (W.rank.filtration.realFourLayerComponent _ 0 (E α)).val) he
    rwa [← Real.exp_add] at hb
  · intro α
    have hg := W.rank.filtration.realFourLayerComponent_grid
      (Finsupp.weight (fun _ : Unit => 1) α) W.model.basis 0 (Q α)
      V.projectedDenominator (hQ α)
    simpa only [Basis.equivFun_apply] using
      realDenominatorGrid_subset_of_dvd V.projectedDenominator_pos (hdenom t ht) hg
  · intro α hα
    have hm := real_firstProjection_mem
      (D.horizontal ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩) (hres α hα)
    have hfirst : rankQuadrupleParameters t ((![1, 2, 0, 3] : Fin 4 → Fin 4) 0) = h₀ := by
      simp [t, rankQuadrupleParameters]
    let φ := ((LinearMap.proj (0 : Fin 4)).baseChange ℝ).comp
      (W.rank.filtration.realFourHorizontalMap (Finsupp.weight (fun _ : Unit => 1) α))
    have heq : φ (V.projectedOrbitCoefficient α - E α - Q α) =
        φ (V.projectedOrbitCoefficient α) - φ (E α) - φ (Q α) := by
      exact (map_sub φ (V.projectedOrbitCoefficient α - E α) (Q α)).trans
        (congrArg₂ (· - ·) (map_sub φ (V.projectedOrbitCoefficient α) (E α)) rfl)
    change φ (V.projectedOrbitCoefficient α - E α - Q α) ∈ _ at hm
    rw [heq] at hm
    change (LinearMap.proj (0 : Fin 4)).baseChange ℝ
        (W.rank.filtration.realFourHorizontalMap _ (V.projectedOrbitCoefficient α)) -
      (LinearMap.proj (0 : Fin 4)).baseChange ℝ
        (W.rank.filtration.realFourHorizontalMap _ (E α)) -
      (LinearMap.proj (0 : Fin 4)).baseChange ℝ
        (W.rank.filtration.realFourHorizontalMap _ (Q α)) ∈ _ at hm
    rw [V.projectedOrbitCoefficient_native_component hs c τ hG α 0, hfirst,
      W.rank.filtration.realFourLayerComponent_horizontal,
      W.rank.filtration.realFourLayerComponent_horizontal] at hm
    exact hm

end Erdos3.NativeRankRelation.CommonData.SparseAnchors

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

namespace NativeDegreeRankFamily

noncomputable def nativeCoefficientCoordinates
    {ι κ : Type*} [Fintype ι] {s r N : ℕ} [NeZero N] {b : ℝ}
    (W : NativeDegreeRankFamily s r (ZMod N) b) (hs : 1 ≤ s)
    (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (α : Unit →₀ ℕ)
    (f : Basis ι ℚ (W.L ⧸ W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2)) :
    ZMod N → ι → ℝ :=
  fun h i => (f.baseChange ℝ).repr
    ((W.rank.filtration.higherHorizontalAmbient (Finsupp.weight (fun _ : Unit => 1) α)).baseChange ℝ
      (W.horizontalCoefficient hs c τ hG α h)) i

end NativeDegreeRankFamily

namespace NativeRankRelation.CommonData

variable {ι κ : Type*} [Fintype ι] {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}

theorem native_scaled_correction
    (D : R.CommonData P) (hs : 1 ≤ s) (hp : 0 ≤ p) (hP : 0 ≤ P)
    (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (l : ℕ) (hdenom : ∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator = l)
    (α : Unit →₀ ℕ) (hα : Finsupp.weight (fun _ : Unit => 1) α ≤ s)
    (f : Basis ι ℚ (W.L ⧸ W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2))
    {K : ℕ} (hf : ∀ i j, RationalHeightLE
      (f.repr ((W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2).mkQ (W.model.basis j)) i) K)
    (t : ZMod N × ZMod N × ZMod N) (ht : t ∈ D.quadruples) :
    let β := W.nativeCoefficientCoordinates hs c τ hG α f
    ∃ E Q : (Σ _ : Fin 4, ι) → ℝ,
      ‖E‖ ≤ ((W.dim : ℝ) + 1) * (K + 1) *
        (Real.exp ((P + 3) ^ 2 + (s : ℝ) * p) / monomialScale (fun _ : Unit => (N : ℝ)) α) ∧
      Q ∈ realDenominatorGrid (matrixDenominator (quotientCoordinateMatrix W.model.basis f) * l) ∧
      rankCoordinateTuple β t - E - Q ∈ realFourCoordinateSpan
        (D.coordinateSpace ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩ f) := by
  intro β
  obtain ⟨E, Q, hE, hQ, hres⟩ := D.exists_coordinate_corrections hs hP t ht α hα f hf
  let I := R.interval ⟨t, D.subset ht⟩
  let M : ℝ := ((W.dim : ℝ) + 1) * (K + 1) * Real.exp ((P + 3) ^ 2)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hlength : (0 : ℝ) < I.length := by exact_mod_cast I.length_pos
  have hnorm : ‖E‖ ≤ M / monomialScale (fun _ : Unit => (I.length : ℝ)) α := by
    apply (pi_norm_le_iff_of_nonneg (div_nonneg hM
      (monomialScale_pos _ (fun _ => hlength) α).le)).mpr
    intro j
    simpa only [Real.norm_eq_abs, M, mul_div_assoc] using hE j
  refine ⟨E, Q, ?_, ?_, ?_⟩
  · have h := I.norm_bound_on_modulus hp α hα hM E hnorm
    simpa only [M, Real.exp_add, mul_div_assoc, mul_assoc] using h
  · change Q ∈ realDenominatorGrid
      (matrixDenominator (quotientCoordinateMatrix W.model.basis f) * (D.witness t ht).projectedDenominator) at hQ
    simpa only [hdenom t ht] using hQ
  · have hcoeff : W.rank.filtration.realFourAmbientCoordinates
        (Finsupp.weight (fun _ : Unit => 1) α) f ((D.witness t ht).projectedOrbitCoefficient α).val =
        rankCoordinateTuple β t := by
      funext j
      exact (D.witness t ht).projectedOrbitCoefficient_native_coordinates hs c τ hG α f j.1 j.2
    rw [hcoeff] at hres
    exact hres

end NativeRankRelation.CommonData

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData.SparseAnchors

open Module RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {ι κ ν : Type*} [Fintype ι] [Fintype ν] {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} {D : R.CommonData P}

theorem exists_native_sparse_approximations
    (A : D.SparseAnchors) (h₀ : ZMod N) (hh₀ : h₀ ∈ A.shifts)
    (hs : 1 ≤ s) (hp : 0 ≤ p) (hP : 0 ≤ P)
    (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (l : ℕ) (hl : 0 < l)
    (hdenom : ∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator = l)
    (α : Unit →₀ ℕ) (hα : Finsupp.weight (fun _ : Unit => 1) α ≤ s) (hα₀ : α ≠ 0)
    (f : Basis ι ℚ (W.L ⧸ W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2))
    {K : ℕ} (hf : ∀ i j, RationalHeightLE
      (f.repr ((W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2).mkQ (W.model.basis j)) i) K)
    (v : ν → Fin 4 → ι → ℚ)
    (hv : Submodule.span ℚ (Set.range v) =
      D.coordinateSpace ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩ f)
    {JH : ℕ} (hJH : 1 ≤ JH) (hvH : ∀ a k i, RationalHeightLE (v a k i) JH)
    {z : ℝ} (hz : 0 ≤ z) (hfour : (Fintype.card (Σ _ : Fin 4, ι) : ℝ) ≤ z)
    (hcols : (Fintype.card ν : ℝ) ≤ z) (hJHz : (JH : ℝ) ≤ Real.exp z)
    (hlz : ((matrixDenominator (quotientCoordinateMatrix W.model.basis f) * l : ℕ) : ℝ) ≤ Real.exp z)
    (hslow : 2 * (((W.dim : ℝ) + 1) * (K + 1) * Real.exp ((P + 3) ^ 2 + (s : ℝ) * p)) ≤ Real.exp z)
    (hN : Real.exp (separationBudget z) ≤ N) :
    let β := W.nativeCoefficientCoordinates hs c τ hG α f
    let J := D.coordinateSpace ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩ f
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (2 * (z + ((z + 2) ^ 3 + (z + 2) ^ 36))) ∧
      matrixDenominator (quotientCoordinateMatrix W.model.basis f) * l ∣ m ∧
      ∀ h ∈ A.shifts, ∃ e₁₂ q₁₂ e₁₃ q₁₃ : ι → ℝ,
        ‖e₁₂‖ ≤ (Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z)) /
          monomialScale (fun _ : Unit => (N : ℝ)) α ∧
        ‖e₁₃‖ ≤ (Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z)) /
          monomialScale (fun _ : Unit => (N : ℝ)) α ∧
        q₁₂ ∈ realDenominatorGrid m ∧ q₁₃ ∈ realDenominatorGrid m ∧
        β h - β h₀ - e₁₂ - q₁₂ ∈ realRationalCoordinateSpan (fourSparseFirstProjection J {1, 2}) ∧
        β h - β h₀ - e₁₃ - q₁₃ ∈ realRationalCoordinateSpan (fourSparseFirstProjection J {1, 3}) := by
  intro β J
  let M : ℝ := ((W.dim : ℝ) + 1) * (K + 1) * Real.exp ((P + 3) ^ 2 + (s : ℝ) * p)
  have hcorrect (t) (ht : t ∈ D.quadruples) : ∃ E Q : (Σ _ : Fin 4, ι) → ℝ,
      ‖E‖ ≤ M / monomialScale (fun _ : Unit => (N : ℝ)) α ∧
      Q ∈ realDenominatorGrid (matrixDenominator (quotientCoordinateMatrix W.model.basis f) * l) ∧
      rankCoordinateTuple β t - E - Q ∈ realFourCoordinateSpan J := by
    obtain ⟨E, Q, hE, hQ, hres⟩ := D.native_scaled_correction hs hp hP c τ hG l hdenom α hα f hf t ht
    exact ⟨E, Q, by simpa only [M, mul_div_assoc] using hE, hQ, hres⟩
  obtain ⟨m, hm, hmp, hlm, hsolve⟩ := exists_rank_sparse_family A.shifts h₀ hh₀ J v hv hJH
    (Nat.mul_pos (matrixDenominator_pos _) hl) hvH hz hfour hcols hJHz hlz
    (fun _ : Unit => (N : ℝ)) (fun _ => hN)
  refine ⟨m, hm, hmp, hlm, ?_⟩
  exact hsolve α hα₀ β A.anchors12.1 A.anchors12.2 A.anchors13.1 A.anchors13.2 M hslow
    (fun h hh => hcorrect _ (A.relations h hh).1)
    (fun h hh => hcorrect _ (A.relations h hh).2)

end Erdos3.NativeRankRelation.CommonData.SparseAnchors

end

section

namespace Erdos3.NativeRankRelation.CommonData.SparseAnchors

open Module RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {ι κ ν : Type*} [Fintype ι] [Fintype ν] {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} {D : R.CommonData P}

theorem exists_native_dependent_approximations
    (A : D.SparseAnchors) (h₀ : ZMod N) (hh₀ : h₀ ∈ A.shifts)
    (hs : 1 ≤ s) (hp : 0 ≤ p) (hP : 0 ≤ P)
    (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (l : ℕ) (hl : 0 < l)
    (hdenom : ∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator = l)
    (α : Unit →₀ ℕ) (hα : Finsupp.weight (fun _ : Unit => 1) α ≤ s) (hα₀ : α ≠ 0)
    (f : Basis ι ℚ (W.L ⧸ W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2))
    {K : ℕ} (hf : ∀ i j, RationalHeightLE
      (f.repr ((W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2).mkQ (W.model.basis j)) i) K)
    (v : ν → Fin 4 → ι → ℚ)
    (hv : Submodule.span ℚ (Set.range v) =
      D.coordinateSpace ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩ f)
    {JH : ℕ} (hJH : 1 ≤ JH) (hvH : ∀ a k i, RationalHeightLE (v a k i) JH)
    {z : ℝ} (hz : 0 ≤ z) (hfour : (Fintype.card (Σ _ : Fin 4, ι) : ℝ) ≤ z)
    (hcols : (Fintype.card ν : ℝ) ≤ z) (hJHz : (JH : ℝ) ≤ Real.exp z)
    (hlz : ((matrixDenominator (quotientCoordinateMatrix W.model.basis f) * l : ℕ) : ℝ) ≤ Real.exp z)
    (hslow : 2 * (((W.dim : ℝ) + 1) * (K + 1) * Real.exp ((P + 3) ^ 2 + (s : ℝ) * p)) ≤ Real.exp z)
    (hN : Real.exp (separationBudget z) ≤ N)
    (hNdep : Real.exp (separationBudget
      (rankDependentInputBudget z + sparseGeneratorBudget (rankDependentInputBudget z))) ≤ N) :
    let β := W.nativeCoefficientCoordinates hs c τ hG α f
    let J := D.coordinateSpace ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩ f
    let Z := rankDependentInputBudget z
    let Q := Z + sparseGeneratorBudget Z
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (Q + ((Q + 2) ^ 3 + (Q + 2) ^ 36)) ∧
      matrixDenominator (quotientCoordinateMatrix W.model.basis f) * l ∣ m ∧
      ∀ h ∈ A.shifts, ∃ e q : ι → ℝ,
        ‖e‖ ≤ (Real.exp Q + Real.exp ((Q + 2) ^ 3 + (Q + 2) ^ 18 + Q)) /
          monomialScale (fun _ : Unit => (N : ℝ)) α ∧ q ∈ realDenominatorGrid m ∧
        β h - β h₀ - e - q ∈ realRationalCoordinateSpan (fourDependentProjection J) := by
  intro β J Z Q
  obtain ⟨m₀, hm₀, hmp₀, hdiv₀, hpairs⟩ := A.exists_native_sparse_approximations h₀ hh₀
    hs hp hP c τ hG l hl hdenom α hα hα₀ f hf v hv hJH hvH hz hfour hcols hJHz hlz hslow hN
  obtain ⟨hZ, hzZ, h2zZ, hdenZ, hslowZ⟩ := rankDependentInputBudget_bounds hz
  have hZQ : Z ≤ Q := le_add_of_nonneg_right (sparseGeneratorBudget_nonneg hZ)
  have hdim : (Fintype.card ι : ℝ) ≤ z := by
    have hcard : Fintype.card ι ≤ Fintype.card (Σ _ : Fin 4, ι) :=
      Fintype.card_le_of_injective (fun i : ι => (⟨0, i⟩ : Σ _ : Fin 4, ι))
        (fun _ _ h => congrArg (fun j : Σ _ : Fin 4, ι => j.2) h)
    exact (Nat.cast_le.mpr hcard).trans hfour
  have hselected (K : Finset (Fin 4)) : (Fintype.card (Σ _ : K, ι) : ℝ) ≤ Z :=
    ((Nat.cast_le.mpr (card_selected_four_le K)).trans hfour).trans hzZ
  have hdoublecols : (Fintype.card (ν ⊕ ν) : ℝ) ≤ Z := by
    rw [Fintype.card_sum, Nat.cast_add]
    linarith
  obtain ⟨m, hm, hmp, hdiv, hsolve⟩ := exists_dependent_coordinate_corrections J v hv hJH hm₀ hvH
    hZ (hdim.trans hzZ) (hselected _) (hselected _) hdoublecols
    (hJHz.trans (Real.exp_le_exp.mpr hzZ)) (hmp₀.trans (Real.exp_le_exp.mpr hdenZ))
    (fun _ : Unit => (N : ℝ)) (fun _ => hNdep)
  refine ⟨m, hm, hmp, hdiv₀.trans hdiv, ?_⟩
  intro h hh
  obtain ⟨e₁, q₁, e₂, q₂, he₁, he₂, hq₁, hq₂, hres₁, hres₂⟩ := hpairs h hh
  have hscale : 0 < monomialScale (fun _ : Unit => (N : ℝ)) α :=
    monomialScale_pos _ (fun _ => by exact_mod_cast NeZero.pos N) α
  have hcost : 2 * (Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z)) ≤ Real.exp Q :=
    hslowZ.trans (Real.exp_le_exp.mpr hZQ)
  have hsingle : Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z) ≤ Real.exp Q := by
    linarith [Real.exp_pos z, Real.exp_pos ((z + 2) ^ 3 + (z + 2) ^ 18 + z)]
  have hfirst : ‖e₁‖ ≤ Real.exp Q / monomialScale (fun _ : Unit => (N : ℝ)) α :=
    he₁.trans (div_le_div_of_nonneg_right hsingle hscale.le)
  have hdiff : ‖e₂ - e₁‖ ≤ Real.exp Q / monomialScale (fun _ : Unit => (N : ℝ)) α := by
    calc
      ‖e₂ - e₁‖ ≤ ‖e₂‖ + ‖e₁‖ := norm_sub_le _ _
      _ ≤ (Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z)) /
            monomialScale (fun _ : Unit => (N : ℝ)) α +
          (Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z)) /
            monomialScale (fun _ : Unit => (N : ℝ)) α := add_le_add he₂ he₁
      _ = (2 * (Real.exp z + Real.exp ((z + 2) ^ 3 + (z + 2) ^ 18 + z))) /
          monomialScale (fun _ : Unit => (N : ℝ)) α := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hcost hscale.le
  exact hsolve α hα₀ (β h - β h₀) e₁ e₂ q₁ q₂ hres₁ hres₂ hfirst hdiff hq₁ hq₂

end Erdos3.NativeRankRelation.CommonData.SparseAnchors

end

section

namespace Erdos3.NativeRankRelation.CommonData.SparseAnchors

open Module RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {κ : Type*} {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} {D : R.CommonData P}

theorem exists_bounded_native_dependent_approximations
    (A : D.SparseAnchors) (h₀ : ZMod N) (hh₀ : h₀ ∈ A.shifts)
    (hs : 1 ≤ s) (hp : 0 ≤ p) (hP : 0 ≤ P) (hbP : b ≤ P) (hpP : p ≤ P)
    (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (l : ℕ) (hl : 0 < l) (hlP : (l : ℝ) ≤ Real.exp P)
    (hdenom : ∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator = l)
    (α : Unit →₀ ℕ) (hα : Finsupp.weight (fun _ : Unit => 1) α ≤ s) (hα₀ : α ≠ 0)
    (hN : Real.exp (nativeCoordinateSeparationBudget s P) ≤ N) :
    ∃ m : ℕ, m ≤ W.dim ∧
      ∃ f : Basis (Fin m) ℚ (W.L ⧸ W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2),
        (∀ i j, rationalLogHeight
          (f.repr ((W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2).mkQ (W.model.basis j)) i) ≤
          (P + 3) ^ 7) ∧
        ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp (nativeDependentDenominatorBudget s P) ∧ l ∣ n ∧
          ∀ h ∈ A.shifts, ∃ e q : Fin m → ℝ,
            ‖e‖ ≤ Real.exp (nativeDependentSlowBudget s P) / monomialScale (fun _ : Unit => (N : ℝ)) α ∧
            q ∈ realDenominatorGrid n ∧
            W.nativeCoefficientCoordinates hs c τ hG α f h -
                W.nativeCoefficientCoordinates hs c τ hG α f h₀ - e - q ∈
              realRationalCoordinateSpan (fourDependentProjection
                (D.coordinateSpace ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩ f)) := by
  have heval : α () ≠ 0 := by
    intro hzero
    apply hα₀
    apply Finsupp.ext
    intro u
    cases u
    exact hzero
  let d : Fin (s + 1) := ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩
  have hd : 1 ≤ d.val := Finsupp.le_weight_of_ne_zero' (fun _ : Unit => 1) heval
  obtain ⟨m, hm, f, hf, v, hv, hvH⟩ := D.exists_bounded_coordinate_generators hP hbP d hd
  let K := ⌈Real.exp ((P + 3) ^ 7)⌉₊
  let JH := ⌈Real.exp (horizontalCoordinateBudget P)⌉₊
  let z := nativeCoordinateInputBudget s P
  have hdim : (W.dim : ℝ) ≤ P := W.complexity.1.1.trans hbP
  have hK : (K : ℝ) ≤ Real.exp ((P + 3) ^ 7 + 1) := ceil_exp_le_exp_add_one (by positivity)
  obtain ⟨_, h4PU, _, _, hGU, _⟩ := nativeCoordinateBaseBudget_bounds s hP
  have hUz := (nativeCoordinateInputBudget_bounds s hP).1
  have hcount (a : ℕ) (ha : a ≤ W.dim) : (Fintype.card (Σ _ : Fin 4, Fin a) : ℝ) ≤ z := by
    have haP : (a : ℝ) ≤ P := (Nat.cast_le.mpr ha).trans hdim
    have h4 : 4 * (a : ℝ) ≤ z :=
      (mul_le_mul_of_nonneg_left haP (by norm_num : (0 : ℝ) ≤ 4)).trans (h4PU.trans hUz)
    simpa [Fintype.card_sigma] using h4
  have hJHz : (JH : ℝ) ≤ Real.exp z :=
    (ceil_exp_le_exp_add_one (horizontalCoordinateBudget_nonneg hP)).trans
      (Real.exp_le_exp.mpr (hGU.trans hUz))
  have hden : ((matrixDenominator (quotientCoordinateMatrix W.model.basis f) * l : ℕ) : ℝ) ≤
      Real.exp z := nativeCoordinate_denominator_bound s hP _ l hlP
        (by simpa only [Fintype.card_fin] using (Nat.cast_le.mpr hm).trans hdim)
        (by simpa only [Fintype.card_fin] using hdim) hf
  obtain ⟨hN₁, hN₂⟩ := nativeCoordinateSeparationBudget_cutoffs s hP hN
  obtain ⟨n, hn, hnp, hln, hsolve⟩ := A.exists_native_dependent_approximations h₀ hh₀ hs hp hP
    c τ hG l hl hdenom α hα hα₀ f (fun i j => rationalHeightLE_ceil_exp (hf i j))
    v hv (one_le_ceil_exp _) (fun a k i => rationalHeightLE_ceil_exp (hvH a k i))
    (nativeCoordinateInputBudget_nonneg s hP) (hcount m hm)
    (by simpa only [Fintype.card_fin] using hcount W.dim le_rfl) hJHz hden
    (nativeCoordinate_slow_bound s hP hpP W.dim K hdim hK) hN₁ hN₂
  refine ⟨m, hm, f, hf, n, hn, ?_, (dvd_mul_left l _).trans hln, ?_⟩
  · simpa only [nativeDependentDenominatorBudget, nativeDependentBudget, add_assoc] using hnp
  · intro h hh
    obtain ⟨e, q, he, hq, hres⟩ := hsolve h hh
    refine ⟨e, q, ?_, hq, hres⟩
    have hscale : 0 < monomialScale (fun _ : Unit => (N : ℝ)) α :=
      monomialScale_pos _ (fun _ => by exact_mod_cast NeZero.pos N) α
    exact he.trans (div_le_div_of_nonneg_right (nativeDependentSlowBudget_bound s hP) hscale.le)

end Erdos3.NativeRankRelation.CommonData.SparseAnchors

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BinaryLowerRankFamily
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

structure NativeUnitRankFamily {σ : Type*} (w : σ → ℕ) (s r : ℕ)
    (τ I : Type*) [Fintype I] (p : ℝ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L s dim
  rank : model.DegreeRankStructure r
  complexity : rank.ComplexityLE p
  test : I → model.Niltest w
  test_norm : ∀ i, (test i).normBound = 1
  test_complexity : ∀ i, (test i).ComplexityLE p
  unit : ∀ x, ∑ i, ‖(test i).observable x‖ ^ 2 = 1
  orbit : τ → model.filtration.realification.PolynomialOrbit w
  normalized : ∀ t, model.filtration.realification.polynomialOrbitEval w 0 (orbit t) = 1

attribute [local instance] NativeUnitRankFamily.lie NativeUnitRankFamily.algebra
  NativeUnitRankFamily.topology NativeUnitRankFamily.topologicalAdd
  NativeUnitRankFamily.continuousSMul NativeUnitRankFamily.hausdorff

namespace NativeUnitRankFamily

variable {σ τ I : Type*} [Fintype I] {w : σ → ℕ} {s r : ℕ} {p q : ℝ}
  (F : NativeUnitRankFamily w s r τ I p)

noncomputable def eval (t : τ) (i : I) (x : σ → ℤ) : ℂ :=
  (F.test i).observable (QuotientGroup.mk
    (F.model.filtration.realification.polynomialOrbitEval w x (F.orbit t)))

theorem unit_eval (t : τ) (x : σ → ℤ) : ∑ i, ‖F.eval t i x‖ ^ 2 = 1 :=
  F.unit _

theorem norm_eval (t : τ) (i : I) (x : σ → ℤ) : ‖F.eval t i x‖ ≤ 1 := by
  have h := (F.test i).norm_le (QuotientGroup.mk
    (F.model.filtration.realification.polynomialOrbitEval w x (F.orbit t)))
  rw [F.test_norm] at h
  exact h

noncomputable def mono (hpq : p ≤ q) : NativeUnitRankFamily w s r τ I q :=
  { F with
    complexity := F.complexity.mono F.rank hpq
    test_complexity := fun i => (F.test_complexity i).mono hpq }

@[simp] theorem mono_eval (hpq : p ≤ q) (t : τ) (i : I) (x : σ → ℤ) :
    (F.mono hpq).eval t i x = F.eval t i x := rfl

end NativeUnitRankFamily

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open scoped TensorProduct

variable {L I : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I] {s r d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} (T : D.DegreeRankStructure r) {p : ℝ}
  (V : D.UnitVerticalObservable (T.realSubgroup s r) I p)

theorem rank_invariant_of_frequency_zero
    (hzero : ∀ x ∈ T.filtration.layer s r, V.frequency x = 0)
    (z : D.RealGroup) (hz : z ∈ T.realSubgroup s r) (i : I) (x : D.Space) :
    V.observable i (z • x) = V.observable i x := by
  have hle : T.filtration.layer s r ≤ V.frequency.ker := hzero
  have hr : realifyFunctional V.frequency z.coord = 0 :=
    (mem_realified_frequency_kernel_iff V.frequency z.coord).mp
      (Submodule.baseChange_mono ℝ hle hz)
  rw [V.vertical i z hz x, hr, AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal BigOperators

section Coordinates

variable {L I σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {T : Subgroup D.RealGroup} {p : ℝ}
  (V : D.UnitVerticalObservable T I p)

noncomputable def coordinateNiltest {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) (i : I) : D.Niltest w where
  orbit := g
  observable := V.observable i
  normBound := 1
  lipBound := V.lipBound
  norm_le := V.norm i
  lipschitz := V.lipschitz i

theorem coordinateNiltest_complexity {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) (i : I)
    (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    (V.coordinateNiltest g i).ComplexityLE (p + 4) := by
  refine ⟨hD.mono D (by linarith), ?_⟩
  change Real.log (2 + (1 : ℝ) + (V.lipBound : ℝ)) ≤ p + 4
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    _ ≤ 4 * Real.exp p := by nlinarith [V.lip_bound, Real.one_le_exp hp]
    _ ≤ Real.exp 4 * Real.exp p := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (4 : ℝ)]) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, add_comm]

end Coordinates

theorem exists_lower_rank_family (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L I σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {r d : ℕ} (D : RationalFilteredNilmanifold L s d) (R : D.DegreeRankStructure (r + 1))
      {p : ℝ} (V : D.UnitVerticalObservable (R.realSubgroup s (r + 1)) I p)
      {w : σ → ℕ} (g : D.filtration.realification.PolynomialOrbit w),
      0 ≤ p → R.ComplexityLE p →
      (∀ x ∈ R.filtration.layer s (r + 1), V.frequency x = 0) →
      ∃ n : ℕ, n ≤ d ∧
        ∃ Q : RationalFilteredNilmanifold (L ⧸ R.filtration.layerIdeal s (r + 1)) s n,
          ∃ U : Q.DegreeRankStructure r,
            ∃ hQF : Q.filtration = D.filtration.quotientLie
                (R.filtration.layerIdeal s (r + 1)) R.terminal_le_topRankIdeal,
              U.filtration = R.filtration.quotientRank r (Nat.le_of_succ_le R.filtration.rank_le_degree) ∧
              Q.lattice = D.lattice.map (D.filtration.quotientStepHom
                (R.filtration.layerIdeal s (r + 1)) R.terminal_le_topRankIdeal) ∧
              U.ComplexityLE ((p + C) ^ C) ∧
              (letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))
               letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1))) :=
                 IsModuleTopology.isTopologicalAddGroup ℝ _
               letI := realification_moduleTopology_t2 Q.basis
               ∃ S : I → Q.Niltest w,
                 (∀ i, (S i).orbit = R.rankQuotientOrbit Q hQF g) ∧
                 (∀ i, (S i).normBound = 1) ∧
                 (∀ i, (S i).ComplexityLE ((p + C) ^ C)) ∧
                 (∀ y : Q.Space, ∑ i, ‖(S i).observable y‖ ^ 2 = 1) ∧
                 (∀ i x, (S i).observable (QuotientGroup.mk
                   (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                     (hM := Q.filtration.lowerCentralSeries_eq_bot)
                     (lieQuotientMap (R.filtration.layerIdeal s (r + 1))) x)) =
                   V.observable i (QuotientGroup.mk x)) ∧
                 ∀ i x, (S i).eval x = V.observable i
                   (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g))) := by
  obtain ⟨a, _, hdescent⟩ := DegreeRankStructure.exists_rankInvariant_niltest_budget s
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + 7) ^ 11
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((P + Polynomial.C a) ^ a + P)
  refine ⟨C, hC, ?_⟩
  intro L I σ _ _ _ _ _ _ _ r d D R p V w g hp hR hzero
  let q := (p + 7) ^ 11
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hp4q : p + 4 ≤ q := by
    apply (show p + 4 ≤ p + 7 by linarith).trans
    exact (pow_one (p + 7)).symm.le.trans
      (pow_le_pow_right₀ (by linarith) (by decide : 1 ≤ 11))
  have hbudget' : (q + a) ^ a + q ≤ (p + C) ^ C := by
    simpa [q, P, X, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ (q + a) ^ a)).trans hbudget'
  have haC : (q + a) ^ a ≤ (p + C) ^ C := (le_add_of_nonneg_right hq).trans hbudget'
  obtain ⟨n, hn, Q, U, hU, hQF, hQL, hUc, he⟩ := R.exists_controlled_lower_rank_quotient hp hR
  have h11 : (p + 3) ^ 11 ≤ q := pow_le_pow_left₀ (by positivity) (by linarith) 11
  have h5 : (p + 3) ^ 5 ≤ q :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ p + 3) (by decide : 5 ≤ 11)).trans h11
  have hUq : U.ComplexityLE q := hUc.mono U h11
  refine ⟨n, hn, Q, U, hQF, hU, hQL, hUq.mono U hqC, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q.basis
  have htests := fun i => hdescent R Q hQF hQL (V.coordinateNiltest g i) q hq
    ((V.coordinateNiltest_complexity g i hp hR.1).mono hp4q) hUq.1
    (fun i j => (he j i).trans h5)
    (fun z hz x => V.rank_invariant_of_frequency_zero R hzero z hz i x)
  choose S hSo hSn hSc hSp hSe using htests
  refine ⟨S, hSo, hSn, (fun i => (hSc i).mono haC), ?_, hSp, hSe⟩
  intro y
  induction y using Quotient.inductionOn with
  | h y =>
    obtain ⟨x, hx⟩ := D.filtration.realQuotientStepHom_surjective
      (R.filtration.layerIdeal s (r + 1)) R.terminal_le_topRankIdeal y
    have heq : realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot)
        (lieQuotientMap (R.filtration.layerIdeal s (r + 1))) x = y := hx
    rw [← heq]
    simpa only [hSp, coordinateNiltest] using V.unit (QuotientGroup.mk x)

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators

def HasLowerRankUnitFamily {L I σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I]
    {s r d : ℕ} (D : RationalFilteredNilmanifold L s d) (R : D.DegreeRankStructure (r + 1))
    (v : I → D.Space → ℂ) {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) (p : ℝ) : Prop :=
  ∃ n : ℕ, n ≤ d ∧
    ∃ Q : RationalFilteredNilmanifold (L ⧸ R.filtration.layerIdeal s (r + 1)) s n,
      ∃ U : Q.DegreeRankStructure r, U.ComplexityLE p ∧
        (letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))
         letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1))) :=
           IsModuleTopology.isTopologicalAddGroup ℝ _
         letI := realification_moduleTopology_t2 Q.basis
         ∃ a : Q.filtration.realification.PolynomialOrbit w,
           ∃ K : I → Q.Niltest w,
             (∀ i, (K i).orbit = a) ∧ (∀ i, (K i).normBound = 1) ∧
             (∀ i, (K i).ComplexityLE p) ∧
             (∀ y : Q.Space, ∑ i, ‖(K i).observable y‖ ^ 2 = 1) ∧
             ∀ i x, (K i).eval x = v i
               (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g)))

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

universe u v t

theorem uniform_lower_rank_family {L : Type u} {I : Type v} {σ : Type t}
    [LieRing L] [LieAlgebra ℚ L] [Fintype I]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s r d : ℕ} (D : RationalFilteredNilmanifold L s d)
    (R : D.DegreeRankStructure (r + 1)) {p : ℝ}
    (V : D.UnitVerticalObservable (R.realSubgroup s (r + 1)) I p)
    (w : σ → ℕ) (hp : 0 ≤ p) (hR : R.ComplexityLE p)
    (hzero : ∀ x ∈ R.filtration.layer s (r + 1), V.frequency x = 0) :
    let C := (exists_lower_rank_family.{u, v, t} s).choose
    ∃ n : ℕ, n ≤ d ∧
      ∃ Q : RationalFilteredNilmanifold (L ⧸ R.filtration.layerIdeal s (r + 1)) s n,
        ∃ U : Q.DegreeRankStructure r,
          ∃ hQF : Q.filtration = D.filtration.quotientLie
              (R.filtration.layerIdeal s (r + 1)) R.terminal_le_topRankIdeal,
            U.filtration = R.filtration.quotientRank r
              (Nat.le_of_succ_le R.filtration.rank_le_degree) ∧
            Q.lattice = D.lattice.map (D.filtration.quotientStepHom
              (R.filtration.layerIdeal s (r + 1)) R.terminal_le_topRankIdeal) ∧
            U.ComplexityLE ((p + C) ^ C) ∧
            (letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))
             letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1))) :=
               IsModuleTopology.isTopologicalAddGroup ℝ _
             letI := realification_moduleTopology_t2 Q.basis
             ∃ S : I → Q.Niltest w,
               (∀ i, (S i).normBound = 1) ∧
               (∀ i, (S i).ComplexityLE ((p + C) ^ C)) ∧
               (∀ y : Q.Space, ∑ i, ‖(S i).observable y‖ ^ 2 = 1) ∧
               (∀ i x, (S i).observable (QuotientGroup.mk
                 (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                   (hM := Q.filtration.lowerCentralSeries_eq_bot)
                   (lieQuotientMap (R.filtration.layerIdeal s (r + 1))) x)) =
                 V.observable i (QuotientGroup.mk x)) ∧
               ∀ (g : D.filtration.realification.PolynomialOrbit w) i x,
                 ((S i).withOrbit (R.rankQuotientOrbit Q hQF g)).eval x =
                   V.observable i
                     (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g))) := by
  dsimp only
  obtain ⟨n, hn, Q, U, hQF, hUF, hQL, hUc, hS⟩ :=
    (exists_lower_rank_family.{u, v, t} s).choose_spec.2 D R V
      (1 : D.filtration.realification.PolynomialOrbit w) hp hR hzero
  refine ⟨n, hn, Q, U, hQF, hUF, hQL, hUc, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q.basis
  obtain ⟨S, _, hSn, hSc, hSu, hSp, _⟩ := hS
  refine ⟨S, hSn, hSc, hSu, hSp, ?_⟩
  intro g i x
  rw [Niltest.withOrbit_eval, R.rankQuotientOrbit_eval Q hQF]
  exact hSp i _

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators

def HasUniformLowerRankUnitFamily {L I σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I]
    {s r d : ℕ} (D : RationalFilteredNilmanifold L s d) (R : D.DegreeRankStructure (r + 1))
    (v : I → D.Space → ℂ) (w : σ → ℕ) (p : ℝ) : Prop :=
  ∃ n : ℕ, n ≤ d ∧
    ∃ Q : RationalFilteredNilmanifold (L ⧸ R.filtration.layerIdeal s (r + 1)) s n,
      ∃ U : Q.DegreeRankStructure r, U.ComplexityLE p ∧
        (letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))
         letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1))) :=
           IsModuleTopology.isTopologicalAddGroup ℝ _
         letI := realification_moduleTopology_t2 Q.basis
         ∃ K : I → Q.Niltest w,
           (∀ i, (K i).normBound = 1) ∧ (∀ i, (K i).ComplexityLE p) ∧
           (∀ y : Q.Space, ∑ i, ‖(K i).observable y‖ ^ 2 = 1) ∧
           ∃ a : D.filtration.realification.PolynomialOrbit w →
               Q.filtration.realification.PolynomialOrbit w,
             (∀ g, D.filtration.realification.polynomialOrbitEval w 0 g = 1 →
               Q.filtration.realification.polynomialOrbitEval w 0 (a g) = 1) ∧
             ∀ g i x, ((K i).withOrbit (a g)).eval x = v i
               (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g)))

theorem HasUniformLowerRankUnitFamily.atOrbit {L I σ : Type*}
    [LieRing L] [LieAlgebra ℚ L] [Fintype I] {s r d : ℕ}
    {D : RationalFilteredNilmanifold L s d} {R : D.DegreeRankStructure (r + 1)}
    {v : I → D.Space → ℂ} {w : σ → ℕ} {p : ℝ}
    (h : D.HasUniformLowerRankUnitFamily R v w p)
    (g : D.filtration.realification.PolynomialOrbit w) :
    D.HasLowerRankUnitFamily R v g p := by
  obtain ⟨n, hn, Q, U, hUc, hK⟩ := h
  refine ⟨n, hn, Q, U, hUc, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q.basis
  obtain ⟨K, hKn, hKc, hKu, a, _, hKe⟩ := hK
  exact ⟨a g, (fun i => (K i).withOrbit (a g)), (fun _ => rfl), hKn,
    (fun i => ((K i).withOrbit_complexity (a g) p).mpr (hKc i)), hKu, hKe g⟩

universe u v t

theorem UnitVerticalObservable.hasUniformLowerRankUnitFamily
    {L : Type u} {I : Type v} {σ : Type t}
    [LieRing L] [LieAlgebra ℚ L] [Fintype I]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s r d : ℕ} (D : RationalFilteredNilmanifold L s d)
    (R : D.DegreeRankStructure (r + 1)) {p : ℝ}
    (V : D.UnitVerticalObservable (R.realSubgroup s (r + 1)) I p)
    (w : σ → ℕ) (hp : 0 ≤ p) (hR : R.ComplexityLE p)
    (hzero : ∀ x ∈ R.filtration.layer s (r + 1), V.frequency x = 0) :
    let C := (UnitVerticalObservable.exists_lower_rank_family.{u, v, t} s).choose
    D.HasUniformLowerRankUnitFamily R V.observable w ((p + C) ^ C) := by
  obtain ⟨n, hn, Q, U, hQF, _, _, hUc, hK⟩ :=
    UnitVerticalObservable.uniform_lower_rank_family D R V w hp hR hzero
  refine ⟨n, hn, Q, U, hUc, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q.basis
  obtain ⟨K, hKn, hKc, hKu, _, hKe⟩ := hK
  refine ⟨K, hKn, hKc, hKu, R.rankQuotientOrbit Q hQF, ?_, hKe⟩
  intro g hg
  rw [R.rankQuotientOrbit_eval Q hQF, hg]
  exact map_one _

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators

def HasLowerRankOrbitFamily {L I σ τ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I]
    {s r d : ℕ} (D : RationalFilteredNilmanifold L s d) (R : D.DegreeRankStructure (r + 1))
    (w : σ → ℕ) (f : τ → I → (σ → ℤ) → ℂ) (p : ℝ) : Prop :=
  ∃ n : ℕ, n ≤ d ∧
    ∃ Q : RationalFilteredNilmanifold (L ⧸ R.filtration.layerIdeal s (r + 1)) s n,
      ∃ U : Q.DegreeRankStructure r, U.ComplexityLE p ∧
        (letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))
         letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1))) :=
           IsModuleTopology.isTopologicalAddGroup ℝ _
         letI := realification_moduleTopology_t2 Q.basis
         ∃ K : I → Q.Niltest w,
           (∀ i, (K i).normBound = 1) ∧ (∀ i, (K i).ComplexityLE p) ∧
           (∀ y : Q.Space, ∑ i, ‖(K i).observable y‖ ^ 2 = 1) ∧
           ∃ a : τ → Q.filtration.realification.PolynomialOrbit w,
             (∀ t, Q.filtration.realification.polynomialOrbitEval w 0 (a t) = 1) ∧
             ∀ t i x, ((K i).withOrbit (a t)).eval x = f t i x)

theorem HasUniformLowerRankUnitFamily.realizeFamily {L I σ τ : Type*}
    [LieRing L] [LieAlgebra ℚ L] [Fintype I] {s r d : ℕ}
    {D : RationalFilteredNilmanifold L s d} {R : D.DegreeRankStructure (r + 1)}
    {v : I → D.Space → ℂ} {w : σ → ℕ} {p : ℝ}
    (h : D.HasUniformLowerRankUnitFamily R v w p)
    (f : τ → I → (σ → ℤ) → ℂ)
    (hf : ∀ t, ∃ g : D.filtration.realification.PolynomialOrbit w,
      D.filtration.realification.polynomialOrbitEval w 0 g = 1 ∧
      ∀ i x, v i (QuotientGroup.mk
        (D.filtration.realification.polynomialOrbitEval w x g)) = f t i x) :
    D.HasLowerRankOrbitFamily R w f p := by
  classical
  choose b hb0 hb using hf
  obtain ⟨n, hn, Q, U, hUc, hK⟩ := h
  refine ⟨n, hn, Q, U, hUc, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q.basis
  obtain ⟨K, hKn, hKc, hKu, a, ha0, hKe⟩ := hK
  exact ⟨K, hKn, hKc, hKu, (fun t => a (b t)),
    (fun t => ha0 (b t) (hb0 t)),
    fun t i x => (hKe (b t) i x).trans (hb t i x)⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct BigOperators

theorem HasLowerRankOrbitFamily.mono {L I σ τ : Type*}
    [LieRing L] [LieAlgebra ℚ L] [Fintype I] {s r d : ℕ}
    {D : RationalFilteredNilmanifold L s d} {R : D.DegreeRankStructure (r + 1)}
    {w : σ → ℕ} {f : τ → I → (σ → ℤ) → ℂ} {p q : ℝ}
    (h : D.HasLowerRankOrbitFamily R w f p) (hpq : p ≤ q) :
    D.HasLowerRankOrbitFamily R w f q := by
  obtain ⟨n, hn, Q, U, hUc, hK⟩ := h
  refine ⟨n, hn, Q, U, hUc.mono U hpq, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q.basis
  obtain ⟨K, hKn, hKc, hKu, a, ha0, hKe⟩ := hK
  exact ⟨K, hKn, (fun i => (hKc i).mono hpq), hKu, a, ha0, hKe⟩

theorem exists_lower_rank_product_family {ι σ τ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {I : ι → Type*} [∀ i, Fintype (I i)]
    {s r : ℕ} {d : ι → ℕ}
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    (R : ∀ i, (D i).DegreeRankStructure (r + 1))
    (w : σ → ℕ) (f : ∀ i, τ → I i → (σ → ℤ) → ℂ) {p : ℝ}
    (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (h : ∀ i, (D i).HasLowerRankOrbitFamily (R i) w (f i) p) :
    ∃ n : ι → ℕ, (∀ i, n i ≤ d i) ∧
      ∃ Q : ∀ i, RationalFilteredNilmanifold (L i ⧸ (R i).filtration.layerIdeal s (r + 1)) s (n i),
        ∃ U : ∀ i, (Q i).DegreeRankStructure r,
          (piRank Q U).ComplexityLE (productNiltestBudget p) ∧
          (letI : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] (L i ⧸ (R i).filtration.layerIdeal s (r + 1))) :=
             fun _ => moduleTopology ℝ _
           letI : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (L i ⧸ (R i).filtration.layerIdeal s (r + 1))) :=
             fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
           letI : ∀ i, T2Space (ℝ ⊗[ℚ] (L i ⧸ (R i).filtration.layerIdeal s (r + 1))) :=
             fun i => realification_moduleTopology_t2 (Q i).basis
           letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i ⧸ (R i).filtration.layerIdeal s (r + 1)))
           letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i ⧸ (R i).filtration.layerIdeal s (r + 1))) :=
             IsModuleTopology.isTopologicalAddGroup ℝ _
           letI := realification_moduleTopology_t2 (pi Q).basis
           ∃ K : (∀ i, I i) → (pi Q).Niltest w,
             (∀ j, (K j).normBound = 1) ∧
             (∀ j, (K j).ComplexityLE (productNiltestBudget p)) ∧
             (∀ x, ∑ j, ‖(K j).observable x‖ ^ 2 = 1) ∧
             ∃ a : τ → (pi Q).filtration.realification.PolynomialOrbit w,
               (∀ t, (pi Q).filtration.realification.polynomialOrbitEval w 0 (a t) = 1) ∧
               ∀ t j x, ((K j).withOrbit (a t)).eval x = ∏ i, f i t (j i) x) := by
  classical
  choose n hn Q U hUc hK using h
  refine ⟨n, hn, Q, U,
    (piRank_complexity Q U hp hι hUc).mono _ (productNiltestBudget_geometry hp), ?_⟩
  let : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] (L i ⧸ (R i).filtration.layerIdeal s (r + 1))) :=
    fun _ => moduleTopology ℝ _
  let : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (L i ⧸ (R i).filtration.layerIdeal s (r + 1))) :=
    fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ∀ i, T2Space (ℝ ⊗[ℚ] (L i ⧸ (R i).filtration.layerIdeal s (r + 1))) :=
    fun i => realification_moduleTopology_t2 (Q i).basis
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i ⧸ (R i).filtration.layerIdeal s (r + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i ⧸ (R i).filtration.layerIdeal s (r + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 (pi Q).basis
  choose K hKn hKc hKu a ha0 hKe using hK
  obtain ⟨_, V, hVn, hVc, hVu, hVa, hVe⟩ := exists_normalized_product_unit_family Q K U hp hι hUc
    (fun i j => (hKn i j).le) hKc hKu (fun t i => a i t) (fun t i => ha0 i t)
  refine ⟨V, hVn, hVc, hVu,
    (fun t => NilpotentLieFiltration.piRealOrbit (fun i => (Q i).filtration) (fun i => a i t)),
    hVa, ?_⟩
  intro t j x
  rw [hVe]
  exact Finset.prod_congr rfl (fun i _ => hKe i t (j i) x)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct BigOperators

theorem exists_binary_lower_rank_unit_family
    {σ τ : Type*} {I J L₀ L₁ : Type} [Fintype I] [Fintype J]
    [LieRing L₀] [LieAlgebra ℚ L₀] [LieRing L₁] [LieAlgebra ℚ L₁]
    {s r d₀ d₁ : ℕ} (D₀ : RationalFilteredNilmanifold L₀ s d₀)
    (D₁ : RationalFilteredNilmanifold L₁ s d₁)
    (R₀ : D₀.DegreeRankStructure (r + 1)) (R₁ : D₁.DegreeRankStructure (r + 1))
    (w : σ → ℕ) (f₀ : τ → I → (σ → ℤ) → ℂ) (f₁ : τ → J → (σ → ℤ) → ℂ)
    {p : ℝ} (hp : 2 ≤ p)
    (h₀ : D₀.HasLowerRankOrbitFamily R₀ w f₀ p)
    (h₁ : D₁.HasLowerRankOrbitFamily R₁ w f₁ p) :
    ∃ F : NativeUnitRankFamily w s r τ (I × J) (productNiltestBudget p),
      F.dim ≤ d₀ + d₁ ∧ ∀ t ij x, F.eval t ij x = f₀ t ij.1 x * f₁ t ij.2 x := by
  classical
  let D := optionFactors D₀ (fun _ : Unit => D₁)
  let R : ∀ i : Option Unit, (D i).DegreeRankStructure (r + 1)
    | none => R₀
    | some _ => R₁
  let K : Option Unit → Type
    | none => I
    | some _ => J
  let : ∀ i, Fintype (K i) := fun i => match i with
    | none => inferInstanceAs (Fintype I)
    | some _ => inferInstanceAs (Fintype J)
  let f : ∀ i, τ → K i → (σ → ℤ) → ℂ
    | none => f₀
    | some _ => f₁
  have h : ∀ i, (D i).HasLowerRankOrbitFamily (R i) w (f i) p := fun i => by
    match i with
    | none => exact h₀
    | some _ => exact h₁
  obtain ⟨n, hn, Q, U, hU, hfamily⟩ := exists_lower_rank_product_family D R w f
    (by linarith) (by simpa using hp) h
  let L (i : Option Unit) :=
    optionLieSpace L₀ (fun _ : Unit => L₁) i ⧸ (R i).filtration.layerIdeal s (r + 1)
  let : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i) := fun _ => moduleTopology ℝ _
  let : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i) :=
    fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ∀ i, T2Space (ℝ ⊗[ℚ] L i) := fun i => realification_moduleTopology_t2 (Q i).basis
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 (pi Q).basis
  obtain ⟨V, hVn, hVc, hVu, a, ha, he⟩ := hfamily
  let e : (∀ i, K i) ≃ I × J := {
    toFun := fun k => (k none, k (some ()))
    invFun := fun ij i => match i with
      | none => ij.1
      | some _ => ij.2
    left_inv := by
      intro k
      funext i
      rcases i with _ | ⟨⟩ <;> rfl
    right_inv := fun _ => rfl
  }
  let F : NativeUnitRankFamily w s r τ (I × J) (productNiltestBudget p) := {
    L := ∀ i, L i
    dim := Fintype.card (Σ i : Option Unit, Fin (n i))
    model := pi Q
    rank := piRank Q U
    complexity := hU
    test := fun ij => V (e.symm ij)
    test_norm := fun ij => hVn (e.symm ij)
    test_complexity := fun ij => hVc (e.symm ij)
    unit := fun x => (e.symm.sum_comp (fun k => ‖(V k).observable x‖ ^ 2)).trans (hVu x)
    orbit := a
    normalized := ha
  }
  refine ⟨F, ?_, ?_⟩
  · change Fintype.card (Σ i : Option Unit, Fin (n i)) ≤ d₀ + d₁
    simp only [Fintype.card_sigma, Fintype.card_fin]
    rw [Fintype.sum_option, Fintype.sum_unique]
    exact Nat.add_le_add (hn none) (hn (some ()))
  · intro t ij x
    have hprod := he t (e.symm ij) x
    rw [Fintype.prod_option, Fintype.prod_unique] at hprod
    exact hprod

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CommonRealDependentProjection
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open Module RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {κ : Type*} [Fintype κ] {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (d : Fin (s + 1)) (f : Basis κ ℚ (W.L ⧸ W.rank.filtration.layer d.val 2))

theorem coordinateSpace_first :
    fourFirstProjection (D.coordinateSpace d f) =
      (fourFirstProjection (D.horizontal d)).map (W.rank.filtration.higherHorizontalCoordinates d.val f) :=
  fourFirstProjection_map (W.rank.filtration.higherHorizontalCoordinates d.val f) (D.horizontal d)

theorem coordinateSpace_sparse (S : Finset (Fin 4)) :
    fourSparseFirstProjection (D.coordinateSpace d f) S =
      (fourSparseFirstProjection (D.horizontal d) S).map
        (W.rank.filtration.higherHorizontalCoordinates d.val f) :=
  fourSparseFirstProjection_map (W.rank.filtration.higherHorizontalCoordinates d.val f)
    (W.rank.filtration.higherHorizontalCoordinates_injective d.val f) (D.horizontal d) S

theorem coordinateSpace_dependent :
    fourDependentProjection (D.coordinateSpace d f) =
      (fourDependentProjection (D.horizontal d)).map
        (W.rank.filtration.higherHorizontalCoordinates d.val f) :=
  fourDependentProjection_map (W.rank.filtration.higherHorizontalCoordinates d.val f)
    (W.rank.filtration.higherHorizontalCoordinates_injective d.val f) (D.horizontal d)

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

namespace NativeDegreeRankFamily

theorem nativeCoefficientCoordinates_eq_real
    {ι κ : Type*} [Fintype ι] {s r N : ℕ} [NeZero N] {b : ℝ}
    (W : NativeDegreeRankFamily s r (ZMod N) b) (hs : 1 ≤ s)
    (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (α : Unit →₀ ℕ)
    (f : Basis ι ℚ (W.L ⧸ W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2))
    (h : ZMod N) :
    W.nativeCoefficientCoordinates hs c τ hG α f h =
      W.rank.filtration.realHigherHorizontalCoordinates (Finsupp.weight (fun _ : Unit => 1) α) f
        (W.horizontalCoefficient hs c τ hG α h) := by
  funext i
  exact (W.rank.filtration.realHigherHorizontalCoordinates_component
    (Finsupp.weight (fun _ : Unit => 1) α) f (W.horizontalCoefficient hs c τ hG α h) i).symm

end NativeDegreeRankFamily

namespace NativeRankRelation.CommonData

variable {ι κ : Type*} [Fintype ι] {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}

theorem real_dependent_coordinateSpace_eq (D : R.CommonData P) (d : Fin (s + 1))
    (f : Basis ι ℚ (W.L ⧸ W.rank.filtration.layer d.val 2)) :
    realRationalCoordinateSpan (fourDependentProjection (D.coordinateSpace d f)) =
      ((fourDependentProjection (D.horizontal d)).baseChange ℝ).map
        (W.rank.filtration.realHigherHorizontalCoordinates d.val f) := by
  rw [D.coordinateSpace_dependent]
  exact (W.rank.filtration.realHigherHorizontalCoordinates_image d.val f
    (fourDependentProjection (D.horizontal d))).symm

theorem exists_real_dependent_remainder (D : R.CommonData P) (d : Fin (s + 1))
    (f : Basis ι ℚ (W.L ⧸ W.rank.filtration.layer d.val 2))
    (x y : ℝ ⊗[ℚ] W.rank.filtration.HigherHorizontal d.val) (e u : ι → ℝ)
    (hmem : W.rank.filtration.realHigherHorizontalCoordinates d.val f x -
        W.rank.filtration.realHigherHorizontalCoordinates d.val f y - e - u ∈
      realRationalCoordinateSpan (fourDependentProjection (D.coordinateSpace d f))) :
    ∃ z ∈ (fourDependentProjection (D.horizontal d)).baseChange ℝ,
      W.rank.filtration.realHigherHorizontalCoordinates d.val f (x - y - z) = e + u := by
  rw [D.real_dependent_coordinateSpace_eq d f] at hmem
  obtain ⟨z, hz, hcoord⟩ := hmem
  refine ⟨z, hz, ?_⟩
  rw [map_sub, map_sub, hcoord]
  abel

theorem exists_native_dependent_remainder (D : R.CommonData P) (hs : 1 ≤ s)
    (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (α : Unit →₀ ℕ) (hα : Finsupp.weight (fun _ : Unit => 1) α ≤ s)
    (f : Basis ι ℚ (W.L ⧸ W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) α) 2))
    (h h₀ : ZMod N) (e u : ι → ℝ)
    (hmem : W.nativeCoefficientCoordinates hs c τ hG α f h -
        W.nativeCoefficientCoordinates hs c τ hG α f h₀ - e - u ∈
      realRationalCoordinateSpan (fourDependentProjection
        (D.coordinateSpace ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩ f))) :
    ∃ z ∈ (fourDependentProjection
        (D.horizontal ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩)).baseChange ℝ,
      W.rank.filtration.realHigherHorizontalCoordinates (Finsupp.weight (fun _ : Unit => 1) α) f
        (W.horizontalCoefficient hs c τ hG α h - W.horizontalCoefficient hs c τ hG α h₀ - z) = e + u := by
  apply D.exists_real_dependent_remainder
    ⟨Finsupp.weight (fun _ : Unit => 1) α, Nat.lt_succ_of_le hα⟩ f
    (W.horizontalCoefficient hs c τ hG α h) (W.horizontalCoefficient hs c τ hG α h₀) e u
  simpa only [W.nativeCoefficientCoordinates_eq_real hs c τ hG α f] using hmem

end NativeRankRelation.CommonData

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UnitVerticalDifference
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open scoped TensorProduct BigOperators NNReal

variable {L I J : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I] [Fintype J]
  {s d : ℕ} [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {T : Subgroup D.RealGroup} {p : ℝ}
  (V : D.UnitVerticalObservable T I p) (U : D.UnitVerticalObservable T J p)

noncomputable def differenceObservable (a : I × J) (x : D.Space) : ℂ :=
  V.observable a.1 x * star (U.observable a.2 x)

theorem differenceObservable_unit (x : D.Space) :
    ∑ a, ‖V.differenceObservable U a x‖ ^ 2 = 1 := by
  simp only [differenceObservable, norm_mul, norm_star, mul_pow, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, U.unit, mul_one, V.unit]

theorem differenceObservable_norm (a : I × J) (x : D.Space) :
    ‖V.differenceObservable U a x‖ ≤ 1 := by
  simpa only [differenceObservable, norm_mul, norm_star, mul_one] using
    mul_le_mul (V.norm a.1 x) (U.norm a.2 x) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem differenceObservable_lipschitz (a : I × J) :
    letI := D.metricSpace
    LipschitzWith (V.lipBound + U.lipBound) (V.differenceObservable U a) := by
  let := D.metricSpace
  exact (lipschitz_mul_star_of_bounds (V.observable a.1) (U.observable a.2)
    (Bf := 1) (Bg := 1) (V.lipschitz a.1) (U.lipschitz a.2)
    (V.norm a.1) (U.norm a.2)).weaken (by simp only [one_mul]; exact le_of_eq (add_comm _ _))

theorem differenceObservable_reconstruct (i : I) (x : D.Space) :
    ∑ j, V.differenceObservable U (i, j) x * U.observable j x = V.observable i x := by
  exact (complex_unit_vector_resolution (fun j => U.observable j x) (U.unit x)
    (V.observable i x)).symm

variable {r : ℕ} (R : D.DegreeRankStructure r)
  (V : D.UnitVerticalObservable (R.realSubgroup s r) I p)
  (U : D.UnitVerticalObservable (R.realSubgroup s r) J p)
  (hfreq : ∀ x ∈ R.filtration.layer s r, V.frequency x = U.frequency x)

include hfreq in
theorem differenceObservable_rank_invariant (a : I × J) (z : D.RealGroup)
    (hz : z ∈ R.realSubgroup s r) (x : D.Space) :
    V.differenceObservable U a (z • x) = V.differenceObservable U a x := by
  have heq := realifyFunctional_eq_on_submodule (R.filtration.layer s r)
    V.frequency U.frequency hfreq z.coord hz
  let c := CircleFourier.character
    ((realifyFunctional U.frequency z.coord : ℝ) : CircleFourier.Circle)
  have hc : c * star c = 1 := by
    dsimp only [c]
    rw [← CircleFourier.character_neg, ← CircleFourier.character_add,
      add_neg_cancel, CircleFourier.character_zero]
  unfold differenceObservable
  rw [V.vertical a.1 z hz, U.vertical a.2 z hz, heq, star_mul]
  change (c * V.observable a.1 x) * (star (U.observable a.2 x) * star c) = _
  calc
    _ = (c * star c) * (V.observable a.1 x * star (U.observable a.2 x)) := by ring
    _ = _ := by rw [hc, one_mul]

noncomputable def rankDifference :
    D.UnitVerticalObservable (R.realSubgroup s r) (I × J) (p + 2) where
  observable := V.differenceObservable U
  unit := V.differenceObservable_unit U
  norm := V.differenceObservable_norm U
  lipBound := V.lipBound + U.lipBound
  lip_bound := by
    change (V.lipBound : ℝ) + U.lipBound ≤ Real.exp (p + 2)
    calc
      _ ≤ 2 * Real.exp p := by linarith [V.lip_bound, U.lip_bound]
      _ ≤ Real.exp 2 * Real.exp p := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, add_comm]
  lipschitz := V.differenceObservable_lipschitz U
  frequency := 0
  height i := by
    have hp := (rationalLogHeight_nonneg (V.frequency (D.basis i))).trans (V.height i)
    simpa [rationalLogHeight] using (show (0 : ℝ) ≤ p + 2 by linarith)
  vertical a z hz x := by
    simpa only [realifyFunctional_zero, AddCircle.coe_zero,
      CircleFourier.character_zero, one_mul] using
      differenceObservable_rank_invariant R V U hfreq a z hz x
  integral _ _ _ := ⟨0, by simp only [realifyFunctional_zero, Int.cast_zero]⟩

theorem rankDifference_frequency : (rankDifference R V U hfreq).frequency = 0 := rfl

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonFreeSunflower
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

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

theorem real_horizontal_frequency (n : ℕ) (d : Fin n → Fin (s + 1)) (a : FreeMagma (Fin n))
    (hd : lieTreeWeight (fun j => (d j).val) a = s) (hr : a.length = r)
    (v : ∀ j, ℝ ⊗[ℚ] (Fin 4 → W.rank.filtration.HigherHorizontal (d j).val))
    (hv : ∀ j, v j ∈ (D.horizontal (d j)).baseChange ℝ) :
    realifyFunctional W.vertical.frequency (W.rank.filtration.realHorizontalTreeValue
      (fun j => (d j).val) a (fun j => (LinearMap.proj (0 : Fin 4)).baseChange ℝ (v j))) +
    realifyFunctional W.vertical.frequency (W.rank.filtration.realHorizontalTreeValue
      (fun j => (d j).val) a (fun j => (LinearMap.proj (1 : Fin 4)).baseChange ℝ (v j))) -
    realifyFunctional W.vertical.frequency (W.rank.filtration.realHorizontalTreeValue
      (fun j => (d j).val) a (fun j => (LinearMap.proj (2 : Fin 4)).baseChange ℝ (v j))) -
    realifyFunctional W.vertical.frequency (W.rank.filtration.realHorizontalTreeValue
      (fun j => (d j).val) a (fun j => (LinearMap.proj (3 : Fin 4)).baseChange ℝ (v j))) = 0 := by
  obtain ⟨t, ht⟩ := D.nonempty
  apply (R.interval ⟨t, D.subset ht⟩).real_refilteredHorizontalImage_frequency
    (D.witness t ht).index (D.witness t ht).subalgebra (fun j => (d j).val) a hd hr
    ((D.witness t ht).bracket n (fun j => (d j).val) a hd hr) v
  intro j
  rw [D.horizontalImage_eq t ht (d j)]
  exact hv j

theorem real_sunflower_bracket (n : ℕ) (d : Fin n → Fin (s + 1)) (a : FreeMagma (Fin n))
    (hd : lieTreeWeight (fun j => (d j).val) a = s) (hr : a.length = r)
    (v : ∀ j, ℝ ⊗[ℚ] W.rank.filtration.HigherHorizontal (d j).val)
    (hv : ∀ j, v j ∈ (fourFirstProjection (D.horizontal (d j))).baseChange ℝ)
    (j k : Fin n) (hjk : j ≠ k) (hj : j ∈ lieTreeSupport a) (hk : k ∈ lieTreeSupport a)
    (hvj : v j ∈ (fourDependentProjection (D.horizontal (d j))).baseChange ℝ)
    (hvk : v k ∈ (fourDependentProjection (D.horizontal (d k))).baseChange ℝ) :
    realifyFunctional W.vertical.frequency
      (W.rank.filtration.realHorizontalTreeValue (fun j => (d j).val) a v) = 0 :=
  real_four_dependent_inputs_vanish (lieTreeSupport a)
    (W.rank.filtration.realHorizontalTreeValue (fun j => (d j).val) a)
    (fun u j hj hu => W.rank.filtration.realHorizontalTreeValue_zero_of_leaf
      (fun j => (d j).val) a u (i := j) hj hu)
    (realifyFunctional W.vertical.frequency) (map_zero _) (fun j => D.horizontal (d j))
    (D.real_horizontal_frequency n d a hd hr) v hv j k hjk hj hk hvj hvk

theorem real_sunflower_representatives (n : ℕ) (d : Fin n → Fin (s + 1)) (a : FreeMagma (Fin n))
    (hd : lieTreeWeight (fun j => (d j).val) a = s) (hr : a.length = r)
    (v : ∀ j, (W.rank.filtration.layer (d j).val 1).baseChange ℝ)
    (hv : ∀ j, W.rank.filtration.realHorizontalMap (d j).val (v j) ∈
      (fourFirstProjection (D.horizontal (d j))).baseChange ℝ)
    (j k : Fin n) (hjk : j ≠ k) (hj : j ∈ lieTreeSupport a) (hk : k ∈ lieTreeSupport a)
    (hvj : W.rank.filtration.realHorizontalMap (d j).val (v j) ∈
      (fourDependentProjection (D.horizontal (d j))).baseChange ℝ)
    (hvk : W.rank.filtration.realHorizontalMap (d k).val (v k) ∈
      (fourDependentProjection (D.horizontal (d k))).baseChange ℝ) :
    realifyFunctional W.vertical.frequency (lieTreeEval (fun j => (v j).val) a) = 0 := by
  have h := D.real_sunflower_bracket n d a hd hr
    (fun j => W.rank.filtration.realHorizontalMap (d j).val (v j)) hv j k hjk hj hk hvj hvk
  rwa [W.rank.filtration.realHorizontalTreeValue_map (fun j => (d j).val) a hd hr v] at h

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

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

noncomputable def commonCoefficientSpace (d : Fin (s + 1)) : Submodule ℚ W.L :=
  W.rank.filtration.horizontalPreimage d.val (fourFirstProjection (D.horizontal d))

noncomputable def dependentCoefficientSpace (d : Fin (s + 1)) : Submodule ℚ W.L :=
  W.rank.filtration.horizontalPreimage d.val (fourDependentProjection (D.horizontal d))

theorem commonCoefficientSpace_le (d : Fin (s + 1)) :
    D.commonCoefficientSpace d ≤ W.rank.filtration.layer d.val 1 :=
  W.rank.filtration.horizontalPreimage_le d.val _

theorem dependentCoefficientSpace_le_common (d : Fin (s + 1)) :
    D.dependentCoefficientSpace d ≤ D.commonCoefficientSpace d :=
  W.rank.filtration.horizontalPreimage_mono d.val (fourDependentProjection_le _)

theorem native_coefficient_mem_common {σ ι : Type*} (hs : 1 ≤ s)
    (c : Basis ι ℚ W.L) (τ : ι → ℕ)
    (hF : ∀ j, W.rank.filtration.associatedDegree.layer j =
      Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (w : σ → ℕ) (α : σ →₀ ℕ) (hα : Finsupp.weight w α ≤ s)
    (g : W.model.filtration.realification.PolynomialOrbit w) :
    coefficients g.log α ∈
        (D.commonCoefficientSpace ⟨Finsupp.weight w α, Nat.lt_succ_of_le hα⟩).baseChange ℝ ↔
      Multiplicative.toAdd (W.rank.filtration.nativeHorizontalCoefficientHom
        hs c τ hF w α (W.rank.orbitEquiv w g)) ∈
        (fourFirstProjection (D.horizontal
          ⟨Finsupp.weight w α, Nat.lt_succ_of_le hα⟩)).baseChange ℝ := by
  unfold commonCoefficientSpace
  rw [← W.rank.orbitEquiv_log w g]
  exact W.rank.filtration.native_coefficient_mem_horizontalPreimage hs c τ hF w α
    (W.rank.orbitEquiv w g) (fourFirstProjection (D.horizontal
      ⟨Finsupp.weight w α, Nat.lt_succ_of_le hα⟩))

theorem native_coefficient_mem_dependent {σ ι : Type*} (hs : 1 ≤ s)
    (c : Basis ι ℚ W.L) (τ : ι → ℕ)
    (hF : ∀ j, W.rank.filtration.associatedDegree.layer j =
      Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (w : σ → ℕ) (α : σ →₀ ℕ) (hα : Finsupp.weight w α ≤ s)
    (g : W.model.filtration.realification.PolynomialOrbit w) :
    coefficients g.log α ∈
        (D.dependentCoefficientSpace ⟨Finsupp.weight w α, Nat.lt_succ_of_le hα⟩).baseChange ℝ ↔
      Multiplicative.toAdd (W.rank.filtration.nativeHorizontalCoefficientHom
        hs c τ hF w α (W.rank.orbitEquiv w g)) ∈
        (fourDependentProjection (D.horizontal
          ⟨Finsupp.weight w α, Nat.lt_succ_of_le hα⟩)).baseChange ℝ := by
  unfold dependentCoefficientSpace
  rw [← W.rank.orbitEquiv_log w g]
  exact W.rank.filtration.native_coefficient_mem_horizontalPreimage hs c τ hF w α
    (W.rank.orbitEquiv w g) (fourDependentProjection (D.horizontal
      ⟨Finsupp.weight w α, Nat.lt_succ_of_le hα⟩))

theorem coefficient_sunflower (n : ℕ) (d : Fin n → Fin (s + 1)) (a : FreeMagma (Fin n))
    (hd : lieTreeWeight (fun j => (d j).val) a = s) (hr : a.length = r)
    (v : Fin n → W.L) (hv : ∀ j, v j ∈ D.commonCoefficientSpace (d j))
    (j k : Fin n) (hjk : j ≠ k) (hj : j ∈ lieTreeSupport a) (hk : k ∈ lieTreeSupport a)
    (hvj : v j ∈ D.dependentCoefficientSpace (d j))
    (hvk : v k ∈ D.dependentCoefficientSpace (d k)) :
    W.vertical.frequency (lieTreeEval v a) = 0 := by
  let u (i : Fin n) : W.rank.filtration.layer (d i).val 1 :=
    ⟨v i, D.commonCoefficientSpace_le (d i) (hv i)⟩
  exact D.sunflower_representatives n d a hd hr u
    (fun i => (W.rank.filtration.mem_horizontalPreimage _ _ (u i)).mp (hv i))
    j k hjk hj hk
    ((W.rank.filtration.mem_horizontalPreimage _ _ (u j)).mp hvj)
    ((W.rank.filtration.mem_horizontalPreimage _ _ (u k)).mp hvk)

theorem real_coefficient_sunflower (n : ℕ) (d : Fin n → Fin (s + 1)) (a : FreeMagma (Fin n))
    (hd : lieTreeWeight (fun j => (d j).val) a = s) (hr : a.length = r)
    (v : Fin n → ℝ ⊗[ℚ] W.L)
    (hv : ∀ j, v j ∈ (D.commonCoefficientSpace (d j)).baseChange ℝ)
    (j k : Fin n) (hjk : j ≠ k) (hj : j ∈ lieTreeSupport a) (hk : k ∈ lieTreeSupport a)
    (hvj : v j ∈ (D.dependentCoefficientSpace (d j)).baseChange ℝ)
    (hvk : v k ∈ (D.dependentCoefficientSpace (d k)).baseChange ℝ) :
    realifyFunctional W.vertical.frequency (lieTreeEval v a) = 0 := by
  let u (i : Fin n) : (W.rank.filtration.layer (d i).val 1).baseChange ℝ :=
    ⟨v i, Submodule.baseChange_mono ℝ (D.commonCoefficientSpace_le (d i)) (hv i)⟩
  exact D.real_sunflower_representatives n d a hd hr u
    (fun i => (W.rank.filtration.mem_real_horizontalPreimage _ _ (u i)).mp (hv i))
    j k hjk hj hk
    ((W.rank.filtration.mem_real_horizontalPreimage _ _ (u j)).mp hvj)
    ((W.rank.filtration.mem_real_horizontalPreimage _ _ (u k)).mp hvk)

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module
open scoped BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

structure CoefficientBases (Q : ℝ) where
  common : ∀ d : Fin s, Basis
    (Fin (finrank ℚ (D.commonCoefficientSpace ⟨d.val + 1, by omega⟩))) ℚ
    (D.commonCoefficientSpace ⟨d.val + 1, by omega⟩)
  dependent : ∀ d : Fin s, Basis
    (Fin (finrank ℚ (D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩))) ℚ
    (D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩)
  common_height : ∀ d i j, rationalLogHeight (W.model.basis.repr (common d i : W.L) j) ≤ Q
  dependent_height : ∀ d i j, rationalLogHeight (W.model.basis.repr (dependent d i : W.L) j) ≤ Q

def CoefficientBases.mono {Q Q' : ℝ} (B : D.CoefficientBases Q) (h : Q ≤ Q') :
    D.CoefficientBases Q' where
  common := B.common
  dependent := B.dependent
  common_height d i j := (B.common_height d i j).trans h
  dependent_height d i j := (B.dependent_height d i j).trans h

def CoefficientAlphabet : Type :=
  (Σ d : Fin s, Fin (finrank ℚ (D.commonCoefficientSpace ⟨d.val + 1, by omega⟩))) ⊕
    (Σ d : Fin s, Fin (finrank ℚ (D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩)))

noncomputable instance coefficientAlphabetFintype : Fintype D.CoefficientAlphabet := by
  unfold CoefficientAlphabet
  infer_instance

def coefficientDegree : D.CoefficientAlphabet → Fin (s + 1) :=
  Sum.elim (fun x => ⟨x.1.val + 1, by omega⟩) (fun x => ⟨x.1.val + 1, by omega⟩)

def coefficientWeight (x : D.CoefficientAlphabet) : ℕ := (D.coefficientDegree x).val

theorem coefficientWeight_pos (x : D.CoefficientAlphabet) : 0 < D.coefficientWeight x := by
  cases x with
  | inl x => exact Nat.zero_lt_succ _
  | inr x => exact Nat.zero_lt_succ _

theorem coefficientAlphabet_card : Fintype.card D.CoefficientAlphabet ≤ 2 * s * W.dim := by
  classical
  let : FiniteDimensional ℚ W.L := W.model.basis.finiteDimensional_of_finite
  have hdim (U : Submodule ℚ W.L) : finrank ℚ U ≤ W.dim := by
    simpa only [finrank_eq_card_basis W.model.basis, Fintype.card_fin] using U.finrank_le
  change Fintype.card
    ((Σ d : Fin s, Fin (finrank ℚ (D.commonCoefficientSpace ⟨d.val + 1, by omega⟩))) ⊕
      (Σ d : Fin s, Fin (finrank ℚ (D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩)))) ≤ _
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  calc
    _ ≤ (∑ _ : Fin s, W.dim) + ∑ _ : Fin s, W.dim :=
      Nat.add_le_add (Finset.sum_le_sum (fun _ _ => hdim _))
        (Finset.sum_le_sum (fun _ _ => hdim _))
    _ = 2 * s * W.dim := by simp; ring

noncomputable def CoefficientBases.generator {Q : ℝ} (B : D.CoefficientBases Q) :
    D.CoefficientAlphabet → W.L :=
  Sum.elim (fun x => (B.common x.1 x.2 : W.L)) (fun x => (B.dependent x.1 x.2 : W.L))

theorem CoefficientBases.generator_mem_common {Q : ℝ} (B : D.CoefficientBases Q)
    (x : D.CoefficientAlphabet) :
    B.generator D x ∈ D.commonCoefficientSpace (D.coefficientDegree x) := by
  cases x with
  | inl x => exact (B.common x.1 x.2).property
  | inr x => exact D.dependentCoefficientSpace_le_common _ (B.dependent x.1 x.2).property

theorem CoefficientBases.generator_mem_layer {Q : ℝ} (B : D.CoefficientBases Q)
    (x : D.CoefficientAlphabet) :
    B.generator D x ∈ W.rank.filtration.layer (D.coefficientWeight x) 0 := by
  rw [W.rank.filtration.rank_zero_eq_one]
  exact D.commonCoefficientSpace_le _ (B.generator_mem_common D x)

theorem CoefficientBases.generator_height {Q : ℝ} (B : D.CoefficientBases Q)
    (x : D.CoefficientAlphabet) (i : Fin W.dim) :
    rationalLogHeight (W.model.basis.repr (B.generator D x) i) ≤ Q := by
  cases x with
  | inl x => exact B.common_height x.1 x.2 i
  | inr x => exact B.dependent_height x.1 x.2 i

theorem CoefficientBases.generator_common_span {Q : ℝ} (B : D.CoefficientBases Q) (d : Fin s) :
    Submodule.span ℚ (Set.range (fun i => B.generator D (Sum.inl ⟨d, i⟩))) =
      D.commonCoefficientSpace ⟨d.val + 1, by omega⟩ :=
  span_submodule_basis _ (B.common d)

theorem CoefficientBases.generator_dependent_span {Q : ℝ} (B : D.CoefficientBases Q) (d : Fin s) :
    Submodule.span ℚ (Set.range (fun i => B.generator D (Sum.inr ⟨d, i⟩))) =
      D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩ :=
  span_submodule_basis _ (B.dependent d)

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

noncomputable def coefficientSpaceInputBudget (p : ℝ) : ℝ :=
  p + 4 * p + horizontalCoordinateBudget p + (p + 3) ^ 7 + 1

noncomputable def coefficientSpaceBasisBudget (p : ℝ) : ℝ :=
  let a := coefficientSpaceInputBudget p
  preimageBasisBudget (a + (a + 2) ^ 4 + dependentCoordinateBudget a)

namespace NativeRankRelation.CommonData

open Module

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem exists_coefficient_space_bases (hP : 0 ≤ P) (hbP : b ≤ P)
    (d : Fin (s + 1)) (hd : 1 ≤ d.val) :
    ∃ c : Basis (Fin (finrank ℚ (D.commonCoefficientSpace d))) ℚ (D.commonCoefficientSpace d),
      (∀ i j, rationalLogHeight (W.model.basis.repr (c i : W.L) j) ≤ coefficientSpaceBasisBudget P) ∧
      ∃ e : Basis (Fin (finrank ℚ (D.dependentCoefficientSpace d))) ℚ (D.dependentCoefficientSpace d),
        ∀ i j, rationalLogHeight (W.model.basis.repr (e i : W.L) j) ≤ coefficientSpaceBasisBudget P := by
  classical
  let : FiniteDimensional ℚ W.L := W.model.basis.finiteDimensional_of_finite
  have hR := W.complexity.mono W.rank hbP
  have hdim : (W.dim : ℝ) ≤ P := hR.1.1
  obtain ⟨m, hm, f, hf, v, hv, hvH⟩ := D.exists_bounded_coordinate_generators hP hbP d hd
  let J := D.coordinateSpace d f
  let a := coefficientSpaceInputBudget P
  have hhor := horizontalCoordinateBudget_nonneg hP
  have hpow : 0 ≤ (P + 3) ^ 7 := by positivity
  have hPa : P ≤ a := by dsimp only [a, coefficientSpaceInputBudget]; linarith
  have h4Pa : 4 * P ≤ a := by dsimp only [a, coefficientSpaceInputBudget]; linarith
  have hhora : horizontalCoordinateBudget P ≤ a := by
    dsimp only [a, coefficientSpaceInputBudget]; linarith
  have hpowa : (P + 3) ^ 7 ≤ a := by dsimp only [a, coefficientSpaceInputBudget]; linarith
  have ha : 0 ≤ a := hP.trans hPa
  have hma : (m : ℝ) ≤ a := (Nat.cast_le.mpr hm).trans (hdim.trans hPa)
  have hcols : Fintype.card (Fin (Fintype.card (Σ _ : Fin 4, Fin W.dim))) = 4 * W.dim := by simp
  have hcolsa : (Fintype.card (Fin (Fintype.card (Σ _ : Fin 4, Fin W.dim))) : ℝ) ≤ a := by
    rw [hcols, Nat.cast_mul, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left hdim (by norm_num : (0 : ℝ) ≤ 4)).trans h4Pa
  obtain ⟨eD, heD⟩ := exists_dependent_coordinate_basis J v hv ha
    (by simpa only [Fintype.card_fin] using hma) hcolsa
    (fun i k j => (hvH i k j).trans hhora)
  have hdepdim : finrank ℚ (fourDependentProjection J) ≤ m := by
    simpa using (fourDependentProjection J).finrank_le
  let a₁ := W.rank.basis d ⟨1, by omega⟩
  let u : Fin (finrank ℚ (W.rank.filtration.layer d.val 1)) → W.L := fun i => a₁ i
  have hu : Submodule.span ℚ (Set.range u) = W.rank.filtration.layer d.val 1 :=
    span_submodule_basis _ a₁
  have hudim : finrank ℚ (W.rank.filtration.layer d.val 1) ≤ W.dim := by
    simpa only [finrank_eq_card_basis W.model.basis, Fintype.card_fin] using
      (W.rank.filtration.layer d.val 1).finrank_le
  have huH (i) (j) : rationalLogHeight (W.model.basis.repr (u i) j) ≤ P :=
    hR.2 d ⟨1, by omega⟩ i j
  let T := W.rank.filtration.ambientHorizontalCoordinates d.val f
  have hTu (i) (j) : rationalLogHeight ((Pi.basisFun ℚ (Fin m)).repr (T (u i)) j) ≤
      (a + 2) ^ 4 := by
    change rationalLogHeight (f.repr ((W.rank.filtration.layer d.val 2).mkQ (u i)) j) ≤ _
    exact linearMap_coordinate_logHeight W.model.basis f
      (W.rank.filtration.layer d.val 2).mkQ ha
      (by simpa only [Fintype.card_fin] using hdim.trans hPa)
      (fun k l => (hf l k).trans hpowa) (u i) (fun k => (huH i k).trans hPa) j
  let Q := a + (a + 2) ^ 4 + dependentCoordinateBudget a
  have hdep := dependentCoordinateBudget_nonneg ha
  have hpower : 0 ≤ (a + 2) ^ 4 := by positivity
  have haQ : a ≤ Q := by dsimp only [Q]; linarith
  have hpQ : (a + 2) ^ 4 ≤ Q := by dsimp only [Q]; linarith
  have hdQ : dependentCoordinateBudget a ≤ Q := by dsimp only [Q]; linarith
  have hQ : 0 ≤ Q := ha.trans haQ
  have huQ : (Fintype.card (Fin (finrank ℚ (W.rank.filtration.layer d.val 1))) : ℝ) ≤ Q := by
    simpa only [Fintype.card_fin] using (Nat.cast_le.mpr hudim).trans (hdim.trans (hPa.trans haQ))
  have hv₀ : Submodule.span ℚ (Set.range (fun i => v i 0)) = fourFirstProjection J := by
    change _ = (D.coordinateSpace d f).map (LinearMap.proj 0)
    rw [← hv, Submodule.map_span, ← Set.range_comp]
    rfl
  have hdepSpan : Submodule.span ℚ (Set.range (fun i => (eD i : Fin m → ℚ))) =
      fourDependentProjection J := by
    change Submodule.span ℚ (Set.range ((fourDependentProjection J).subtype ∘ eD)) = _
    rw [Set.range_comp, ← Submodule.map_span, eD.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hc := exists_preimage_basis_logHeight W.model.basis (Pi.basisFun ℚ (Fin m))
    (W.rank.filtration.layer d.val 1) (fourFirstProjection J) T u (fun i => v i 0)
    hu hv₀ hQ (by simpa only [Fintype.card_fin] using hma.trans haQ) huQ (hcolsa.trans haQ)
    (fun i j => (huH i j).trans (hPa.trans haQ))
    (by simpa only [Pi.basisFun_repr] using fun i j => (hvH i 0 j).trans (hhora.trans haQ))
    (fun i j => (hTu i j).trans hpQ)
  have he := exists_preimage_basis_logHeight W.model.basis (Pi.basisFun ℚ (Fin m))
    (W.rank.filtration.layer d.val 1) (fourDependentProjection J) T u (fun i => (eD i : Fin m → ℚ))
    hu hdepSpan hQ (by simpa only [Fintype.card_fin] using hma.trans haQ) huQ
    (by simpa only [Fintype.card_fin] using (Nat.cast_le.mpr hdepdim).trans (hma.trans haQ))
    (fun i j => (huH i j).trans (hPa.trans haQ))
    (by simpa only [Pi.basisFun_repr] using fun i j => (heD i j).trans hdQ)
    (fun i j => (hTu i j).trans hpQ)
  have hcspace : D.commonCoefficientSpace d =
      W.rank.filtration.layer d.val 1 ⊓ (fourFirstProjection J).comap T := by
    unfold commonCoefficientSpace
    rw [W.rank.filtration.horizontalPreimage_coordinates d.val f,
      ← D.coordinateSpace_first d f]
  have hespace : D.dependentCoefficientSpace d =
      W.rank.filtration.layer d.val 1 ⊓ (fourDependentProjection J).comap T := by
    unfold dependentCoefficientSpace
    rw [W.rank.filtration.horizontalPreimage_coordinates d.val f,
      ← D.coordinateSpace_dependent d f]
  rw [← hcspace] at hc
  rw [← hespace] at he
  obtain ⟨c, hc⟩ := hc
  obtain ⟨e, he⟩ := he
  exact ⟨c, hc, e, he⟩

end NativeRankRelation.CommonData
end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

noncomputable def coefficientFourSpace (d : Fin (s + 1)) : Submodule ℚ (Fin 4 → W.L) :=
  ((D.horizontal d).comap (W.rank.filtration.fourHorizontalMap d.val)).map
    (W.rank.filtration.fourHorizontalLayer d.val).subtype

theorem coefficientFourSpace_le (d : Fin (s + 1)) :
    D.coefficientFourSpace d ≤ W.rank.filtration.fourHorizontalLayer d.val := by
  rintro v ⟨w, _, rfl⟩
  exact w.property

theorem mem_coefficientFourSpace (d : Fin (s + 1))
    (v : W.rank.filtration.fourHorizontalLayer d.val) :
    v.val ∈ D.coefficientFourSpace d ↔
      W.rank.filtration.fourHorizontalMap d.val v ∈ D.horizontal d := by
  constructor
  · rintro ⟨w, hw, he⟩
    have h : w = v := Subtype.ext he
    exact h ▸ hw
  · intro hv
    exact ⟨v, hv, rfl⟩

theorem coefficient_four_frequency (n : ℕ) (d : Fin n → Fin (s + 1))
    (a : FreeMagma (Fin n)) (hd : lieTreeWeight (fun j => (d j).val) a = s)
    (hr : a.length = r) (v : Fin n → Fin 4 → W.L)
    (hv : ∀ j, v j ∈ D.coefficientFourSpace (d j)) :
    fourFunctionDifference (fun x => W.vertical.frequency (lieTreeEval x a)) v = 0 := by
  classical
  have hlift (j : Fin n) : ∃ w : W.rank.filtration.fourHorizontalLayer (d j).val,
      W.rank.filtration.fourHorizontalMap (d j).val w ∈ D.horizontal (d j) ∧ w.val = v j :=
    hv j
  choose w hw he using hlift
  have hvalue (k : Fin 4) :
      W.rank.filtration.horizontalTreeValue (fun j => (d j).val) a
          (fun j => W.rank.filtration.fourHorizontalMap (d j).val (w j) k) =
        lieTreeEval (fun j => v j k) a := by
    let u (j : Fin n) : W.rank.filtration.layer (d j).val 1 :=
      ⟨(w j).val k, (W.rank.filtration.mem_fourHorizontalLayer _ _).mp (w j).property k⟩
    change W.rank.filtration.horizontalTreeValue (fun j => (d j).val) a
      (fun j => W.rank.filtration.higherHorizontalMk (d j).val (u j)) = _
    rw [W.rank.filtration.horizontalTreeValue_mk _ a hd hr u]
    congr 1
    funext j
    exact congrFun (he j) k
  have h := D.horizontal_frequency n d a hd hr
    (fun j => W.rank.filtration.fourHorizontalMap (d j).val (w j)) hw
  simpa only [fourFunctionDifference, hvalue] using h

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

abbrev CoefficientFreeLieAlgebra :=
  FreeDegreeRankLieAlgebra D.CoefficientAlphabet s r D.coefficientWeight D.coefficientWeight_pos

noncomputable def coefficientFreeFiltration : DegreeRankLieFiltration D.CoefficientFreeLieAlgebra s r :=
  FreeDegreeRankLieAlgebra.filtration D.CoefficientAlphabet s r D.coefficientWeight
    D.coefficientWeight_pos W.rank.filtration.rank_le_degree

noncomputable def coefficientFreeGenerator (x : D.CoefficientAlphabet) : D.CoefficientFreeLieAlgebra :=
  FreeDegreeRankLieAlgebra.of D.CoefficientAlphabet s r D.coefficientWeight D.coefficientWeight_pos x

theorem coefficientFreeGenerator_mem_layer (x : D.CoefficientAlphabet) :
    D.coefficientFreeGenerator x ∈ D.coefficientFreeFiltration.layer (D.coefficientWeight x) 1 :=
  FreeDegreeRankLieAlgebra.of_mem_layer _ _ _ _ _ W.rank.filtration.rank_le_degree x

noncomputable def commonFreeSpan (d : Fin s) : Submodule ℚ D.CoefficientFreeLieAlgebra :=
  Submodule.span ℚ (Set.range (fun i => D.coefficientFreeGenerator (Sum.inl ⟨d, i⟩)))

noncomputable def dependentFreeSpan (d : Fin s) : Submodule ℚ D.CoefficientFreeLieAlgebra :=
  Submodule.span ℚ (Set.range (fun i => D.coefficientFreeGenerator (Sum.inr ⟨d, i⟩)))

theorem commonFreeSpan_le_layer (d : Fin s) :
    D.commonFreeSpan d ≤ D.coefficientFreeFiltration.layer (d.val + 1) 1 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact D.coefficientFreeGenerator_mem_layer (Sum.inl ⟨d, i⟩)

theorem dependentFreeSpan_le_layer (d : Fin s) :
    D.dependentFreeSpan d ≤ D.coefficientFreeFiltration.layer (d.val + 1) 1 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact D.coefficientFreeGenerator_mem_layer (Sum.inr ⟨d, i⟩)

variable {Q : ℝ} (B : D.CoefficientBases Q)

noncomputable def CoefficientBases.freeEvaluation : D.CoefficientFreeLieAlgebra →ₗ⁅ℚ⁆ W.L :=
  FreeDegreeRankLieAlgebra.lift W.rank.filtration D.coefficientWeight D.coefficientWeight_pos
    (B.generator D) (B.generator_mem_layer D)

theorem CoefficientBases.freeEvaluation_generator (x : D.CoefficientAlphabet) :
    B.freeEvaluation D (D.coefficientFreeGenerator x) = B.generator D x :=
  FreeDegreeRankLieAlgebra.lift_of _ _ _ _ _ x

noncomputable def CoefficientBases.commonFreeLift (d : Fin s) :
    D.commonCoefficientSpace ⟨d.val + 1, by omega⟩ →ₗ[ℚ] D.CoefficientFreeLieAlgebra :=
  (B.common d).constr ℚ (fun i => D.coefficientFreeGenerator (Sum.inl ⟨d, i⟩))

noncomputable def CoefficientBases.dependentFreeLift (d : Fin s) :
    D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩ →ₗ[ℚ] D.CoefficientFreeLieAlgebra :=
  (B.dependent d).constr ℚ (fun i => D.coefficientFreeGenerator (Sum.inr ⟨d, i⟩))

theorem CoefficientBases.commonFreeLift_range (d : Fin s) :
    LinearMap.range (B.commonFreeLift D d) = D.commonFreeSpan d :=
  (B.common d).constr_range ℚ

theorem CoefficientBases.dependentFreeLift_range (d : Fin s) :
    LinearMap.range (B.dependentFreeLift D d) = D.dependentFreeSpan d :=
  (B.dependent d).constr_range ℚ

theorem CoefficientBases.freeEvaluation_commonFreeLift (d : Fin s)
    (x : D.commonCoefficientSpace ⟨d.val + 1, by omega⟩) :
    B.freeEvaluation D (B.commonFreeLift D d x) = x.val := by
  have h : (B.freeEvaluation D).toLinearMap.comp (B.commonFreeLift D d) =
      (D.commonCoefficientSpace ⟨d.val + 1, by omega⟩).subtype := by
    apply (B.common d).ext
    intro i
    change B.freeEvaluation D ((B.common d).constr ℚ _ (B.common d i)) = _
    rw [Basis.constr_basis]
    exact B.freeEvaluation_generator D (Sum.inl ⟨d, i⟩)
  exact LinearMap.congr_fun h x

theorem CoefficientBases.freeEvaluation_dependentFreeLift (d : Fin s)
    (x : D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩) :
    B.freeEvaluation D (B.dependentFreeLift D d x) = x.val := by
  have h : (B.freeEvaluation D).toLinearMap.comp (B.dependentFreeLift D d) =
      (D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩).subtype := by
    apply (B.dependent d).ext
    intro i
    change B.freeEvaluation D ((B.dependent d).constr ℚ _ (B.dependent d i)) = _
    rw [Basis.constr_basis]
    exact B.freeEvaluation_generator D (Sum.inr ⟨d, i⟩)
  exact LinearMap.congr_fun h x

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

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
  {Q : ℝ} (B : D.CoefficientBases Q)

noncomputable def CoefficientBases.realCommonFreeLift (d : Fin s) :
    (D.commonCoefficientSpace ⟨d.val + 1, by omega⟩).baseChange ℝ →ₗ[ℝ]
      ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra :=
  ((B.commonFreeLift D d).baseChange ℝ).comp
    (realificationSubmoduleEquiv (D.commonCoefficientSpace ⟨d.val + 1, by omega⟩)).symm.toLinearMap

noncomputable def CoefficientBases.realDependentFreeLift (d : Fin s) :
    (D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩).baseChange ℝ →ₗ[ℝ]
      ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra :=
  ((B.dependentFreeLift D d).baseChange ℝ).comp
    (realificationSubmoduleEquiv (D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩)).symm.toLinearMap

theorem CoefficientBases.realCommonFreeLift_baseChange (d : Fin s)
    (x : ℝ ⊗[ℚ] D.commonCoefficientSpace ⟨d.val + 1, by omega⟩) :
    B.realCommonFreeLift D d (realificationSubmoduleEquiv _ x) =
      (B.commonFreeLift D d).baseChange ℝ x :=
  congrArg ((B.commonFreeLift D d).baseChange ℝ)
    ((realificationSubmoduleEquiv _).symm_apply_apply x)

theorem CoefficientBases.realDependentFreeLift_baseChange (d : Fin s)
    (x : ℝ ⊗[ℚ] D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩) :
    B.realDependentFreeLift D d (realificationSubmoduleEquiv _ x) =
      (B.dependentFreeLift D d).baseChange ℝ x :=
  congrArg ((B.dependentFreeLift D d).baseChange ℝ)
    ((realificationSubmoduleEquiv _).symm_apply_apply x)

theorem CoefficientBases.realCommonFreeLift_mem (d : Fin s)
    (x : (D.commonCoefficientSpace ⟨d.val + 1, by omega⟩).baseChange ℝ) :
    B.realCommonFreeLift D d x ∈ (D.commonFreeSpan d).baseChange ℝ := by
  obtain ⟨v, rfl⟩ := (realificationSubmoduleEquiv _).surjective x
  rw [B.realCommonFreeLift_baseChange]
  induction v using TensorProduct.inductionOn with
  | tmul a v =>
    rw [LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem a
      ((B.commonFreeLift_range D d).le ⟨v, rfl⟩)
  | add v w hv hw => simpa only [map_add] using Submodule.add_mem _ hv hw

theorem CoefficientBases.realDependentFreeLift_mem (d : Fin s)
    (x : (D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩).baseChange ℝ) :
    B.realDependentFreeLift D d x ∈ (D.dependentFreeSpan d).baseChange ℝ := by
  obtain ⟨v, rfl⟩ := (realificationSubmoduleEquiv _).surjective x
  rw [B.realDependentFreeLift_baseChange]
  induction v using TensorProduct.inductionOn with
  | tmul a v =>
    rw [LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem a
      ((B.dependentFreeLift_range D d).le ⟨v, rfl⟩)
  | add v w hv hw => simpa only [map_add] using Submodule.add_mem _ hv hw

theorem CoefficientBases.realEvaluation_commonFreeLift (d : Fin s)
    (x : (D.commonCoefficientSpace ⟨d.val + 1, by omega⟩).baseChange ℝ) :
    realificationLieHom (B.freeEvaluation D) (B.realCommonFreeLift D d x) = x.val := by
  obtain ⟨v, rfl⟩ := (realificationSubmoduleEquiv _).surjective x
  rw [B.realCommonFreeLift_baseChange, realificationSubmoduleEquiv_coe]
  change (B.freeEvaluation D).toLinearMap.baseChange ℝ
    ((B.commonFreeLift D d).baseChange ℝ v) = _
  induction v using TensorProduct.inductionOn with
  | tmul a v =>
    change a ⊗ₜ[ℚ] B.freeEvaluation D (B.commonFreeLift D d v) = a ⊗ₜ[ℚ] v.val
    rw [B.freeEvaluation_commonFreeLift]
  | add v w hv hw => simp only [map_add, hv, hw]

theorem CoefficientBases.realEvaluation_dependentFreeLift (d : Fin s)
    (x : (D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩).baseChange ℝ) :
    realificationLieHom (B.freeEvaluation D) (B.realDependentFreeLift D d x) = x.val := by
  obtain ⟨v, rfl⟩ := (realificationSubmoduleEquiv _).surjective x
  rw [B.realDependentFreeLift_baseChange, realificationSubmoduleEquiv_coe]
  change (B.freeEvaluation D).toLinearMap.baseChange ℝ
    ((B.dependentFreeLift D d).baseChange ℝ v) = _
  induction v using TensorProduct.inductionOn with
  | tmul a v =>
    change a ⊗ₜ[ℚ] B.freeEvaluation D (B.dependentFreeLift D d v) = a ⊗ₜ[ℚ] v.val
    rw [B.freeEvaluation_dependentFreeLift]
  | add v w hv hw => simp only [map_add, hv, hw]

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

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
  {Q : ℝ} (B : D.CoefficientBases Q)

theorem CoefficientBases.freeEvaluation_commonFreeSpan (d : Fin s) :
    (D.commonFreeSpan d).map (B.freeEvaluation D).toLinearMap =
      D.commonCoefficientSpace ⟨d.val + 1, by omega⟩ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := (B.commonFreeLift_range D d).ge hy
    change B.freeEvaluation D (B.commonFreeLift D d z) ∈ _
    rw [B.freeEvaluation_commonFreeLift]
    exact z.property
  · intro hx
    refine ⟨B.commonFreeLift D d ⟨x, hx⟩,
      (B.commonFreeLift_range D d).le ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    exact B.freeEvaluation_commonFreeLift D d ⟨x, hx⟩

theorem CoefficientBases.freeEvaluation_dependentFreeSpan (d : Fin s) :
    (D.dependentFreeSpan d).map (B.freeEvaluation D).toLinearMap =
      D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := (B.dependentFreeLift_range D d).ge hy
    change B.freeEvaluation D (B.dependentFreeLift D d z) ∈ _
    rw [B.freeEvaluation_dependentFreeLift]
    exact z.property
  · intro hx
    refine ⟨B.dependentFreeLift D d ⟨x, hx⟩,
      (B.dependentFreeLift_range D d).le ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    exact B.freeEvaluation_dependentFreeLift D d ⟨x, hx⟩

theorem CoefficientBases.realEvaluation_commonFreeSpan (d : Fin s)
    {x : ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra} (hx : x ∈ (D.commonFreeSpan d).baseChange ℝ) :
    realificationLieHom (B.freeEvaluation D) x ∈
      (D.commonCoefficientSpace ⟨d.val + 1, by omega⟩).baseChange ℝ := by
  rw [← B.freeEvaluation_commonFreeSpan D d, realification_map]
  exact ⟨x, hx, rfl⟩

theorem CoefficientBases.realEvaluation_dependentFreeSpan (d : Fin s)
    {x : ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra} (hx : x ∈ (D.dependentFreeSpan d).baseChange ℝ) :
    realificationLieHom (B.freeEvaluation D) x ∈
      (D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩).baseChange ℝ := by
  rw [← B.freeEvaluation_dependentFreeSpan D d, realification_map]
  exact ⟨x, hx, rfl⟩

noncomputable def CoefficientBases.freeFrequency : D.CoefficientFreeLieAlgebra →ₗ[ℚ] ℚ :=
  W.vertical.frequency.comp (B.freeEvaluation D).toLinearMap

theorem CoefficientBases.free_sunflower (n : ℕ) (d : Fin n → Fin s) (a : FreeMagma (Fin n))
    (hd : lieTreeWeight (fun i => (d i).val + 1) a = s) (hr : a.length = r)
    (v : Fin n → D.CoefficientFreeLieAlgebra) (hv : ∀ i, v i ∈ D.commonFreeSpan (d i))
    (j k : Fin n) (hjk : j ≠ k) (hj : j ∈ lieTreeSupport a) (hk : k ∈ lieTreeSupport a)
    (hvj : v j ∈ D.dependentFreeSpan (d j)) (hvk : v k ∈ D.dependentFreeSpan (d k)) :
    B.freeFrequency D (lieTreeEval v a) = 0 := by
  have h := D.coefficient_sunflower n (fun i => ⟨(d i).val + 1, by omega⟩) a hd hr
    (fun i => B.freeEvaluation D (v i))
    (fun i => (B.freeEvaluation_commonFreeSpan D (d i)).le ⟨v i, hv i, rfl⟩)
    j k hjk hj hk
    ((B.freeEvaluation_dependentFreeSpan D (d j)).le ⟨v j, hvj, rfl⟩)
    ((B.freeEvaluation_dependentFreeSpan D (d k)).le ⟨v k, hvk, rfl⟩)
  change W.vertical.frequency (B.freeEvaluation D (lieTreeEval v a)) = 0
  rw [map_lieTreeEval]
  exact h

theorem CoefficientBases.real_free_sunflower (n : ℕ) (d : Fin n → Fin s) (a : FreeMagma (Fin n))
    (hd : lieTreeWeight (fun i => (d i).val + 1) a = s) (hr : a.length = r)
    (v : Fin n → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hv : ∀ i, v i ∈ (D.commonFreeSpan (d i)).baseChange ℝ)
    (j k : Fin n) (hjk : j ≠ k) (hj : j ∈ lieTreeSupport a) (hk : k ∈ lieTreeSupport a)
    (hvj : v j ∈ (D.dependentFreeSpan (d j)).baseChange ℝ)
    (hvk : v k ∈ (D.dependentFreeSpan (d k)).baseChange ℝ) :
    realifyFunctional (B.freeFrequency D) (lieTreeEval v a) = 0 := by
  have h := D.real_coefficient_sunflower n (fun i => ⟨(d i).val + 1, by omega⟩) a hd hr
    (fun i => realificationLieHom (B.freeEvaluation D) (v i))
    (fun i => B.realEvaluation_commonFreeSpan D (d i) (hv i))
    j k hjk hj hk
    (B.realEvaluation_dependentFreeSpan D (d j) hvj)
    (B.realEvaluation_dependentFreeSpan D (d k) hvk)
  change realifyFunctional (W.vertical.frequency.comp (B.freeEvaluation D).toLinearMap)
    (lieTreeEval v a) = 0
  rw [realifyFunctional_comp]
  exact (congrArg (realifyFunctional W.vertical.frequency)
    (map_lieTreeEval (realLieHomToRat (realificationLieHom (B.freeEvaluation D))) v a)).trans h

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.LowerRankObservableDifference
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem HasUniformLowerRankUnitFamily.mono {L I σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [Fintype I] {s r d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {R : D.DegreeRankStructure (r + 1)} {v : I → D.Space → ℂ} {w : σ → ℕ}
    {p q : ℝ} (h : HasUniformLowerRankUnitFamily D R v w p) (hpq : p ≤ q) :
    HasUniformLowerRankUnitFamily D R v w q := by
  obtain ⟨n, hn, Q, S, hS, hK⟩ := h
  refine ⟨n, hn, Q, S, hS.mono S hpq, ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ R.filtration.layerIdeal s (r + 1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 Q.basis
  obtain ⟨K, hKn, hKc, hKu, a, ha0, hKe⟩ := hK
  exact ⟨K, hKn, (fun i => (hKc i).mono hpq), hKu, a, ha0, hKe⟩

namespace UnitVerticalObservable

universe u v w t

theorem exists_uniform_lower_rank_difference_family (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type u} {I : Type v} {J : Type w} {σ : Type t}
      [LieRing L] [LieAlgebra ℚ L]
      [Fintype I] [Fintype J]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {r d : ℕ} (D : RationalFilteredNilmanifold L s d)
      (R : D.DegreeRankStructure (r + 1)) {p : ℝ}
      (V : D.UnitVerticalObservable (R.realSubgroup s (r + 1)) I p)
      (U : D.UnitVerticalObservable (R.realSubgroup s (r + 1)) J p),
      0 ≤ p → R.ComplexityLE p →
      (∀ x ∈ R.filtration.layer s (r + 1), V.frequency x = U.frequency x) →
      ∀ w : σ → ℕ,
        HasUniformLowerRankUnitFamily D R (V.differenceObservable U) w ((p + C) ^ C) := by
  let a := (exists_lower_rank_family.{u, max v w, t} s).choose
  let P : Polynomial ℕ := (Polynomial.X + 2 + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L I J σ _ _ _ _ _ _ _ _ r d D R p V U hp hR hfreq w
  have hb : (p + 2 + a) ^ a ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  have h := hasUniformLowerRankUnitFamily D R (rankDifference R V U hfreq) w
    (by linarith) (hR.mono R (by linarith)) (fun _ _ => rfl)
  exact h.mono hb

end UnitVerticalObservable
end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.NativeDegreePowerBound
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_native_coordinate_polynomial_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ P : ℝ, 0 ≤ P →
      nativeCoordinateSeparationBudget s P ≤ (P + C) ^ C ∧
      ((s : ℝ) + 1) * nativeDependentDenominatorBudget s P ≤ (P + C) ^ C ∧
      nativeDependentSlowBudget s P ≤ (P + C) ^ C ∧ (P + 3) ^ 7 ≤ (P + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let R := ((X + 1 + (X + 3) ^ 7 + 2) ^ 9 + X + 4) ^ 4
  let G := X + X * (R + 1 + (X + 3) ^ 7)
  let U := 4 * X + (X + 3) ^ 7 + G + Polynomial.C s * X + (X + 3) ^ 2 + 4
  let V := U + (U + 2) ^ 3 + X + 2
  let Z := 2 * V + 2 * (V + ((V + 2) ^ 3 + (V + 2) ^ 36)) +
    ((V + 2) ^ 3 + (V + 2) ^ 18 + V) + 2
  let Q := Z + (Z + Z * ((Z + 2) ^ 7 + Z))
  let cut := ((V + 2) ^ 48 + (V + 2) ^ 24 + V + 1) +
    ((Q + 2) ^ 48 + (Q + 2) ^ 24 + Q + 1)
  let den := Q + (Q + 2) ^ 3 + (Q + 2) ^ 36
  let slow := (Q + 2) ^ 3 + (Q + 2) ^ 18 + Q + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (cut + Polynomial.C (s + 1) * den + slow + (X + 3) ^ 7)
  refine ⟨C, hC, ?_⟩
  intro P hP
  have hU : U.eval₂ (Nat.castRingHom ℝ) P = nativeCoordinateBaseBudget s P := by
    simp [U, G, R, X, nativeCoordinateBaseBudget, horizontalCoordinateBudget,
      refiltrationCoordinateBudget, Polynomial.eval₂_pow]
  have hV : V.eval₂ (Nat.castRingHom ℝ) P = nativeCoordinateInputBudget s P := by
    simp [V, X, Polynomial.eval₂_pow, hU, nativeCoordinateInputBudget]
  have hZ : Z.eval₂ (Nat.castRingHom ℝ) P =
      rankDependentInputBudget (nativeCoordinateInputBudget s P) := by
    simp [Z, Polynomial.eval₂_pow, hV, rankDependentInputBudget]
  have hQ : Q.eval₂ (Nat.castRingHom ℝ) P = nativeDependentBudget s P := by
    simp [Q, Polynomial.eval₂_pow, hZ, nativeDependentBudget, sparseGeneratorBudget]
  have hsum : nativeCoordinateSeparationBudget s P +
      ((s : ℝ) + 1) * nativeDependentDenominatorBudget s P +
      nativeDependentSlowBudget s P + (P + 3) ^ 7 ≤ (P + C) ^ C := by
    simpa [cut, den, slow, X, Polynomial.eval₂_pow, hV, hQ,
      nativeCoordinateSeparationBudget, separationBudget, nativeDependentDenominatorBudget,
      nativeDependentSlowBudget] using hbudget P hP
  have hinput := nativeCoordinateInputBudget_nonneg s hP
  have hdep := nativeDependentBudget_nonneg s hP
  have hcut : 0 ≤ nativeCoordinateSeparationBudget s P :=
    add_nonneg (separationBudget_nonneg hinput) (separationBudget_nonneg hdep)
  have hden : 0 ≤ ((s : ℝ) + 1) * nativeDependentDenominatorBudget s P := by
    unfold nativeDependentDenominatorBudget
    positivity
  have hslow : 0 ≤ nativeDependentSlowBudget s P := by
    unfold nativeDependentSlowBudget
    positivity
  have hf : 0 ≤ (P + 3) ^ 7 := by positivity
  exact ⟨by linarith only [hsum, hden, hslow, hf],
    by linarith only [hsum, hcut, hslow, hf],
    by linarith only [hsum, hcut, hden, hf],
    by linarith only [hsum, hcut, hden, hslow]⟩

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData.SparseAnchors

open Module RationalFilteredNilmanifold
open scoped BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {κ : Type*} {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} {D : R.CommonData P}

theorem exists_uniform_native_degree_approximations
    (A : D.SparseAnchors) (h₀ : ZMod N) (hh₀ : h₀ ∈ A.shifts)
    (hs : 1 ≤ s) (hp : 0 ≤ p) (hP : 0 ≤ P) (hbP : b ≤ P) (hpP : p ≤ P)
    (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (l : ℕ) (hl : 0 < l) (hlP : (l : ℝ) ≤ Real.exp P)
    (hdenom : ∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator = l)
    (hN : Real.exp (nativeCoordinateSeparationBudget s P) ≤ N) :
    let α : Fin s → Unit →₀ ℕ := fun d => Finsupp.single () (d.val + 1)
    ∃ m : Fin s → ℕ, (∀ d, m d ≤ W.dim) ∧
      ∃ f : ∀ d, Basis (Fin (m d)) ℚ
        (W.L ⧸ W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) (α d)) 2),
        (∀ d i j, rationalLogHeight
          ((f d).repr ((W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) (α d)) 2).mkQ
            (W.model.basis j)) i) ≤ (P + 3) ^ 7) ∧
        ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((s : ℝ) * nativeDependentDenominatorBudget s P) ∧ l ∣ n ∧
          ∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s), ∀ h ∈ A.shifts,
            ∃ e q : Fin (m d) → ℝ,
              ‖e‖ ≤ Real.exp (nativeDependentSlowBudget s P) /
                monomialScale (fun _ : Unit => (N : ℝ)) (α d) ∧ q ∈ realDenominatorGrid n ∧
              W.nativeCoefficientCoordinates hs c τ hG (α d) (f d) h -
                  W.nativeCoefficientCoordinates hs c τ hG (α d) (f d) h₀ - e - q ∈
                realRationalCoordinateSpan (fourDependentProjection
                  (D.coordinateSpace ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩ (f d))) := by
  classical
  intro α
  have hdegree (d : Fin s) : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s := by
    simpa only [α, Finsupp.weight_single, smul_eq_mul, mul_one] using Nat.succ_le_of_lt d.isLt
  have hnonzero (d : Fin s) : α d ≠ 0 := by
    intro hz
    have h := congrArg (fun x : Unit →₀ ℕ => x ()) hz
    simp [α] at h
  have hchoice (d : Fin s) := A.exists_bounded_native_dependent_approximations h₀ hh₀
    hs hp hP hbP hpP c τ hG l hl hlP hdenom (α d) (hdegree d) (hnonzero d) hN
  choose m hm f hf n hn hnB hln happrox using hchoice
  let n₀ : ℕ := ∏ d : Fin s, n d
  have hn₀ : 0 < n₀ := Finset.prod_pos (fun d _ => hn d)
  have hn₀B : (n₀ : ℝ) ≤ Real.exp ((s : ℝ) * nativeDependentDenominatorBudget s P) := by
    change ((∏ d : Fin s, n d : ℕ) : ℝ) ≤ _
    rw [Nat.cast_prod]
    calc
      ∏ d : Fin s, (n d : ℝ) ≤ ∏ _d : Fin s, Real.exp (nativeDependentDenominatorBudget s P) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun d _ => hnB d)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hdvd (d : Fin s) : n d ∣ n₀ := Finset.dvd_prod_of_mem n (Finset.mem_univ d)
  let d₀ : Fin s := ⟨0, by omega⟩
  refine ⟨m, hm, f, hf, n₀, hn₀, hn₀B, (hln d₀).trans (hdvd d₀), ?_⟩
  intro d hd h hh
  obtain ⟨e, q, he, hq, hres⟩ := happrox d h hh
  exact ⟨e, q, he, realDenominatorGrid_subset_of_dvd (hn d) (hdvd d) hq, hres⟩

end Erdos3.NativeRankRelation.CommonData.SparseAnchors

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_degree_approximation_bound (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {κ : Type*} {r N : ℕ} [NeZero N] {b p q P : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} {D : R.CommonData P}
      (A : D.SparseAnchors) (h₀ : ZMod N), h₀ ∈ A.shifts →
      0 ≤ p → 0 ≤ P → b ≤ P → p ≤ P →
      ∀ (c : Basis κ ℚ W.L) (τ : κ → ℕ)
        (hG : ∀ j, W.rank.filtration.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
        (l : ℕ), 0 < l → (l : ℝ) ≤ Real.exp P →
        (∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator = l) →
        Real.exp ((P + C) ^ C) ≤ N →
        let α : Fin s → Unit →₀ ℕ := fun d => Finsupp.single () (d.val + 1)
        ∃ m : Fin s → ℕ, (∀ d, m d ≤ W.dim) ∧
          ∃ f : ∀ d, Basis (Fin (m d)) ℚ
            (W.L ⧸ W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) (α d)) 2),
            (∀ d i j, rationalLogHeight
              ((f d).repr ((W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) (α d)) 2).mkQ
                (W.model.basis j)) i) ≤ (P + C) ^ C) ∧
            ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((P + C) ^ C) ∧ l ∣ n ∧
              ∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s), ∀ h ∈ A.shifts,
                ∃ e q : Fin (m d) → ℝ,
                  ‖e‖ ≤ Real.exp ((P + C) ^ C) / monomialScale (fun _ : Unit => (N : ℝ)) (α d) ∧
                  q ∈ realDenominatorGrid n ∧
                  W.nativeCoefficientCoordinates hs c τ hG (α d) (f d) h -
                      W.nativeCoefficientCoordinates hs c τ hG (α d) (f d) h₀ - e - q ∈
                    realRationalCoordinateSpan (fourDependentProjection
                      (D.coordinateSpace ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩ (f d))) := by
  obtain ⟨C, hC, hbudget⟩ := exists_native_coordinate_polynomial_budget s
  refine ⟨C, hC, ?_⟩
  intro κ r N _ b p q P W out H R D A h₀ hh₀ hp hP hbP hpP c τ hG l hl hlP hdenom hN α
  obtain ⟨hcut, hden, hslow, hf⟩ := hbudget P hP
  obtain ⟨m, hm, f, hfheight, n, hn, hnB, hln, happrox⟩ :=
    A.exists_uniform_native_degree_approximations h₀ hh₀ hs hp hP hbP hpP c τ hG l hl hlP hdenom
      ((Real.exp_le_exp.mpr hcut).trans hN)
  have hden0 : 0 ≤ nativeDependentDenominatorBudget s P := by
    have hQ := nativeDependentBudget_nonneg s hP
    unfold nativeDependentDenominatorBudget
    positivity
  have hden' : (s : ℝ) * nativeDependentDenominatorBudget s P ≤ (P + C) ^ C :=
    (mul_le_mul_of_nonneg_right (by linarith : (s : ℝ) ≤ (s : ℝ) + 1) hden0).trans hden
  refine ⟨m, hm, f, (fun d i j => (hfheight d i j).trans hf), n, hn,
    hnB.trans (Real.exp_le_exp.mpr hden'), hln, ?_⟩
  intro d hd h hh
  obtain ⟨e, q, he, hq, hres⟩ := happrox d hd h hh
  refine ⟨e, q, ?_, hq, hres⟩
  have hscale : 0 < monomialScale (fun _ : Unit => (N : ℝ)) (α d) :=
    monomialScale_pos _ (fun _ => by exact_mod_cast NeZero.pos N) (α d)
  exact he.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hslow) hscale.le)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CommonFreeSpanBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix

variable {X : Type*} [Fintype X] {s r : ℕ} {w : X → ℕ} {hw : ∀ x, 0 < w x}

structure FreeCoordinateFrame
    (b : Basis (Fin (finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw))) ℚ
      (FreeDegreeRankLieAlgebra X s r w hw)) (p : ℝ) where
  tree_height : ∀ x ∈ FreeNilpotentLieAlgebra.treeGenerators X s, ∀ i,
    rationalLogHeight (b.repr (FreeDegreeRankLieAlgebra.projection X s r w hw x) i) ≤ p
  sourceBasis : Basis (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s))) ℚ
    (FreeNilpotentLieAlgebra X s)
  sourceBasis_trees : ∀ i, sourceBasis i ∈ FreeNilpotentLieAlgebra.treeGenerators X s
  sourceDimension : (finrank ℚ (FreeNilpotentLieAlgebra X s) : ℝ) ≤ p
  sectionMatrix : Matrix (Fin (finrank ℚ (FreeNilpotentLieAlgebra X s)))
    (Fin (finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw))) ℚ
  section_right_inverse : LinearMap.toMatrix sourceBasis b
    (FreeDegreeRankLieAlgebra.projection X s r w hw).toLinearMap * sectionMatrix = 1
  section_height : ∀ i j, rationalLogHeight (sectionMatrix i j) ≤ p

namespace FreeCoordinateFrame

variable {b : Basis (Fin (finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw))) ℚ
    (FreeDegreeRankLieAlgebra X s r w hw)} {p q : ℝ}

def mono (F : FreeCoordinateFrame b p) (hpq : p ≤ q) : FreeCoordinateFrame b q where
  tree_height x hx i := (F.tree_height x hx i).trans hpq
  sourceBasis := F.sourceBasis
  sourceBasis_trees := F.sourceBasis_trees
  sourceDimension := F.sourceDimension.trans hpq
  sectionMatrix := F.sectionMatrix
  section_right_inverse := F.section_right_inverse
  section_height i j := (F.section_height i j).trans hpq

end FreeCoordinateFrame
end Erdos3

end

section

namespace Erdos3

open Module

theorem FreeNilpotentLieAlgebra.of_mem_treeGenerators
    (X : Type*) [Fintype X] (s : ℕ) (hs : 1 ≤ s) (x : X) :
    FreeNilpotentLieAlgebra.of X s x ∈ FreeNilpotentLieAlgebra.treeGenerators X s := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨FreeMagma.of x, Finset.mem_filter.mpr ⟨?_, hs⟩, rfl⟩
  exact mem_finiteLieTrees_of_length_le X (FreeMagma.of x) hs

theorem FreeCoordinateFrame.generator_height
    {X : Type*} [Fintype X] {s r : ℕ} {w : X → ℕ} {hw : ∀ x, 0 < w x}
    {b : Basis (Fin (finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw))) ℚ
      (FreeDegreeRankLieAlgebra X s r w hw)} {p : ℝ}
    (F : FreeCoordinateFrame b p) (hs : 1 ≤ s) (x : X) (i) :
    rationalLogHeight (b.repr (FreeDegreeRankLieAlgebra.of X s r w hw x) i) ≤ p :=
  F.tree_height (FreeNilpotentLieAlgebra.of X s x)
    (FreeNilpotentLieAlgebra.of_mem_treeGenerators X s hs x) i

theorem exists_submodule_basis_of_spanning_logHeight
    {V ι κ : Type*} [AddCommGroup V] [Module ℚ V] [Fintype ι]
    (e : Basis ι ℚ V) (U : Submodule ℚ V) (v : κ → V)
    (hspan : Submodule.span ℚ (Set.range v) = U) {p : ℝ}
    (hv : ∀ a i, rationalLogHeight (e.repr (v a) i) ≤ p) :
    ∃ b : Basis (Fin (finrank ℚ U)) ℚ U,
      ∀ a i, rationalLogHeight (e.repr (b a : V) i) ≤ p := by
  classical
  let : FiniteDimensional ℚ V := e.finiteDimensional_of_finite
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range v)
  rw [hspan] at hex
  obtain ⟨z, hz, hzspan, hzli⟩ := hex
  refine ⟨(Basis.span hzli).map (LinearEquiv.ofEq _ _ hzspan), ?_⟩
  intro a i
  simp only [Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.coe_span_apply]
  obtain ⟨k, hk⟩ := hz a
  rw [← hk]
  exact hv k i

end Erdos3

end

section

namespace Erdos3

open Module

theorem exists_petalComparisonSpace_basis_logHeight
    {V μ : Type*} [AddCommGroup V] [Module ℚ V] [Fintype μ]
    (e : Basis μ ℚ V) (C P K : Submodule ℚ V)
    (c : Basis (Fin (finrank ℚ C)) ℚ C) (p : Basis (Fin (finrank ℚ P)) ℚ P)
    (k : Basis (Fin (finrank ℚ K)) ℚ K) {q : ℝ} (hq : 0 ≤ q)
    (hc : ∀ a i, rationalLogHeight (e.repr (c a : V) i) ≤ q)
    (hp : ∀ a i, rationalLogHeight (e.repr (p a : V) i) ≤ q)
    (hk : ∀ a i, rationalLogHeight (e.repr (k a : V) i) ≤ q) :
    ∃ b : Basis (Fin (finrank ℚ (petalComparisonSpace C P K))) ℚ (petalComparisonSpace C P K),
      ∀ a i, rationalLogHeight ((Pi.basis (fun _ : Fin 2 => e)).repr (b a : Fin 2 → V) i) ≤ q := by
  classical
  let Δ : V →ₗ[ℚ] (Fin 2 → V) := LinearMap.pi (fun _ => LinearMap.id)
  let S₀ : V →ₗ[ℚ] (Fin 2 → V) := LinearMap.single ℚ (fun _ : Fin 2 => V) 0
  let S₁ : V →ₗ[ℚ] (Fin 2 → V) := LinearMap.single ℚ (fun _ : Fin 2 => V) 1
  have hspace : petalComparisonSpace C P K =
      (C.map Δ ⊔ P.map S₀) ⊔ (K.map S₀ ⊔ K.map S₁) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨a, ha, b, hb, u, hu, v, hv, h₀, h₁⟩ := petalComparisonSpace_decompose C P K x hx
      have hh : (Δ a + S₀ b) + (S₀ u + S₁ v) ∈
          (C.map Δ ⊔ P.map S₀) ⊔ (K.map S₀ ⊔ K.map S₁) :=
        Submodule.add_mem_sup (Submodule.add_mem_sup ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
          (Submodule.add_mem_sup ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩)
      convert hh using 1
      ext i
      fin_cases i <;> simp [Δ, S₀, S₁, LinearMap.single_apply, h₀, h₁]
    · apply sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
      · rintro x ⟨a, ha, rfl⟩
        apply (mem_petalComparisonSpace C P K _).mpr
        simpa [Δ] using And.intro (Submodule.mem_sup_left ha)
          ((P ⊔ K).zero_mem)
      · rintro x ⟨a, ha, rfl⟩
        apply (mem_petalComparisonSpace C P K _).mpr
        simpa [S₀, LinearMap.single_apply] using
          And.intro ((C ⊔ K).zero_mem) (Submodule.mem_sup_left ha)
      · rintro x ⟨a, ha, rfl⟩
        apply (mem_petalComparisonSpace C P K _).mpr
        simpa [S₀, LinearMap.single_apply] using
          And.intro ((C ⊔ K).zero_mem) (Submodule.mem_sup_right ha)
      · rintro x ⟨a, ha, rfl⟩
        apply (mem_petalComparisonSpace C P K _).mpr
        simpa [S₁, LinearMap.single_apply] using
          And.intro (Submodule.mem_sup_right ha) (Submodule.mem_sup_right (K.neg_mem ha))
  have hspan (U : Submodule ℚ V) (b : Basis (Fin (finrank ℚ U)) ℚ U) :
      Submodule.span ℚ (Set.range (fun j => (b j : V))) = U := by
    change Submodule.span ℚ (Set.range (U.subtype ∘ b)) = U
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hmap (U : Submodule ℚ V) (b : Basis (Fin (finrank ℚ U)) ℚ U)
      (φ : V →ₗ[ℚ] (Fin 2 → V)) :
      Submodule.span ℚ (Set.range (fun j => φ (b j : V))) = U.map φ := by
    change Submodule.span ℚ (Set.range (φ ∘ fun j => (b j : V))) = _
    rw [Set.range_comp, ← Submodule.map_span, hspan]
  let v := Sum.elim (Sum.elim (fun j => Δ (c j : V)) (fun j => S₀ (p j : V)))
    (Sum.elim (fun j => S₀ (k j : V)) (fun j => S₁ (k j : V)))
  have hv : Submodule.span ℚ (Set.range v) = petalComparisonSpace C P K := by
    dsimp only [v]
    rw [span_range_sumElim, span_range_sumElim, span_range_sumElim,
      hmap, hmap, hmap, hmap, hspace]
  have hsingle (j : Fin 2) (x : V) (hx : ∀ i, rationalLogHeight (e.repr x i) ≤ q)
      (i : Σ _ : Fin 2, μ) :
      rationalLogHeight ((Pi.basis (fun _ : Fin 2 => e)).repr
        (LinearMap.single ℚ (fun _ : Fin 2 => V) j x) i) ≤ q := by
    rcases i with ⟨i, a⟩
    by_cases hji : j = i
    · subst i
      simpa [Pi.basis_repr, LinearMap.single_apply] using hx a
    · simpa [Pi.basis_repr, LinearMap.single_apply, hji, Ne.symm hji, rationalLogHeight] using hq
  apply exists_submodule_basis_of_spanning_logHeight (Pi.basis (fun _ : Fin 2 => e)) _ v hv
  intro j i
  cases j with
  | inl j =>
    cases j with
    | inl j => simpa [v, Δ, Pi.basis_repr] using hc j i.2
    | inr j => exact hsingle 0 (p j) (hp j) i
  | inr j =>
    cases j with
    | inl j => exact hsingle 0 (k j) (hk j) i
    | inr j => exact hsingle 1 (k j) (hk j) i

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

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

noncomputable def coefficientFreeSpan (d : Fin s) : Submodule ℚ D.CoefficientFreeLieAlgebra :=
  D.commonFreeSpan d ⊔ D.dependentFreeSpan d

theorem commonFreeSpan_le_coefficientFreeSpan (d : Fin s) :
    D.commonFreeSpan d ≤ D.coefficientFreeSpan d := le_sup_left

theorem dependentFreeSpan_le_coefficientFreeSpan (d : Fin s) :
    D.dependentFreeSpan d ≤ D.coefficientFreeSpan d := le_sup_right

theorem coefficientFreeSpan_le_layer (d : Fin s) :
    D.coefficientFreeSpan d ≤ D.coefficientFreeFiltration.layer (d.val + 1) 1 :=
  sup_le (D.commonFreeSpan_le_layer d) (D.dependentFreeSpan_le_layer d)

variable {Q : ℝ} (B : D.CoefficientBases Q)

theorem CoefficientBases.freeEvaluation_coefficientFreeSpan (d : Fin s) :
    (D.coefficientFreeSpan d).map (B.freeEvaluation D).toLinearMap =
      D.commonCoefficientSpace ⟨d.val + 1, by omega⟩ := by
  rw [coefficientFreeSpan, Submodule.map_sup, B.freeEvaluation_commonFreeSpan D,
    B.freeEvaluation_dependentFreeSpan D]
  exact sup_eq_left.mpr (D.dependentCoefficientSpace_le_common _)

theorem CoefficientBases.realEvaluation_coefficientFreeSpan (d : Fin s)
    {x : ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra}
    (hx : x ∈ (D.coefficientFreeSpan d).baseChange ℝ) :
    realificationLieHom (B.freeEvaluation D) x ∈
      (D.commonCoefficientSpace ⟨d.val + 1, by omega⟩).baseChange ℝ := by
  rw [← B.freeEvaluation_coefficientFreeSpan D d, realification_map]
  exact ⟨x, hx, rfl⟩

theorem CoefficientBases.combined_free_sunflower (n : ℕ) (d : Fin n → Fin s)
    (a : FreeMagma (Fin n)) (hd : lieTreeWeight (fun i => (d i).val + 1) a = s)
    (hr : a.length = r) (v : Fin n → D.CoefficientFreeLieAlgebra)
    (hv : ∀ i, v i ∈ D.coefficientFreeSpan (d i))
    (j k : Fin n) (hjk : j ≠ k) (hj : j ∈ lieTreeSupport a) (hk : k ∈ lieTreeSupport a)
    (hvj : v j ∈ D.dependentFreeSpan (d j)) (hvk : v k ∈ D.dependentFreeSpan (d k)) :
    B.freeFrequency D (lieTreeEval v a) = 0 := by
  have h := D.coefficient_sunflower n (fun i => ⟨(d i).val + 1, by omega⟩) a hd hr
    (fun i => B.freeEvaluation D (v i))
    (fun i => (B.freeEvaluation_coefficientFreeSpan D (d i)).le ⟨v i, hv i, rfl⟩)
    j k hjk hj hk
    ((B.freeEvaluation_dependentFreeSpan D (d j)).le ⟨v j, hvj, rfl⟩)
    ((B.freeEvaluation_dependentFreeSpan D (d k)).le ⟨v k, hvk, rfl⟩)
  change W.vertical.frequency (B.freeEvaluation D (lieTreeEval v a)) = 0
  rw [map_lieTreeEval]
  exact h

theorem CoefficientBases.real_combined_free_sunflower (n : ℕ) (d : Fin n → Fin s)
    (a : FreeMagma (Fin n)) (hd : lieTreeWeight (fun i => (d i).val + 1) a = s)
    (hr : a.length = r) (v : Fin n → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hv : ∀ i, v i ∈ (D.coefficientFreeSpan (d i)).baseChange ℝ)
    (j k : Fin n) (hjk : j ≠ k) (hj : j ∈ lieTreeSupport a) (hk : k ∈ lieTreeSupport a)
    (hvj : v j ∈ (D.dependentFreeSpan (d j)).baseChange ℝ)
    (hvk : v k ∈ (D.dependentFreeSpan (d k)).baseChange ℝ) :
    realifyFunctional (B.freeFrequency D) (lieTreeEval v a) = 0 := by
  have h := D.real_coefficient_sunflower n (fun i => ⟨(d i).val + 1, by omega⟩) a hd hr
    (fun i => realificationLieHom (B.freeEvaluation D) (v i))
    (fun i => B.realEvaluation_coefficientFreeSpan D (d i) (hv i))
    j k hjk hj hk
    (B.realEvaluation_dependentFreeSpan D (d j) hvj)
    (B.realEvaluation_dependentFreeSpan D (d k) hvk)
  change realifyFunctional (W.vertical.frequency.comp (B.freeEvaluation D).toLinearMap)
    (lieTreeEval v a) = 0
  rw [realifyFunctional_comp]
  exact (congrArg (realifyFunctional W.vertical.frequency)
    (map_lieTreeEval (realLieHomToRat (realificationLieHom (B.freeEvaluation D))) v a)).trans h

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_common_marked_source_basis (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {b p q P M : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
      (D : R.CommonData P) (B : D.CoefficientBases M), 0 ≤ M → b ≤ M →
      ∃ e : Basis (Fin (finrank ℚ D.CoefficientFreeLieAlgebra)) ℚ D.CoefficientFreeLieAlgebra,
        ∃ ω : Fin (finrank ℚ D.CoefficientFreeLieAlgebra) → ℕ,
          (∀ j, D.coefficientFreeFiltration.associatedDegree.layer j =
            Submodule.span ℚ (e '' {i | j ≤ ω i})) ∧
          (∀ i, ω i ≤ s) ∧
          (finrank ℚ D.CoefficientFreeLieAlgebra : ℝ) ≤ (M + C) ^ C ∧
          (∀ i j k, rationalLogHeight (lieStructureConstants e i j k) ≤ (M + C) ^ C) ∧
          (∀ x i, rationalLogHeight (e.repr (D.coefficientFreeGenerator x) i) ≤ (M + C) ^ C) ∧
          ∀ i, rationalLogHeight (B.freeFrequency D (e i)) ≤ (M + C) ^ C := by
  obtain ⟨a, _, hfree⟩ := exists_adapted_free_degree_rank_model s
  let K₀ : Polynomial ℕ := Polynomial.C (2 * s + 1) * Polynomial.X + 1
  let A₀ := (K₀ + Polynomial.C a) ^ a
  let T₀ := Polynomial.X + A₀
  let V₀ := ((T₀ + 3) ^ (6 * s + 2) + T₀ + 2) ^ 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (A₀ + (T₀ + V₀ + 2) ^ 4)
  refine ⟨C, hC, ?_⟩
  intro r N _ b p q P M W out H R D B hM hbM
  let K := ((2 * s + 1 : ℕ) : ℝ) * M + 1
  let A := (K + a) ^ a
  let T := M + A
  let V := ((T + 3) ^ (6 * s + 2) + T + 2) ^ 4
  let Z := T + V
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hT : 0 ≤ T := add_nonneg hM hA
  have hMT : M ≤ T := le_add_of_nonneg_right hA
  have hAT : A ≤ T := le_add_of_nonneg_left hM
  have hTZ : T ≤ Z := le_add_of_nonneg_right (by dsimp [V]; positivity)
  have hVZ : V ≤ Z := le_add_of_nonneg_left hT
  have hZ : 0 ≤ Z := hT.trans hTZ
  have hcost : A + (Z + 2) ^ 4 ≤ (M + C) ^ C := by
    simpa [K₀, A₀, T₀, V₀, K, A, T, V, Z, Polynomial.eval₂_pow] using hbudget M hM
  have hAC : A ≤ (M + C) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (Z + 2) ^ 4)).trans hcost
  have hZC : (Z + 2) ^ 4 ≤ (M + C) ^ C := (le_add_of_nonneg_left hA).trans hcost
  have hdim : (W.dim : ℝ) ≤ M := W.complexity.1.1.trans hbM
  have hX : (Fintype.card D.CoefficientAlphabet : ℝ) ≤ K := by
    calc
      _ ≤ (2 : ℝ) * s * W.dim := by exact_mod_cast D.coefficientAlphabet_card
      _ ≤ (2 : ℝ) * s * M := mul_le_mul_of_nonneg_left hdim (by positivity)
      _ ≤ (2 : ℝ) * s * M + (M + 1) := le_add_of_nonneg_right (by linarith only [hM])
      _ = K := by dsimp [K]; push_cast; ring
  obtain ⟨hd, e, _, htail, hc, htree, e₀, he₀, hd₀, S, hS, hSH⟩ :=
    hfree D.CoefficientAlphabet r W.rank.filtration.rank_le_degree
      D.coefficientWeight D.coefficientWeight_pos K hK hX
  have htail' : ∀ j, ∃ c, D.coefficientFreeFiltration.associatedDegree.layer j = basisTail e c := by
    intro j
    obtain ⟨c, _, hc⟩ := htail j 0
    exact ⟨c, hc⟩
  obtain ⟨ω, hω⟩ := D.coefficientFreeFiltration.associatedDegree.exists_weights_of_tails e htail'
  have hmatrix (i j) : rationalLogHeight (W.model.basis.repr (B.freeEvaluation D (e j)) i) ≤ V := by
    have h := FreeDegreeRankLieAlgebra.lift_basis_matrix_logHeight W.rank.filtration
      D.coefficientWeight D.coefficientWeight_pos (B.generator D) (B.generator_mem_layer D)
      e₀ he₀ e W.model.basis S hS hT (hd₀.trans hAT)
      (by simpa only [Fintype.card_fin] using hdim.trans hMT)
      (fun i j => (hSH i j).trans hAT)
      (fun i j k => (W.complexity.1.2.2.1 i j k).trans (hbM.trans hMT))
      (fun x i => (B.generator_height D x i).trans hMT) i j
    rw [LinearMap.toMatrix_apply] at h
    exact h
  refine ⟨e, ω, hω, D.coefficientFreeFiltration.associatedDegree.adaptedBasis_weight_le_step e ω hω,
    hd.trans hAC, (fun i j k => (hc i j k).trans hAC), ?_, ?_⟩
  · intro x i
    exact (htree (FreeNilpotentLieAlgebra.of D.CoefficientAlphabet s x)
      (FreeNilpotentLieAlgebra.of_mem_treeGenerators D.CoefficientAlphabet s hs x) i).trans hAC
  · intro i
    have h := rational_functional_value_logHeight W.model.basis W.vertical.frequency hZ
      (by simpa only [Fintype.card_fin] using hdim.trans (hMT.trans hTZ))
      (fun j => (W.vertical.height j).trans (hbM.trans (hMT.trans hTZ)))
      (B.freeEvaluation D (e i)) (fun j => (hmatrix j i).trans hVZ)
    exact h.trans hZC

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (e : Basis (Fin (finrank ℚ D.CoefficientFreeLieAlgebra)) ℚ D.CoefficientFreeLieAlgebra)
  {Q : ℝ} (F : FreeCoordinateFrame e Q)

include F

theorem exists_commonFreeSpan_basis (hs : 1 ≤ s) (d : Fin s) :
    ∃ c : Basis (Fin (finrank ℚ (D.commonFreeSpan d))) ℚ (D.commonFreeSpan d),
      ∀ a i, rationalLogHeight (e.repr (c a : D.CoefficientFreeLieAlgebra) i) ≤ Q :=
  exists_submodule_basis_of_spanning_logHeight e _
    (fun a => D.coefficientFreeGenerator (Sum.inl ⟨d, a⟩)) rfl
    (fun a i => F.generator_height hs (Sum.inl ⟨d, a⟩) i)

theorem exists_dependentFreeSpan_basis (hs : 1 ≤ s) (d : Fin s) :
    ∃ c : Basis (Fin (finrank ℚ (D.dependentFreeSpan d))) ℚ (D.dependentFreeSpan d),
      ∀ a i, rationalLogHeight (e.repr (c a : D.CoefficientFreeLieAlgebra) i) ≤ Q :=
  exists_submodule_basis_of_spanning_logHeight e _
    (fun a => D.coefficientFreeGenerator (Sum.inr ⟨d, a⟩)) rfl
    (fun a i => F.generator_height hs (Sum.inr ⟨d, a⟩) i)

theorem exists_coefficientFreeSpan_basis (hs : 1 ≤ s) (d : Fin s) :
    ∃ c : Basis (Fin (finrank ℚ (D.coefficientFreeSpan d))) ℚ (D.coefficientFreeSpan d),
      ∀ a i, rationalLogHeight (e.repr (c a : D.CoefficientFreeLieAlgebra) i) ≤ Q := by
  let v := Sum.elim (fun a => D.coefficientFreeGenerator (Sum.inl ⟨d, a⟩))
    (fun a => D.coefficientFreeGenerator (Sum.inr ⟨d, a⟩))
  have hspan : Submodule.span ℚ (Set.range v) = D.coefficientFreeSpan d := by
    dsimp only [v]
    rw [span_range_sumElim]
    rfl
  apply exists_submodule_basis_of_spanning_logHeight e _ v hspan
  intro a i
  cases a with
  | inl a => exact F.generator_height hs (Sum.inl ⟨d, a⟩) i
  | inr a => exact F.generator_height hs (Sum.inr ⟨d, a⟩) i

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeDependentRepresentativeFamily
noncomputable section
namespace OAI

section

namespace Erdos3

open Module RationalFilteredNilmanifold

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_dependent_coordinate_family (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {κ : Type*} {r N : ℕ} [NeZero N] {p : ℝ} {F : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p F), (∀ x, ‖F x‖ ≤ 1) →
      ∀ (c : Basis κ ℚ W.family.L) (τ : κ → ℕ)
        (hG : ∀ j, W.family.rank.filtration.associatedDegree.layer j =
          Submodule.span ℚ (c '' {i | j ≤ τ i})),
        Real.exp ((p + C) ^ C) ≤ N →
        let α : Fin s → Unit →₀ ℕ := fun d => Finsupp.single () (d.val + 1)
        ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)) (q P : ℝ),
          H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧
          p ≤ q ∧ q ≤ P ∧ P ≤ (p + C) ^ C ∧
          ∃ (R : NativeRankRelation W.family out H q q) (D : R.CommonData P)
            (A : D.SparseAnchors) (h₀ : ZMod N),
            h₀ ∈ A.shifts ∧ A.shifts ⊆ W.shifts ∧
            Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (A.shifts.card : ℝ) ∧
            ∃ m : Fin s → ℕ, (∀ d, m d ≤ W.family.dim) ∧
              ∃ f : ∀ d, Basis (Fin (m d)) ℚ
                (W.family.L ⧸ W.family.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) (α d)) 2),
                (∀ d i j, rationalLogHeight
                  ((f d).repr ((W.family.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) (α d)) 2).mkQ
                    (W.family.model.basis j)) i) ≤ (p + C) ^ C) ∧
                ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
                  (∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator ∣ n) ∧
                  ∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s), ∀ h ∈ A.shifts,
                    ∃ e u : Fin (m d) → ℝ,
                      ‖e‖ ≤ Real.exp ((p + C) ^ C) / monomialScale (fun _ : Unit => (N : ℝ)) (α d) ∧
                      u ∈ realDenominatorGrid n ∧
                      W.family.nativeCoefficientCoordinates hs c τ hG (α d) (f d) h -
                          W.family.nativeCoefficientCoordinates hs c τ hG (α d) (f d) h₀ - e - u ∈
                        realRationalCoordinateSpan (fourDependentProjection
                          (D.coordinateSpace ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩ (f d))) ∧
                      ∃ z ∈ (fourDependentProjection
                          (D.horizontal ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩)).baseChange ℝ,
                        W.family.rank.filtration.realHigherHorizontalCoordinates
                            (Finsupp.weight (fun _ : Unit => 1) (α d)) (f d)
                            (W.family.horizontalCoefficient hs c τ hG (α d) h -
                              W.family.horizontalCoefficient hs c τ hG (α d) h₀ - z) = e + u := by
  obtain ⟨a, _, hcommon⟩ := exists_native_common_rank_relation s hs
  obtain ⟨b, _, hdegrees⟩ := exists_native_degree_approximation_bound s hs
  obtain ⟨C, hC, hbudget⟩ := exists_native_dependent_selection_budget a b
  refine ⟨C, hC, ?_⟩
  intro κ r N _ p F W hF c τ hG hN α
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  let P₀ := (p + a) ^ a
  let P := (P₀ + 2) ^ 3 + 2 * P₀
  have hP₀ : 0 ≤ P₀ := by dsimp only [P₀]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hP₀P : P₀ ≤ P := by
    have hc : 0 ≤ (P₀ + 2) ^ 3 := by positivity
    dsimp only [P]
    linarith
  obtain ⟨hP₀C, h2PC, hdegreeC⟩ := hbudget p hp
  have hPC : P ≤ (p + C) ^ C := by linarith
  obtain ⟨out, H, q, hHW, hH, hshort, _, hpq, hqP₀, R, ⟨D₀⟩⟩ :=
    hcommon W hF ((Real.exp_le_exp.mpr hP₀C).trans hN)
  obtain ⟨D, l, _, _, hl, hlbound, hdenom⟩ := D₀.exists_common_projected_denominator hP₀
  have hqP : q ≤ P := hqP₀.trans hP₀P
  have hpP : p ≤ P := hpq.trans hqP
  have hlP : (l : ℝ) ≤ Real.exp P := by
    apply hlbound.trans
    apply Real.exp_le_exp.mpr
    dsimp only [P]
    linarith
  obtain ⟨A⟩ := D.exists_sparse_anchors
  obtain ⟨h₀, hh₀⟩ := A.nonempty
  obtain ⟨m, hm, f, hf, n, hn, hnB, hln, happrox⟩ := hdegrees A h₀ hh₀
    (hp.trans hpq) hP hpP hqP c τ hG l hl hlP hdenom
    ((Real.exp_le_exp.mpr hdegreeC).trans hN)
  refine ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPC, R, D, A, h₀,
    hh₀, A.shifts_subset.trans hHW, ?_, m, hm, f, (fun d i j => (hf d i j).trans hdegreeC),
    n, hn, hnB.trans (Real.exp_le_exp.mpr hdegreeC), ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h2PC))
      (Nat.cast_nonneg _)).trans A.density
  · intro t ht
    rw [hdenom t ht]
    exact hln
  · intro d hd h hh
    obtain ⟨e, u, he, hu, hres⟩ := happrox d hd h hh
    obtain ⟨z, hz, hcoords⟩ := D.exists_native_dependent_remainder hs c τ hG (α d) hd (f d) h h₀ e u hres
    refine ⟨e, u, ?_, hu, hres, z, hz, hcoords⟩
    have hscale : 0 < monomialScale (fun _ : Unit => (N : ℝ)) (α d) :=
      monomialScale_pos _ (fun _ => by exact_mod_cast NeZero.pos N) (α d)
    exact he.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hdegreeC) hscale.le)

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_dependent_representative_family (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {κ : Type*} {r N : ℕ} [NeZero N] {p : ℝ} {F : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p F), (∀ x, ‖F x‖ ≤ 1) →
      ∀ (c : Basis κ ℚ W.family.L) (τ : κ → ℕ)
        (hG : ∀ j, W.family.rank.filtration.associatedDegree.layer j =
          Submodule.span ℚ (c '' {i | j ≤ τ i})),
        Real.exp ((p + C) ^ C) ≤ N →
        let α : Fin s → Unit →₀ ℕ := fun d => Finsupp.single () (d.val + 1)
        ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)) (q P : ℝ),
          H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧
          p ≤ q ∧ q ≤ P ∧ P ≤ (p + C) ^ C ∧
          ∃ (R : NativeRankRelation W.family out H q q) (D : R.CommonData P)
            (A : D.SparseAnchors) (h₀ : ZMod N),
            h₀ ∈ A.shifts ∧ A.shifts ⊆ W.shifts ∧
            Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (A.shifts.card : ℝ) ∧
            ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              (∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator ∣ n) ∧
              ∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s), ∀ h ∈ A.shifts,
                ∃ E Q : (W.family.rank.filtration.layer
                    (Finsupp.weight (fun _ : Unit => 1) (α d)) 1).baseChange ℝ,
                  ‖(W.family.model.basis.baseChange ℝ).equivFun E.val‖ ≤
                    Real.exp ((p + C) ^ C) / monomialScale (fun _ : Unit => (N : ℝ)) (α d) ∧
                  (W.family.model.basis.baseChange ℝ).equivFun Q.val ∈ realDenominatorGrid n ∧
                  W.family.horizontalCoefficient hs c τ hG (α d) h -
                      W.family.horizontalCoefficient hs c τ hG (α d) h₀ -
                      W.family.rank.filtration.realHorizontalMap
                        (Finsupp.weight (fun _ : Unit => 1) (α d)) E -
                      W.family.rank.filtration.realHorizontalMap
                        (Finsupp.weight (fun _ : Unit => 1) (α d)) Q ∈
                    (fourDependentProjection (D.horizontal
                      ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩)).baseChange ℝ := by
  obtain ⟨a, _, hfamily⟩ := exists_native_dependent_coordinate_family s hs
  obtain ⟨C, hC, hbudget⟩ := exists_native_horizontal_lift_budget s a
  refine ⟨C, hC, ?_⟩
  intro κ r N _ p F W hF c τ hG hN α
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  let B := (p + a) ^ a
  let L := (B + 3) ^ 4
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hBL : B ≤ L := by
    have h := le_power_budget (p := B + 1) (by linarith) (by decide : 1 ≤ 4)
    have heq : B + 1 + 2 = B + 3 := by ring
    rw [heq] at h
    exact (by linarith : B ≤ B + 1).trans h
  obtain ⟨hBC, hcut, hslow, hden⟩ := hbudget p hp
  obtain ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPB, R, D, A, h₀,
      hh₀, hAW, hdensity, k, hk, f, hf, n, hn, hnB, hproj, happrox⟩ :=
    hfamily W hF c τ hG ((Real.exp_le_exp.mpr hBC).trans hN)
  have hpB : p ≤ B := hpq.trans (hqP.trans hPB)
  have hdegree (d : Fin s) : Finsupp.weight (fun _ : Unit => 1) (α d) = d.val + 1 := by
    simp only [α, Finsupp.weight_single, smul_eq_mul, mul_one]
  have hd (d : Fin s) : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s := by
    rw [hdegree]
    omega
  have hpos (d : Fin s) : 1 ≤ Finsupp.weight (fun _ : Unit => 1) (α d) := by
    rw [hdegree]
    omega
  have hnonzero (d : Fin s) : α d ≠ 0 := by
    simp only [α, ne_eq, Finsupp.single_eq_zero, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, not_false_eq_true]
  have hrep (d : Fin s) := W.family.rank.exists_controlled_horizontal_representatives
    ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le (hd d)⟩ (hpos d) hB
    (W.family.complexity.mono W.family.rank hpB) (hk d) (f d) (hf d) hn hnB
    (fun _ : Unit => (N : ℝ)) (fun _ => (Real.exp_le_exp.mpr hcut).trans hN)
  choose m hm hmB hnm hsolve using hrep
  let M₀ := ∏ d, m d
  have hM₀ : 0 < M₀ := Finset.prod_pos (fun d _ => hm d)
  have hM₀B : (M₀ : ℝ) ≤ Real.exp ((s : ℝ) * (L + ((L + 2) ^ 3 + (L + 2) ^ 36))) := by
    calc
      _ = ∏ d, (m d : ℝ) := by rw [Nat.cast_prod]
      _ ≤ ∏ _d : Fin s, Real.exp (L + ((L + 2) ^ 3 + (L + 2) ^ 36)) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun d _ => hmB d)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hmM₀ (d : Fin s) : m d ∣ M₀ := Finset.dvd_prod_of_mem m (Finset.mem_univ d)
  have hnM : n ∣ n * M₀ := dvd_mul_right _ _
  have hmM (d : Fin s) : m d ∣ n * M₀ := (hmM₀ d).trans (dvd_mul_left _ _)
  refine ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPB.trans hBC,
    R, D, A, h₀, hh₀, hAW, ?_, n * M₀, Nat.mul_pos hn hM₀, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hBC))
      (Nat.cast_nonneg _)).trans hdensity
  · calc
      ((n * M₀ : ℕ) : ℝ) ≤ Real.exp B *
          Real.exp ((s : ℝ) * (L + ((L + 2) ^ 3 + (L + 2) ^ 36))) := by
        rw [Nat.cast_mul]
        exact mul_le_mul hnB hM₀B (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (B + s * (L + ((L + 2) ^ 3 + (L + 2) ^ 36))) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hden
  · intro t ht
    exact (hproj t ht).trans hnM
  · intro d hd' h hh
    obtain ⟨e, u, he, hu, _, z, hz, hcoords⟩ := happrox d hd' h hh
    have hscale : 0 < monomialScale (fun _ : Unit => (N : ℝ)) (α d) :=
      monomialScale_pos _ (fun _ => by exact_mod_cast NeZero.pos N) (α d)
    obtain ⟨E, Q, _, _, hres, hE, hQ⟩ := hsolve d (α d) (hnonzero d)
      (W.family.horizontalCoefficient hs c τ hG (α d) h)
      (W.family.horizontalCoefficient hs c τ hG (α d) h₀) z e u hcoords
      (he.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hBL) hscale.le)) hu
    refine ⟨E, Q, ?_, realDenominatorGrid_subset_of_dvd (hm d) (hmM d) hQ, ?_⟩
    · exact hE.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hslow) hscale.le)
    · rw [hres]
      exact hz

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CommonAnchorPolynomialCorrections
noncomputable section
namespace OAI

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

namespace DegreeRankLieFiltration

theorem positiveUnivariate_horizontal_mem {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s r : ℕ} (F : DegreeRankLieFiltration L s r)
    (v : ∀ d : Fin s,
      (F.layer (Finsupp.weight (fun _ : Unit => 1) (Finsupp.single () (d.val + 1))) 1).baseChange ℝ) :
    positiveUnivariate (fun d => (v d).val) ∈
      F.realification.associatedDegree.adaptedLieSubalgebra (fun _ : Unit => 1) := by
  apply positiveUnivariate_coefficients_mem
  intro d
  change (v d).val ∈
    (F.layer (Finsupp.weight (fun _ : Unit => 1) (Finsupp.single () (d.val + 1))) 0).baseChange ℝ
  rw [F.rank_zero_eq_one]
  exact (v d).property

end DegreeRankLieFiltration

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_dependent_polynomial_corrections (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {κ : Type*} {r N : ℕ} [NeZero N] {p : ℝ} {F : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p F), (∀ x, ‖F x‖ ≤ 1) →
      ∀ (c : Basis κ ℚ W.family.L) (τ : κ → ℕ)
        (hG : ∀ j, W.family.rank.filtration.associatedDegree.layer j =
          Submodule.span ℚ (c '' {i | j ≤ τ i})),
        Real.exp ((p + C) ^ C) ≤ N →
        let α : Fin s → Unit →₀ ℕ := fun d => Finsupp.single () (d.val + 1)
        ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)) (q P : ℝ),
          H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧
          p ≤ q ∧ q ≤ P ∧ P ≤ (p + C) ^ C ∧
          ∃ (R : NativeRankRelation W.family out H q q) (D : R.CommonData P)
            (A : D.SparseAnchors) (h₀ : ZMod N),
            h₀ ∈ A.shifts ∧ A.shifts ⊆ W.shifts ∧
            Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (A.shifts.card : ℝ) ∧
            ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              (∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator ∣ n) ∧
              ∀ h ∈ A.shifts, ∃ E Q : W.family.rank.filtration.realification.associatedDegree.adaptedLieSubalgebra
                  (fun _ : Unit => 1),
                coefficients E.val 0 = 0 ∧ coefficients Q.val 0 = 0 ∧
                CoefficientBound (W.family.model.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
                  (Real.exp ((p + C) ^ C)) E.val ∧
                CoefficientGrid (W.family.model.basis.baseChange ℝ) n Q.val ∧
                ∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s),
                  ∃ e u : (W.family.rank.filtration.layer
                      (Finsupp.weight (fun _ : Unit => 1) (α d)) 1).baseChange ℝ,
                    coefficients E.val (α d) = e.val ∧ coefficients Q.val (α d) = u.val ∧
                    W.family.horizontalCoefficient hs c τ hG (α d) h -
                        W.family.horizontalCoefficient hs c τ hG (α d) h₀ -
                        W.family.rank.filtration.realHorizontalMap
                          (Finsupp.weight (fun _ : Unit => 1) (α d)) e -
                        W.family.rank.filtration.realHorizontalMap
                          (Finsupp.weight (fun _ : Unit => 1) (α d)) u ∈
                      (fourDependentProjection (D.horizontal
                        ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩)).baseChange ℝ := by
  obtain ⟨C, hC, hfamily⟩ := exists_native_dependent_representative_family s hs
  refine ⟨C, hC, ?_⟩
  intro κ r N _ p F W hF c τ hG hN α
  classical
  obtain ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPC, R, D, A, h₀,
      hh₀, hAW, hdensity, n, hn, hnC, hproj, hrep⟩ := hfamily W hF c τ hG hN
  refine ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPC, R, D, A, h₀,
    hh₀, hAW, hdensity, n, hn, hnC, hproj, ?_⟩
  intro h hh
  have hd (d : Fin s) : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s := by
    simpa only [α, Finsupp.weight_single, smul_eq_mul, mul_one] using Nat.succ_le_of_lt d.isLt
  choose e u he hu hres using (fun d => hrep d (hd d) h hh)
  let E := positiveUnivariate (fun d => (e d).val)
  let Q := positiveUnivariate (fun d => (u d).val)
  refine ⟨⟨E, W.family.rank.filtration.positiveUnivariate_horizontal_mem e⟩,
    ⟨Q, W.family.rank.filtration.positiveUnivariate_horizontal_mem u⟩,
    positiveUnivariate_zero _, positiveUnivariate_zero _, ?_, ?_, ?_⟩
  · exact positiveUnivariate_coefficientBound (W.family.model.basis.baseChange ℝ)
      (fun d => (e d).val) (fun _ : Unit => (N : ℝ))
      (fun _ => by exact_mod_cast NeZero.pos N) (Real.exp_nonneg _) he
  · exact positiveUnivariate_coefficientGrid (W.family.model.basis.baseChange ℝ)
      (fun d => (u d).val) n hu
  · intro d hd'
    exact ⟨e d, u d, positiveUnivariate_coefficient _ d, positiveUnivariate_coefficient _ d, hres d⟩

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData.SparseAnchors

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
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} {D : R.CommonData P}

theorem exists_anchor_polynomial_corrections
    (A : D.SparseAnchors) (h₀ : ZMod N) (hh₀ : h₀ ∈ A.shifts)
    (hs : 1 ≤ s) (hp : 0 ≤ p) (hP : 0 ≤ P)
    (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (n : ℕ) (hdenom : ∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator ∣ n) :
    let α : Fin s → Unit →₀ ℕ := fun d => Finsupp.single () (d.val + 1)
    ∃ E Q : W.rank.filtration.realification.associatedDegree.adaptedLieSubalgebra (fun _ : Unit => 1),
      coefficients E.val 0 = 0 ∧ coefficients Q.val 0 = 0 ∧
      CoefficientBound (W.model.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
        (Real.exp ((P + 3) ^ 2 + (s : ℝ) * p)) E.val ∧
      CoefficientGrid (W.model.basis.baseChange ℝ) n Q.val ∧
      ∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s),
        ∃ e u : (W.rank.filtration.layer (Finsupp.weight (fun _ : Unit => 1) (α d)) 1).baseChange ℝ,
          coefficients E.val (α d) = e.val ∧ coefficients Q.val (α d) = u.val ∧
          W.horizontalCoefficient hs c τ hG (α d) h₀ -
              W.rank.filtration.realHorizontalMap (Finsupp.weight (fun _ : Unit => 1) (α d)) e -
              W.rank.filtration.realHorizontalMap (Finsupp.weight (fun _ : Unit => 1) (α d)) u ∈
            (fourFirstProjection (D.horizontal
              ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩)).baseChange ℝ := by
  intro α
  obtain ⟨e, u, he, hu, hres⟩ := A.exists_anchor_representative_corrections h₀ hh₀ hs hp hP c τ hG n hdenom
  have hd (d : Fin s) : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s := by
    simpa only [α, Finsupp.weight_single, smul_eq_mul, mul_one] using Nat.succ_le_of_lt d.isLt
  let E := positiveUnivariate (fun d => (e (α d)).val)
  let Q := positiveUnivariate (fun d => (u (α d)).val)
  refine ⟨⟨E, W.rank.filtration.positiveUnivariate_horizontal_mem (fun d => e (α d))⟩,
    ⟨Q, W.rank.filtration.positiveUnivariate_horizontal_mem (fun d => u (α d))⟩,
    positiveUnivariate_zero _, positiveUnivariate_zero _, ?_, ?_, ?_⟩
  · exact positiveUnivariate_coefficientBound (W.model.basis.baseChange ℝ)
      (fun d => (e (α d)).val) (fun _ : Unit => (N : ℝ))
      (fun _ => by exact_mod_cast NeZero.pos N) (Real.exp_nonneg _) (fun d => he (α d) (hd d))
  · exact positiveUnivariate_coefficientGrid (W.model.basis.baseChange ℝ)
      (fun d => (u (α d)).val) n (fun d => hu (α d))
  · intro d hd'
    exact ⟨e (α d), u (α d), positiveUnivariate_coefficient _ d,
      positiveUnivariate_coefficient _ d, hres (α d) hd'⟩

end Erdos3.NativeRankRelation.CommonData.SparseAnchors

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CommonCoefficientBasisBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem coefficientSpaceBasisBudget_bound :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → coefficientSpaceBasisBudget p ≤ (p + C) ^ C := by
  let S (x : Polynomial ℕ) := x + x * ((x + 2) ^ 7 + x)
  let B (x : Polynomial ℕ) := S (x + (x + (x + 3) ^ 7 + 2) ^ 4 + 1)
  let D (x : Polynomial ℕ) := B (x + S (4 * x + 1))
  let R : Polynomial ℕ := ((Polynomial.X + 1 + (Polynomial.X + 3) ^ 7 + 2) ^ 9 +
    Polynomial.X + 4) ^ 4
  let H : Polynomial ℕ := Polynomial.X + Polynomial.X * (R + 1 + (Polynomial.X + 3) ^ 7)
  let A : Polynomial ℕ := Polynomial.X + 4 * Polynomial.X + H + (Polynomial.X + 3) ^ 7 + 1
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (B (A + (A + 2) ^ 4 + D A))
  refine ⟨C, hC, fun p hp => ?_⟩
  have h := hbound p hp
  simpa [S, B, D, R, H, A, coefficientSpaceBasisBudget, coefficientSpaceInputBudget,
    dependentCoordinateBudget, preimageBasisBudget, sparseGeneratorBudget,
    horizontalCoordinateBudget, refiltrationCoordinateBudget, Polynomial.eval₂_pow] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.NativeRankPolynomialFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

open VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r n : ℕ}
  {E : RationalFilteredNilmanifold L s n} (T : E.DegreeRankStructure r)

theorem polynomialOrbit_mul_coefficient_sub_mem_rank_two
    (hs : 1 ≤ s) (w : σ → ℕ) (α : σ →₀ ℕ)
    (g h : E.filtration.realification.PolynomialOrbit w) :
    coefficients (g * h).log α - (coefficients g.log α + coefficients h.log α) ∈
      (T.filtration.layer (Finsupp.weight w α) 2).baseChange ℝ := by
  have hh := T.filtration.realification.polynomialOrbit_mul_coefficient_sub_mem_rank_two
    hs w α (T.orbitEquiv w g) (T.orbitEquiv w h)
  rw [← map_mul, T.orbitEquiv_log, T.orbitEquiv_log, T.orbitEquiv_log] at hh
  exact hh

theorem exists_polynomialOrbit_factorization_rank_two
    (hs : 1 ≤ s) (w : σ → ℕ) (α : ι → σ →₀ ℕ)
    (g ε A U ρ : E.filtration.realification.PolynomialOrbit w)
    (hg : E.filtration.realification.polynomialOrbitEval w 0 g = 1)
    (hε : E.filtration.realification.polynomialOrbitEval w 0 ε = 1)
    (hA : E.filtration.realification.polynomialOrbitEval w 0 A = 1)
    (hU : E.filtration.realification.polynomialOrbitEval w 0 U = 1)
    (hρ : E.filtration.realification.polynomialOrbitEval w 0 ρ = 1)
    (hcoeff : ∀ i, coefficients g.log (α i) -
      (coefficients ε.log (α i) + coefficients A.log (α i) +
        coefficients U.log (α i) + coefficients ρ.log (α i)) ∈
          (T.filtration.layer (Finsupp.weight w (α i)) 2).baseChange ℝ) :
    ∃ K : E.filtration.realification.PolynomialOrbit w,
      E.filtration.realification.polynomialOrbitEval w 0 K = 1 ∧ ε * A * K * U * ρ = g ∧
      ∀ i, coefficients K.log (α i) ∈
        (T.filtration.layer (Finsupp.weight w (α i)) 2).baseChange ℝ := by
  obtain ⟨K, hK0, hprod, hK⟩ := T.filtration.realification.exists_polynomialOrbit_factorization_rank_two
    hs w α (T.orbitEquiv w g) (T.orbitEquiv w ε) (T.orbitEquiv w A)
    (T.orbitEquiv w U) (T.orbitEquiv w ρ)
    ((T.orbitEquiv_eval w g 0).trans hg) ((T.orbitEquiv_eval w ε 0).trans hε)
    ((T.orbitEquiv_eval w A 0).trans hA) ((T.orbitEquiv_eval w U 0).trans hU)
    ((T.orbitEquiv_eval w ρ 0).trans hρ) (by
      intro i
      change coefficients (T.orbitEquiv w g).log (α i) -
        (coefficients (T.orbitEquiv w ε).log (α i) + coefficients (T.orbitEquiv w A).log (α i) +
          coefficients (T.orbitEquiv w U).log (α i) + coefficients (T.orbitEquiv w ρ).log (α i)) ∈
        (T.filtration.layer (Finsupp.weight w (α i)) 2).baseChange ℝ
      simpa only [T.orbitEquiv_log] using hcoeff i)
  let K' := (T.orbitEquiv w).symm K
  have hK'eq : T.orbitEquiv w K' = K := (T.orbitEquiv w).apply_symm_apply K
  have hK'log : K'.log = K.log := by
    rw [← hK'eq, T.orbitEquiv_log]
  refine ⟨K', ?_, ?_, ?_⟩
  · have hh := T.orbitEquiv_eval w K' 0
    rw [hK'eq] at hh
    exact hh.symm.trans hK0
  · apply (T.orbitEquiv w).injective
    simpa only [map_mul, hK'eq] using hprod
  · intro i
    rw [hK'log]
    exact hK i

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankTwoOrbitTree
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

open VectorPolynomial
open scoped TensorProduct

theorem top_tree_product_rank_two
    {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r n : ℕ}
    {E : RationalFilteredNilmanifold L s n} (T : E.DegreeRankStructure r) (hs : 1 ≤ s)
    (A K U : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hK : ∀ d : Fin s, coefficients K.log (Finsupp.single () (d.val + 1)) ∈
      (T.filtration.layer (d.val + 1) 2).baseChange ℝ)
    (d : I → Fin s) (a : FreeMagma I)
    (hd : lieTreeWeight (fun i => (d i).val + 1) a = s) (hr : a.length = r) :
    lieTreeEval (fun i => coefficients (A * K * U).log (Finsupp.single () ((d i).val + 1))) a =
      lieTreeEval (fun i => coefficients A.log (Finsupp.single () ((d i).val + 1)) +
        coefficients U.log (Finsupp.single () ((d i).val + 1))) a := by
  have hmem (v : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)) (j : Fin s) :
      coefficients v.log (Finsupp.single () (j.val + 1)) ∈
        (T.filtration.layer (j.val + 1) 1).baseChange ℝ := by
    have h := (E.filtration.realification.adapted_iff_coefficients _ _).mp v.adapted
      (Finsupp.single () (j.val + 1))
    have h₀ : coefficients v.log (Finsupp.single () (j.val + 1)) ∈
        T.filtration.realification.associatedDegree.layer (j.val + 1) := by
      rw [T.real_associated]
      simpa only [Finsupp.weight_single, smul_eq_mul, mul_one] using h
    change coefficients v.log (Finsupp.single () (j.val + 1)) ∈
      (T.filtration.layer (j.val + 1) 0).baseChange ℝ at h₀
    rwa [T.filtration.rank_zero_eq_one] at h₀
  have hdiff (j : Fin s) :
      coefficients (A * K * U).log (Finsupp.single () (j.val + 1)) -
        (coefficients A.log (Finsupp.single () (j.val + 1)) +
          coefficients U.log (Finsupp.single () (j.val + 1))) ∈
        (T.filtration.layer (j.val + 1) 2).baseChange ℝ := by
    have h₁ := T.polynomialOrbit_mul_coefficient_sub_mem_rank_two hs
      (fun _ : Unit => 1) (Finsupp.single () (j.val + 1)) A K
    have h₂ := T.polynomialOrbit_mul_coefficient_sub_mem_rank_two hs
      (fun _ : Unit => 1) (Finsupp.single () (j.val + 1)) (A * K) U
    simp only [Finsupp.weight_single, smul_eq_mul, mul_one] at h₁ h₂
    convert ((T.filtration.layer (j.val + 1) 2).baseChange ℝ).add_mem
      (((T.filtration.layer (j.val + 1) 2).baseChange ℝ).add_mem h₂ h₁) (hK j) using 1
    abel
  exact T.filtration.realification.top_lieTreeEval_congr _ _
    (fun i => (d i).val + 1) (fun i => hmem _ (d i))
    (fun i => ((T.filtration.layer ((d i).val + 1) 1).baseChange ℝ).add_mem
      (hmem A (d i)) (hmem U (d i)))
    (fun i => hdiff (d i)) a hd hr

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FixedTwoShiftBranches
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_fixed_two_shift_branches {K : Type*} [Fintype K] {N : ℕ} [NeZero N]
    (H : Finset (ZMod N)) (hH : H.Nonempty) (h0 : ZMod N)
    (f : ZMod N → K → ℤ → ℂ) (R : K → ℤ → ℂ) {rho : ℝ} (hrho : 0 < rho)
    (hf : ∀ h ∈ H, ∀ k n, ‖f h k n‖ ≤ 1) (hR : ∀ k n, ‖R k n‖ ≤ 1)
    (hcorr : ∀ h ∈ H, ∀ k, rho ≤ ‖𝔼 x : ZMod N,
      f h k x.val * R k ((x + h).val : ℤ) * star (R k ((x + h0).val : ℤ))‖) :
    ∃ (branches : K → Bool × Bool) (S : Finset (ZMod N)), S ⊆ H ∧ S.Nonempty ∧
      Real.exp (-Real.log 4 * Fintype.card K) * H.card ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, ∀ k, ∃ a len : ℕ, 0 < len ∧ a + len ≤ N ∧
        2 * ((len : ℤ) - 1) < N ∧
        rho / 20 ≤ ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
          f h k n * R k (n + cyclicBranchOffset h (branches k).1) *
            star (R k (n + cyclicBranchOffset h0 (branches k).2))‖ ∧
        rho / 20 ≤ (len : ℝ) / N := by
  let rel : ZMod N → K → Bool × Bool → Prop := fun h k b =>
    ∃ a len : ℕ, 0 < len ∧ a + len ≤ N ∧ 2 * ((len : ℤ) - 1) < N ∧
      rho / 20 ≤ ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len),
        f h k n * R k (n + cyclicBranchOffset h b.1) * star (R k (n + cyclicBranchOffset h0 b.2))‖ ∧
      rho / 20 ≤ (len : ℝ) / N
  apply exists_large_fixed_choices H hH rel
  · intro h hh k
    obtain ⟨b, b0, a, len, hlen, hbound, hshort, hbias, hvol⟩ :=
      exists_two_shift_integer_interval (f h k) (R k) h h0 hrho (hf h hh k) (hR k) (hcorr h hh k)
    exact ⟨(b, b0), a, len, hlen, hbound, hshort, hbias, hvol⟩
  · rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    norm_num [Fintype.card_prod]

end Erdos3

end

end OAI
end

