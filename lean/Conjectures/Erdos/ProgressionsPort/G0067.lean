import Conjectures.Erdos.ProgressionsPort.G0064
import Conjectures.Erdos.ProgressionsPort.G0065

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.CoveredJetChart
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical

variable {m : ℕ} {O J B : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (B j)]
variable {n : Fin m → ℕ} (U : ∀ j, Submodule ℝ (J j → ℝ))

abbrev CoveredJetChartSource (O B : Fin m → Type*) (n : Fin m → ℕ) (d : ℕ) :=
  ∀ j, O j → (euclideanSubspace (U j) × (Fin (n j) → ℤ)) × (B j → ZMod d)

instance coveredJetChartSource_borel [∀ j, Fintype (O j)] (d : ℕ) [NeZero d] :
    BorelSpace (CoveredJetChartSource U O B n d) := by
  let : ∀ j, BorelSpace ((euclideanSubspace (U j) × (Fin (n j) → ℤ)) × (B j → ZMod d)) :=
    fun _ => inferInstance
  let : ∀ j, BorelSpace (O j → (euclideanSubspace (U j) × (Fin (n j) → ℤ)) × (B j → ZMod d)) :=
    fun _ => Pi.borelSpace
  exact Pi.borelSpace

variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (B j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

noncomputable def coveredJetChart : CoveredJetChartSource U O B n d → EuclideanJetLayers U O :=
  fun x j t => normalizedCoveredChart (euclideanSubspace (U j)) (b j) (hb j) (bW j) d (x j t)

def coveredJetSourceRegion (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j))) :
    Set (CoveredJetChartSource U O B n d) :=
  Set.univ.pi (fun j => Set.univ.pi (fun t =>
    (normalizedLatticePoint (euclideanSubspace (U j)) (b j) ⁻¹' Ω j t) ×ˢ Set.univ))

def coveredJetTargetRegion (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j))) :
    Set (EuclideanJetLayers U O) :=
  Set.univ.pi (fun j => Set.univ.pi (fun t =>
    quotientIntegerCover
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup d ⁻¹'
        normalizedChartRegion (euclideanSubspace (U j)) (b j) (hb j) (Ω j t)))

theorem coveredJetChart_continuous : Continuous (coveredJetChart (O := O) U b hb bW d) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro t
  exact (normalizedCoveredChart_continuous _ (b j) (hb j) (bW j) d).comp
    ((continuous_apply t).comp (continuous_apply j))

theorem coveredJetChart_injOn (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
    (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j)) :
    Set.InjOn (coveredJetChart U b hb bW d) (coveredJetSourceRegion U b d Ω) := by
  intro x hx y hy he
  funext j t
  exact normalizedCoveredChart_injOn _ (b j) (hb j) (bW j) d (hΩ j t)
    (hx j (Set.mem_univ j) t (Set.mem_univ t)) (hy j (Set.mem_univ j) t (Set.mem_univ t))
    (congrFun (congrFun he j) t)

theorem coveredJetChart_image (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j))) :
    coveredJetChart U b hb bW d '' coveredJetSourceRegion U b d Ω =
      coveredJetTargetRegion U b hb d Ω := by
  unfold coveredJetChart coveredJetSourceRegion coveredJetTargetRegion
  change Pi.map (fun j => Pi.map (fun _ : O j =>
    normalizedCoveredChart (euclideanSubspace (U j)) (b j) (hb j) (bW j) d)) '' _ = _
  rw [Set.piMap_image_univ_pi]
  simp_rw [Set.piMap_image_univ_pi, normalizedCoveredChart_image]

variable [∀ j, Fintype (O j)]

omit [∀ j, Fintype (B j)] [NeZero d] in
theorem coveredJetSourceRegion_measurable (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
    (hΩm : ∀ j t, MeasurableSet (Ω j t)) :
    MeasurableSet (coveredJetSourceRegion (B := B) U b d Ω) := by
  apply MeasurableSet.univ_pi
  intro j
  apply MeasurableSet.univ_pi
  intro t
  exact ((hΩm j t).preimage (normalizedLatticePoint_continuous _ (b j)).measurable).prod
    MeasurableSet.univ

theorem coveredJetChart_embedding (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
    (hΩm : ∀ j t, MeasurableSet (Ω j t))
    (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j)) :
    MeasurableEmbedding (fun x : coveredJetSourceRegion (B := B) U b d Ω =>
      coveredJetChart U b hb bW d x.val) := by
  let : ∀ j, PolishSpace ((euclideanSubspace (U j) × (Fin (n j) → ℤ)) × (B j → ZMod d)) :=
    fun _ => inferInstance
  let : ∀ j, PolishSpace (O j → (euclideanSubspace (U j) × (Fin (n j) → ℤ)) × (B j → ZMod d)) :=
    fun _ => by constructor
  let : PolishSpace (CoveredJetChartSource U O B n d) := by constructor
  exact ContinuousOn.measurableEmbedding (coveredJetSourceRegion_measurable U b d Ω hΩm)
    (coveredJetChart_continuous U b hb bW d).continuousOn
    (coveredJetChart_injOn U b hb bW d Ω hΩ)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoefficientDeckChartRecovery
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule

variable {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D))
variable (bW : Basis I ℤ (latticeSection (standardEuclideanLattice D) W))
variable (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W)

noncomputable def latticeDeckInteger (z : Fin n → ℤ) (w : I → ℤ) : D → ℤ :=
  (standardLatticeCoordinates W bW b hb).symm (Sum.elim z w)

theorem latticeDeckInteger_coordinates (z : Fin n → ℤ) (w : I → ℤ) :
    standardLatticeCoordinates W bW b hb (latticeDeckInteger W bW b hb z w) =
      Sum.elim z w := LinearEquiv.apply_symm_apply _ _

theorem latticeDeckInteger_reconstruction (z : Fin n → ℤ) (w : I → ℤ) :
    (standardEuclideanPoint D (latticeDeckInteger W bW b hb z w)).val +
        (standardLatticeIntegerLift W b hb z).val =
      (bW.equivFun.symm w).val.val := by
  have h := standardLatticeCoordinates_reconstruction W bW b hb
    (latticeDeckInteger W bW b hb z w)
  simpa only [latticeDeckInteger_coordinates, Sum.elim_inl, Sum.elim_inr] using h

theorem latticeDeckInteger_sum_zsmul {S : Type*} (s : Finset S) (a : S → ℤ)
    (z : S → Fin n → ℤ) (w : S → I → ℤ) :
    latticeDeckInteger W bW b hb (∑ i ∈ s, a i • z i) (∑ i ∈ s, a i • w i) =
      ∑ i ∈ s, a i • latticeDeckInteger W bW b hb (z i) (w i) := by
  apply (standardLatticeCoordinates W bW b hb).injective
  simp only [latticeDeckInteger_coordinates, map_sum, map_zsmul]
  funext i
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply]

theorem normalizedLatticePoint_linear_lift (x : W × (Fin n → ℤ)) :
    normalizedLatticePoint W b x = x.1.val +
      (Wᗮ.orthogonalProjectionOnto (standardLatticeIntegerLift W b hb x.2).val).val := by
  rw [normalizedLatticePoint_eq_sheet W b hb, standardLatticeIntegerLift_projection]
  unfold latticeSheetPoint
  rw [latticeBasisEquiv_synthesis]

theorem normalizedDeckPoint_identity (x : W × (Fin n → ℤ)) (w : I → ℤ) :
    (normalizedLatticeRepresentative W b hb x + (bW.equivFun.symm w).val).val =
      normalizedLatticePoint W b x +
        (standardEuclideanPoint D (latticeDeckInteger W bW b hb x.2 w)).val := by
  have hβ := latticeDeckInteger_reconstruction W bW b hb x.2 w
  have hs := W.starProjection_add_starProjection_orthogonal
    (standardLatticeIntegerLift W b hb x.2).val
  change (W.orthogonalProjectionOnto (standardLatticeIntegerLift W b hb x.2).val).val +
    (Wᗮ.orthogonalProjectionOnto (standardLatticeIntegerLift W b hb x.2).val).val = _ at hs
  rw [normalizedLatticePoint_linear_lift W b hb]
  change x.1.val - (W.orthogonalProjectionOnto (standardLatticeIntegerLift W b hb x.2).val).val +
    (bW.equivFun.symm w).val.val = _
  rw [← hs] at hβ
  rw [← hβ]
  abel

theorem normalizedCoverLift_add_deck (d : ℕ) (hd : 0 < d)
    (x : W × (Fin n → ℤ)) (w : I → ℤ) :
    normalizedCoverLift W b hb d x +
        (coverKernelBasisEquiv (latticeSection (standardEuclideanLattice D) W).toAddSubgroup
          bW d hd (integerResidueMap I d w)).val =
      QuotientAddGroup.mk' _ ((d : ℝ)⁻¹ •
        (normalizedLatticeRepresentative W b hb x + (bW.equivFun.symm w).val)) := by
  have hr : integerResidueMap I d w =
      latticeBasisResidue (latticeSection (standardEuclideanLattice D) W).toAddSubgroup
        bW d (bW.equivFun.symm w) := by
    change integerResidueMap I d w = integerResidueMap I d (bW.equivFun (bW.equivFun.symm w))
    rw [LinearEquiv.apply_symm_apply]
  rw [hr, coverKernelBasisEquiv_residue, coverLatticePoint_val, smul_add, map_add]
  rfl

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule

variable {K : Type*} [Fintype K] {m : ℕ} {J I E : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

noncomputable def coefficientSamplerAmbientPoint
    (x : CoefficientSamplerArrays (K := K) I n) : CoefficientAmbientIndex K J → ℝ :=
  fun a => normalizedLatticePoint (euclideanSubspace (U a.1.1)) (b a.1.1)
    (orthonormalMixedChart (o a.1.1) (mixedArrayRegroup _ _ _ (x a.1.1) a.1.2)) a.2

noncomputable def coefficientSamplerDeckInteger
    (x : CoefficientSamplerArrays (K := K) I n)
    (w : ∀ j, BoundedCoefficientExponent K (j.val + 1) → E j → ℤ) :
    CoefficientAmbientIndex K J → ℤ :=
  fun a => latticeDeckInteger (euclideanSubspace (U a.1.1)) (bW a.1.1) (b a.1.1) (hb a.1.1)
    (fun i => (x a.1.1).2 i a.1.2) (w a.1.1 a.1.2) a.2

omit [Fintype K] in
theorem canonicalCoefficientDeckSample_ambient_integer_chart
    (q : ℕ) (hq : 0 < q) (x : CoefficientSamplerArrays (K := K) I n)
    (w : ∀ j, BoundedCoefficientExponent K (j.val + 1) → E j → ℤ) :
    coefficientAmbientTorus U (canonicalCoefficientDeckSample U bW b hb o q hq x
      (fun j e => integerResidueMap (E j) q (w j e))) =
    fun a => (((coefficientSamplerAmbientPoint U b o x a +
      (coefficientSamplerDeckInteger U bW b hb x w a : ℝ)) / q : ℝ) : UnitAddCircle) := by
  funext a
  have he := canonicalCoefficientDeckSample_coordinate U bW b hb o q hq x
    (fun j e => integerResidueMap (E j) q (w j e)) a.1.1 a.1.2
  rw [normalizedCoverLift_add_deck] at he
  have he' := congrArg (euclideanSubspaceTorusEquiv (U a.1.1)) he
  rw [euclideanCoefficientEquiv_apply, AddEquiv.apply_symm_apply,
    euclideanSubspaceTorusEquiv_mk] at he'
  change subspaceAmbientTorus (U a.1.1) _ a.2 = _
  rw [he', subspaceAmbientTorus_mk]
  change (((q : ℝ)⁻¹ * _ : ℝ) : UnitAddCircle) = _
  apply congrArg (fun r : ℝ => (r : UnitAddCircle))
  rw [div_eq_inv_mul]
  congr 1
  exact congrArg (fun v : EuclideanSpace ℝ (J a.1.1) => v a.2)
    (normalizedDeckPoint_identity (euclideanSubspace (U a.1.1)) (bW a.1.1)
      (b a.1.1) (hb a.1.1) _ (w a.1.1 a.1.2))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped Classical
attribute [local irreducible] coefficientDeckKernelEquiv

variable {K : Type*} {m : ℕ} {J I E : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

theorem canonicalCoefficientDeckSample_residue_injective (q : ℕ) (hq : 0 < q)
    (x : CoefficientSamplerArrays (K := K) I n) :
    Function.Injective (canonicalCoefficientDeckSample U bW b hb o q hq x) := by
  intro r s h
  apply (coefficientDeckKernelEquiv U bW q hq).injective
  apply Subtype.ext
  exact add_left_cancel h

theorem canonicalCoefficientDeckSample_existsUnique_residue (q : ℕ) (hq : 0 < q)
    (x : CoefficientSamplerArrays (K := K) I n) (y : CoefficientTorus (K := K) U)
    (hy : quotientIntegerCover (coefficientIntegerLattice (K := K) U) q y =
      canonicalCoefficientSample U b hb o x) :
    ∃! r : CoefficientDeckResidues (K := K) E q,
      canonicalCoefficientDeckSample U bW b hb o q hq x r = y := by
  let z : (quotientIntegerCover (coefficientIntegerLattice (K := K) U) q).ker :=
    ⟨y - canonicalCoefficientCoverLift U b hb o q x, by
      change quotientIntegerCover (coefficientIntegerLattice (K := K) U) q
        (y - canonicalCoefficientCoverLift U b hb o q x) = 0
      rw [map_sub, hy, canonicalCoefficientCoverLift_projection U b hb o q hq, sub_self]⟩
  let r := (coefficientDeckKernelEquiv U bW q hq).symm z
  have hr : canonicalCoefficientDeckSample U bW b hb o q hq x r = y := by
    unfold canonicalCoefficientDeckSample
    change canonicalCoefficientCoverLift U b hb o q x +
      (coefficientDeckKernelEquiv U bW q hq ((coefficientDeckKernelEquiv U bW q hq).symm z)).val = y
    rw [AddEquiv.apply_symm_apply]
    change canonicalCoefficientCoverLift U b hb o q x +
      (y - canonicalCoefficientCoverLift U b hb o q x) = y
    abel
  exact ⟨r, hr, fun s hs => canonicalCoefficientDeckSample_residue_injective
    U bW b hb o q hq x (hs.trans hr.symm)⟩

theorem canonicalCoefficientSample_injOn_chart :
    Set.InjOn (canonicalCoefficientSample (K := K) U b hb o)
      {x | ∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (x j)} := by
  intro x hx y hy h
  have h' := congrArg (euclideanCoefficientEquiv U) h
  simp only [canonicalCoefficientSample, AddEquiv.apply_symm_apply] at h'
  funext j
  exact mixedArrayQuotient_injOn_chart (euclideanSubspace (U j)) (b j) (hb j) (o j)
    (hx j) (hy j) (congrFun h' j)

theorem canonicalCoefficientDeckSample_injOn_chart (q : ℕ) (hq : 0 < q) :
    Set.InjOn (fun z : CoefficientSamplerArrays (K := K) I n × CoefficientDeckResidues (K := K) E q =>
      canonicalCoefficientDeckSample U bW b hb o q hq z.1 z.2)
      {z | ∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (z.1 j)} := by
  rintro ⟨x, r⟩ hx ⟨y, s⟩ hy h
  have hp := congrArg (quotientIntegerCover (coefficientIntegerLattice (K := K) U) q) h
  simp only [canonicalCoefficientDeckSample_projection] at hp
  have hxy := canonicalCoefficientSample_injOn_chart U b hb o hx hy hp
  change x = y at hxy
  subst y
  have hrs := canonicalCoefficientDeckSample_residue_injective U bW b hb o q hq x h
  change r = s at hrs
  subst s
  rfl

theorem canonicalCoefficientDeckSample_injOn_smallAmbient (q : ℕ) (hq : 0 < q) :
    Set.InjOn (fun z : CoefficientSamplerArrays (K := K) I n × CoefficientDeckResidues (K := K) E q =>
      canonicalCoefficientDeckSample U bW b hb o q hq z.1 z.2)
      {z | ∀ a, |coefficientSamplerAmbientPoint U b o z.1 a| < 1/2} := by
  intro x hx y hy h
  apply canonicalCoefficientDeckSample_injOn_chart U bW b hb o q hq _ _ h
  · intro j e i
    exact hx ⟨⟨j, e⟩, i⟩
  · intro j e i
    exact hy ⟨⟨j, e⟩, i⟩

variable [Fintype K]

theorem canonicalCoefficientDeckSample_recover_nonzero
    (c w : ∀ j : Fin m, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
    (p : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)
    (q : ℕ) (hq : 0 < q) (y : CoefficientTorus (K := K) U)
    (hy : canonicalCoefficientDensity U b hb o c w p
      (quotientIntegerCover (coefficientIntegerLattice (K := K) U) q y) ≠ 0) :
    ∃! z : CoefficientSamplerArrays (K := K) I n × CoefficientDeckResidues (K := K) E q,
      canonicalCoefficientDeckSample U bW b hb o q hq z.1 z.2 = y ∧
      ∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (z.1 j) ∧
        mixedArraySupported (c j) (w j) (p j) (z.1 j) := by
  obtain ⟨x, hx, _⟩ := canonicalCoefficientDensity_recover_unique U b hb o c w p hy
  obtain ⟨r, hr, _⟩ := canonicalCoefficientDeckSample_existsUnique_residue U bW b hb o q hq x y hx.1.symm
  refine ⟨⟨x, r⟩, ⟨hr, hx.2⟩, ?_⟩
  intro z hz
  exact canonicalCoefficientDeckSample_injOn_chart U bW b hb o q hq
    (fun j => (hz.2 j).1) (fun j => (hx.2 j).1) (hz.1.trans hr.symm)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoveredJetReference
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Module Submodule
open scoped Classical

theorem normalizedCoveredReference_sigmaFinite {D R : Type*} [Fintype D] [Fintype R]
    {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ D))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)] (d : ℕ) [NeZero d] :
    SigmaFinite (normalizedCoveredReference (R := R) (n := n) W d) := by
  have hc : (ENNReal.ofReal (ZLattice.covolume
      (latticeSection (standardEuclideanLattice D) W)))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (ZLattice.covolume_pos _ volume)).ne'
  let : SigmaFinite ((ENNReal.ofReal (ZLattice.covolume
      (latticeSection (standardEuclideanLattice D) W)))⁻¹ •
        ((volume : Measure W).prod (Measure.count : Measure (Fin n → ℤ)))) :=
    ennreal_smul_sigmaFinite ((volume : Measure W).prod (Measure.count : Measure (Fin n → ℤ))) _ hc
  unfold normalizedCoveredReference
  infer_instance

namespace VectorPolynomial

variable {m : ℕ} {O J B : Fin m → Type*}
variable [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] [∀ j, Fintype (B j)]
variable {n : Fin m → ℕ} (U : ∀ j, Submodule ℝ (J j → ℝ))

noncomputable def coveredJetReference (d : ℕ) [NeZero d] :
    Measure (CoveredJetChartSource U O B n d) :=
  Measure.pi (fun j => Measure.pi (fun _ : O j =>
    normalizedCoveredReference (R := B j) (n := n j) (euclideanSubspace (U j)) d))

variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (B j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

theorem coveredJetReference_sigmaFinite :
    SigmaFinite (coveredJetReference (O := O) (B := B) (n := n) U d) := by
  let : ∀ j, SigmaFinite (normalizedCoveredReference (R := B j) (n := n j)
      (euclideanSubspace (U j)) d) := fun j => normalizedCoveredReference_sigmaFinite _ d
  unfold coveredJetReference
  infer_instance

theorem coveredJetChart_reference_map (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
    (hΩm : ∀ j t, MeasurableSet (Ω j t))
    (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j)) :
    ((coveredJetReference U d).restrict (coveredJetSourceRegion U b d Ω)).map
      (coveredJetChart U b hb bW d) =
    (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))).restrict
      (coveredJetChart U b hb bW d '' coveredJetSourceRegion U b d Ω) := by
  let : ∀ j, SigmaFinite (normalizedCoveredReference (R := B j) (n := n j)
      (euclideanSubspace (U j)) d) := fun j => normalizedCoveredReference_sigmaFinite _ d
  let : ∀ j, BorelSpace (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) :=
    fun _ => QuotientAddGroup.borelSpace
  let q := fun j => normalizedCoveredChart (euclideanSubspace (U j)) (b j) (hb j) (bW j) d
  have hq (j) : Measurable (q j) := (normalizedCoveredChart_continuous _ (b j) (hb j) (bW j) d).measurable
  unfold coveredJetReference coveredJetSourceRegion coveredJetChart
  refine piChart_reference_map
    (fun j => Measure.pi (fun _ : O j => normalizedCoveredReference (R := B j) (n := n j)
      (euclideanSubspace (U j)) d))
    (fun j => Measure.pi (fun _ : O j => ν j))
    (fun j (x : O j → (euclideanSubspace (U j) × (Fin (n j) → ℤ)) × (B j → ZMod d)) t => q j (x t))
    (fun j => Measurable.of_eval (fun t => (hq j).comp (measurable_pi_apply t))) _ ?_
  intro j
  refine piChart_reference_map
    (fun _ : O j => normalizedCoveredReference (R := B j) (n := n j) (euclideanSubspace (U j)) d)
    (fun _ : O j => ν j) (fun _ : O j => q j) (fun _ => hq j) _ ?_
  intro t
  exact normalizedCoveredChart_reference_map _ (b j) (hb j) (bW j) d (ν j) (hΩm j t) (hΩ j t)

theorem coveredJetChart_reference_region (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
    (hΩm : ∀ j t, MeasurableSet (Ω j t))
    (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j)) :
    ((coveredJetReference U d).restrict (coveredJetSourceRegion U b d Ω)).map
      (coveredJetChart U b hb bW d) =
    (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))).restrict
      (coveredJetTargetRegion U b hb d Ω) := by
  rw [coveredJetChart_reference_map U b hb bW d ν Ω hΩm hΩ, coveredJetChart_image]

theorem coveredJetChart_density_law (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
    (hΩm : ∀ j t, MeasurableSet (Ω j t))
    (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))
    (f : CoveredJetChartSource U O B n d → ℝ)
    (hf : ∀ x ∉ coveredJetSourceRegion U b d Ω, f x = 0) :
    (realDensityMeasure (coveredJetReference U d) f).map (coveredJetChart U b hb bW d) =
    realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j)))
      (restrictedChartDensity (coveredJetChart U b hb bW d) (coveredJetSourceRegion U b d Ω) 1 f) := by
  apply restrictedChartDensity_law _ (coveredJetChart_continuous U b hb bW d).measurable
    (coveredJetSourceRegion_measurable U b d Ω hΩm)
    (coveredJetChart_embedding U b hb bW d Ω hΩm hΩ) _ _ zero_le_one _ f hf
  simpa only [ENNReal.ofReal_one, one_smul] using
    coveredJetChart_reference_map U b hb bW d ν Ω hΩm hΩ

end VectorPolynomial

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoveredMixedArrayImage
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped BigOperators

variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K]
variable {m : ℕ} {O J I : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (root : K → ℤ) (D : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)

noncomputable def canonicalCoefficientJetValues (x : CoefficientSamplerArrays (K := K) I n) :
    EuclideanJetLayers U O := fun j r =>
  ∑ e, boundedCoefficientJetMatrix root D (j.val + 1) (rows j) r e •
    mixedArrayQuotient (euclideanSubspace (U j)) (b j) (hb j) (o j) (x j) e

theorem canonicalCoefficientSample_jets (x : CoefficientSamplerArrays (K := K) I n) :
    euclideanCoefficientJetMap U root D rows (canonicalCoefficientSample U b hb o x) =
      canonicalCoefficientJetValues U b hb o root D rows x := by
  funext j r
  change _ = ∑ e, boundedCoefficientJetMatrix root D (j.val + 1) (rows j) r e •
    mixedArrayQuotient (euclideanSubspace (U j)) (b j) (hb j) (o j) (x j) e
  simpa only [canonicalCoefficientSample, AddEquiv.apply_symm_apply] using
    euclideanCoefficientJetMap_apply U root D rows (canonicalCoefficientSample U b hb o x) j r

variable [∀ j, Fintype (O j)]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := K) U)]
variable [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
variable (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

include ν in
theorem canonicalCoefficientJetValues_law
    (c w : ∀ j : Fin m, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
    (p : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)
    (hw : ∀ j i e, 0 < w j i e)
    (hs : ∀ j e x, mixedCoefficientDensity (fun i => c j i e) (fun i => w j i e)
      (fun i => p j i e) x ≠ 0 → normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (orthonormalMixedChart (o j) x) ∈ standardLatticeSmallBox (J j)) :
    (Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j))).map
        (canonicalCoefficientJetValues U b hb o root D rows) =
      (realDensityMeasure μ (canonicalCoefficientDensity U b hb o c w p)).map
        (euclideanCoefficientJetMap U root D rows) := by
  have he : canonicalCoefficientJetValues U b hb o root D rows =
      euclideanCoefficientJetMap U root D rows ∘ canonicalCoefficientSample U b hb o :=
    funext (fun x => (canonicalCoefficientSample_jets U b hb o root D rows x).symm)
  rw [he, ← Measure.map_map (euclideanCoefficientJetMap_continuous U root D rows).measurable
    (canonicalCoefficientSample_measurable U b hb o),
    canonicalCoefficientDensity_law U b hb o c w p μ ν hw hs]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped BigOperators Matrix

variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K]
variable {m : ℕ} {O J I : Fin m → Type*} [∀ j, Fintype (O j)]
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (root : K → ℤ) (D : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)

noncomputable def canonicalCoefficientJetArrays
    (x : CoefficientSamplerArrays (K := K) I n) :
    ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ) := fun j =>
  mixedArrayIntegerImage (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)) (x j)

omit [Fintype α] [∀ j, Fintype (O j)] [∀ j, Fintype (I j)] in
theorem canonicalCoefficientJetArrays_integer
    (x : CoefficientSamplerArrays (K := K) I n) (j : Fin m) (z : Fin (n j)) :
    (canonicalCoefficientJetArrays root D rows x j).2 z =
      boundedCoefficientJetMatrix root D (j.val + 1) (rows j) *ᵥ (x j).2 z := rfl

omit [Fintype α] [∀ j, Fintype (O j)] [∀ j, Fintype (I j)] in
theorem canonicalCoefficientJetArrays_real
    (x : CoefficientSamplerArrays (K := K) I n) (j : Fin m) (i : I j) :
    (canonicalCoefficientJetArrays root D rows x j).1 i =
      (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)).map (Int.cast : ℤ → ℝ)
        *ᵥ (x j).1 i := rfl

omit [Fintype α] in
theorem canonicalCoefficientJetValues_eq_mixedImage
    (x : CoefficientSamplerArrays (K := K) I n) :
    canonicalCoefficientJetValues U b hb o root D rows x =
      fun j => mixedArrayQuotient (euclideanSubspace (U j)) (b j) (hb j) (o j)
        (canonicalCoefficientJetArrays root D rows x j) := by
  funext j r
  exact (mixedArrayIntegerImage_quotient _ (b j) (hb j) (o j)
    (boundedCoefficientJetMatrix root D (j.val + 1) (rows j)) (x j) r).symm

theorem canonicalCoefficientSample_mixed_jets
    (x : CoefficientSamplerArrays (K := K) I n) :
    euclideanCoefficientJetMap U root D rows (canonicalCoefficientSample U b hb o x) =
      fun j => mixedArrayQuotient (euclideanSubspace (U j)) (b j) (hb j) (o j)
        (canonicalCoefficientJetArrays root D rows x j) :=
  (canonicalCoefficientSample_jets U b hb o root D rows x).trans
    (canonicalCoefficientJetValues_eq_mixedImage U b hb o root D rows x)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := K) U)]
variable [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
variable (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

include ν in
theorem canonicalCoefficientJetArrays_quotient_law
    (c w : ∀ j : Fin m, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
    (p : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)
    (hw : ∀ j i e, 0 < w j i e)
    (hs : ∀ j e x, mixedCoefficientDensity (fun i => c j i e) (fun i => w j i e)
      (fun i => p j i e) x ≠ 0 → normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (orthonormalMixedChart (o j) x) ∈ standardLatticeSmallBox (J j)) :
    (Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j))).map
        (fun x j => mixedArrayQuotient (euclideanSubspace (U j)) (b j) (hb j) (o j)
          (canonicalCoefficientJetArrays root D rows x j)) =
      (realDensityMeasure μ (canonicalCoefficientDensity U b hb o c w p)).map
        (euclideanCoefficientJetMap U root D rows) := by
  have he := funext (canonicalCoefficientJetValues_eq_mixedImage U b hb o root D rows)
  rw [← he]
  exact canonicalCoefficientJetValues_law U b hb o root D rows μ ν c w p hw hs

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open Module Submodule
open scoped BigOperators Matrix

variable {D : Type*} [Fintype D] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W)

noncomputable def normalizedLatticeRepresentativeHom : (W × (Fin n → ℤ)) →+ W where
  toFun := normalizedLatticeRepresentative W b hb
  map_zero' := by simp [normalizedLatticeRepresentative]
  map_add' x y := by
    simp only [normalizedLatticeRepresentative, Prod.fst_add, Prod.snd_add,
      map_add, Submodule.coe_add]
    abel

theorem normalizedLatticeRepresentative_sum_zsmul {S : Type*} (s : Finset S)
    (a : S → ℤ) (x : S → W × (Fin n → ℤ)) :
    normalizedLatticeRepresentative W b hb (∑ i ∈ s, a i • x i) =
      ∑ i ∈ s, a i • normalizedLatticeRepresentative W b hb (x i) := by
  change normalizedLatticeRepresentativeHom W b hb _ = _
  simp only [map_sum, map_zsmul, normalizedLatticeRepresentativeHom,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk]

theorem normalizedCoverLift_sum_zsmul (d : ℕ) {S : Type*} (s : Finset S)
    (a : S → ℤ) (x : S → W × (Fin n → ℤ)) :
    normalizedCoverLift W b hb d (∑ i ∈ s, a i • x i) =
      ∑ i ∈ s, a i • normalizedCoverLift W b hb d (x i) := by
  have he (i) : (d : ℝ)⁻¹ • (a i • normalizedLatticeRepresentative W b hb (x i)) =
      a i • ((d : ℝ)⁻¹ • normalizedLatticeRepresentative W b hb (x i)) := smul_comm _ _ _
  simp only [normalizedCoverLift, normalizedLatticeRepresentative_sum_zsmul,
    Finset.smul_sum, he]
  change QuotientAddGroup.mk' _ (∑ i ∈ s, a i • ((d : ℝ)⁻¹ •
    normalizedLatticeRepresentative W b hb (x i))) = _
  simp only [map_sum, map_zsmul]
  rfl

namespace VectorPolynomial

variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K]
variable {m : ℕ} {O J I : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (I j)]
variable {ns : Fin m → ℕ} (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bs : ∀ j, Basis (Fin (ns j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hbs : ∀ j, span ℤ (Set.range (bs j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (root : K → ℤ) (A : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)

theorem canonicalCoefficientCoverLift_jets (d : ℕ)
    (x : CoefficientSamplerArrays (K := K) I ns) (j : Fin m) (t : O j) :
    euclideanCoefficientJetMap U root A rows (canonicalCoefficientCoverLift U bs hbs o d x) j t =
      normalizedCoverLift (euclideanSubspace (U j)) (bs j) (hbs j) d
        (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _
          (canonicalCoefficientJetArrays root A rows x j) t)) := by
  rw [euclideanCoefficientJetMap_apply]
  simp only [canonicalCoefficientCoverLift, AddEquiv.apply_symm_apply]
  rw [canonicalCoefficientJetArrays, mixedArrayIntegerImage_regroup,
    orthonormalMixedChart_sum_zsmul, normalizedCoverLift_sum_zsmul]

theorem canonicalCoefficientDeckSample_mixed_jets
    {B : Fin m → Type*} [∀ j, Fintype (B j)]
    (bW : ∀ j, Basis (B j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) (hd : 0 < d) (x : CoefficientSamplerArrays (K := K) I ns)
    (r : CoefficientDeckResidues (K := K) B d) (j : Fin m) (t : O j) :
    euclideanCoefficientJetMap U root A rows
        (canonicalCoefficientDeckSample U bW bs hbs o d hd x r) j t =
      normalizedCoverLift (euclideanSubspace (U j)) (bs j) (hbs j) d
        (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _
          (canonicalCoefficientJetArrays root A rows x j) t)) +
      (coverKernelBasisEquiv
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup
        (bW j) d hd (coefficientDeckJetMap root A rows d r j t)).val := by
  rw [canonicalCoefficientDeckSample_jets, canonicalCoefficientCoverLift_jets]

end VectorPolynomial

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.JetAxisCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} (O I : Fin m → Type*) (n : Fin m → ℕ)

def coefficientJetAxisEquiv :
    (∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) ≃ᵐ
      (∀ a : LayerSamplerAxis I n, CoefficientJetAxisRow O a) :=
  (MeasurableEquiv.piCongrRight (fun j =>
    (MeasurableEquiv.sumPiEquivProdPi (fun a : I j ⊕ Fin (n j) => CoefficientJetAxisRow O ⟨j, a⟩)).symm)).trans
      (MeasurableEquiv.piCurry (fun j (a : I j ⊕ Fin (n j)) => CoefficientJetAxisRow O ⟨j, a⟩)).symm

theorem coefficientJetAxisEquiv_real (x) (j : Fin m) (i : I j) :
    coefficientJetAxisEquiv O I n x ⟨j, Sum.inl i⟩ = (x j).1 i := rfl

theorem coefficientJetAxisEquiv_integer (x) (j : Fin m) (i : Fin (n j)) :
    coefficientJetAxisEquiv O I n x ⟨j, Sum.inr i⟩ = (x j).2 i := rfl

theorem canonicalCoefficientJetArrays_axis {α K : Type*} [DecidableEq α] [Fintype K]
    (root : K → ℤ) (A : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
    (x : CoefficientSamplerArrays (K := K) I n) (a : LayerSamplerAxis I n) :
    coefficientJetAxisEquiv O I n (canonicalCoefficientJetArrays root A rows x) a =
      coefficientJetAxisMap (fun j => boundedCoefficientJetMatrix root A (j.val + 1) (rows j)) a
        (coefficientAxisEquiv K I n x a) := by
  rcases a with ⟨j, i | i⟩ <;> rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.CoveredJetSampler
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Module Submodule
open scoped Classical Matrix

theorem mixedArrayIntegerImage_measurable {I Z J O : Type*} [Fintype J]
    (A : Matrix O J ℤ) :
    Measurable (mixedArrayIntegerImage (I := I) (Z := Z) A) := by
  unfold mixedArrayIntegerImage Matrix.mulVec dotProduct
  fun_prop

namespace VectorPolynomial

variable {m : ℕ} {O J I B : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

noncomputable def mixedCoveredJetCoordinates (d : ℕ)
    (p : (∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) ×
      (∀ j, O j → B j → ZMod d)) : CoveredJetChartSource U O B n d :=
  fun j t => (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (p.1 j) t), p.2 j t)

theorem mixedCoveredJetCoordinates_measurable (d : ℕ) :
    Measurable (mixedCoveredJetCoordinates (O := O) (B := B) (n := n) U o d) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro t
  exact ((orthonormalMixedChart (o j)).measurable.comp
    (((measurable_pi_apply t).comp (mixedArrayRegroup _ _ _).measurable).comp
      ((measurable_pi_apply j).comp measurable_fst))).prodMk
    ((measurable_pi_apply t).comp ((measurable_pi_apply j).comp measurable_snd))

variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K]
variable (root : K → ℤ) (A : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)

omit [∀ j, Fintype (I j)] [Fintype α] in
theorem canonicalCoefficientJetArrays_measurable :
    Measurable (canonicalCoefficientJetArrays (I := I) (n := n) root A rows) := by
  apply Measurable.of_eval
  intro j
  exact (mixedArrayIntegerImage_measurable
    (boundedCoefficientJetMatrix root A (j.val + 1) (rows j))).comp (measurable_pi_apply j)

variable [∀ j, Fintype (B j)]
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (B j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

theorem canonicalCoefficientDeckSample_chart (d : ℕ) [NeZero d]
    (x : CoefficientSamplerArrays (K := K) I n) (r : CoefficientDeckResidues (K := K) B d) :
    euclideanCoefficientJetMap U root A rows
      (canonicalCoefficientDeckSample U bW b hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) x r) =
    coveredJetChart U b hb bW d (mixedCoveredJetCoordinates U o d
      (canonicalCoefficientJetArrays root A rows x, coefficientDeckJetMap root A rows d r)) := by
  funext j t
  exact canonicalCoefficientDeckSample_mixed_jets U b hb o root A rows bW d
    (Nat.pos_of_ne_zero (NeZero.ne d)) x r j t

variable [∀ j, Fintype (O j)]

theorem canonicalCoefficientDeckSample_jet_law (d : ℕ) [NeZero d]
    (ρ : Measure (CoefficientSamplerArrays (K := K) I n)) [SFinite ρ] :
    (ρ.prod (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure).map
      (fun p => euclideanCoefficientJetMap U root A rows
        (canonicalCoefficientDeckSample U bW b hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) p.1 p.2)) =
    (realDensityMeasure
      ((ρ.map (canonicalCoefficientJetArrays root A rows)).prod
        (PMF.uniformOnFinite (∀ j, O j → B j → ZMod d)).toMeasure)
      (fun p => coefficientDeckJetDensity root A rows d p.2)).map
        (fun p => coveredJetChart U b hb bW d (mixedCoveredJetCoordinates U o d p)) := by
  have hF := canonicalCoefficientJetArrays_measurable (I := I) (n := n) root A rows
  have hR : Measurable (coefficientDeckJetMap (B := B) root A rows d) := measurable_of_finite _
  have hφ : Measurable (fun p => coveredJetChart U b hb bW d (mixedCoveredJetCoordinates U o d p)) :=
    (coveredJetChart_continuous (O := O) U b hb bW d).measurable.comp
      (mixedCoveredJetCoordinates_measurable (O := O) (B := B) (n := n) U o d)
  rw [← realDensityMeasure_prod_right _ _ _ (measurable_of_finite _),
    ← coefficientDeckJetDensity_law]
  rw [← PMF.toMeasure_map _ _ hR, Measure.map_prod_map _ _ hF hR,
    Measure.map_map hφ (hF.prodMap hR)]
  congr 1
  funext p
  exact canonicalCoefficientDeckSample_chart U o root A rows b hb bW d p.1 p.2

end VectorPolynomial

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MixedCoveredChart
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped Classical

abbrev MixedCoveredJetSource {m : ℕ} (I O E : Fin m → Type*) (n : Fin m → ℕ) (d : ℕ) :=
  (∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) × (∀ j, O j → E j → ZMod d)

variable {m : ℕ} {I O J E : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

noncomputable def mixedCoveredJetCoordinatesEquiv (d : ℕ) :
    MixedCoveredJetSource I O E n d ≃ CoveredJetChartSource U O E n d where
  toFun := mixedCoveredJetCoordinates U o d
  invFun z := (fun j => (mixedArrayRegroup (I j) (Fin (n j)) (O j)).symm
    (fun t => (orthonormalMixedChart (o j)).symm (z j t).1), fun j t => (z j t).2)
  left_inv z := by
    apply Prod.ext
    · funext j
      simp only [mixedCoveredJetCoordinates, MeasurableEquiv.symm_apply_apply]
    · rfl
  right_inv z := by
    funext j t
    simp only [mixedCoveredJetCoordinates, MeasurableEquiv.apply_symm_apply]

variable [∀ j, Fintype (E j)]
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

noncomputable def mixedCoveredJetChart : MixedCoveredJetSource I O E n d → EuclideanJetLayers U O :=
  fun z => coveredJetChart U b hb bW d (mixedCoveredJetCoordinates U o d z)

def mixedCoveredJetRegion (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j))) :
    Set (MixedCoveredJetSource I O E n d) :=
  mixedCoveredJetCoordinates U o d ⁻¹' coveredJetSourceRegion U b d Ω

theorem mixedCoveredJetChart_injOn (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
    (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j)) :
    Set.InjOn (mixedCoveredJetChart U o b hb bW d) (mixedCoveredJetRegion U o b d Ω) := by
  intro z hz w hw he
  apply (mixedCoveredJetCoordinatesEquiv U o d).injective
  exact coveredJetChart_injOn U b hb bW d Ω hΩ hz hw he

theorem mixedCoveredJetChart_image (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j))) :
    mixedCoveredJetChart U o b hb bW d '' mixedCoveredJetRegion U o b d Ω =
      coveredJetChart U b hb bW d '' coveredJetSourceRegion U b d Ω := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨mixedCoveredJetCoordinates U o d z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw⟩ := (mixedCoveredJetCoordinatesEquiv (O := O) (E := E) (n := n) U o d).surjective z
    refine ⟨w, ?_, ?_⟩
    · change mixedCoveredJetCoordinates U o d w ∈ coveredJetSourceRegion U b d Ω
      change mixedCoveredJetCoordinates U o d w = z at hw
      rwa [hw]
    · change coveredJetChart U b hb bW d (mixedCoveredJetCoordinates U o d w) = _
      exact congrArg (coveredJetChart U b hb bW d) hw

omit [∀ j, Fintype (E j)] [NeZero d] in
theorem mixedCoveredJetRegion_mono
    {Ω Ω' : ∀ j, O j → Set (EuclideanSpace ℝ (J j))}
    (hΩ : ∀ j t, Ω j t ⊆ Ω' j t) :
    mixedCoveredJetRegion (E := E) U o b d Ω ⊆ mixedCoveredJetRegion U o b d Ω' := by
  intro z hz j hj t ht
  exact ⟨hΩ j t (hz j hj t ht).1, (hz j hj t ht).2⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LayeredCoverSiteExtension
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable (q : ℕ) [NeZero q]

noncomputable def circleQuarterCover (a : ZMod q) (x : ℝ) : UnitAddCircle :=
  ZMod.toAddCircle a + ((x / q : ℝ) : UnitAddCircle)

theorem circleQuarterCover_zero (a : ZMod q) :
    circleQuarterCover q a 0 = ZMod.toAddCircle a := by
  simp only [circleQuarterCover, zero_div, AddCircle.coe_zero, add_zero]

theorem circleQuarterCover_dist (a : ZMod q) {x y : ℝ}
    (hx : |x| ≤ 1 / 4) (hy : |y| ≤ 1 / 4) :
    (q : ℝ) * dist (circleQuarterCover q a x) (circleQuarterCover q a y) = dist x y := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hxy : |x - y| ≤ 1 / 2 := by
    have htri : |x - y| ≤ |x| + |y| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
    linarith
  have hsmall : |(x - y) / q| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hq]
    exact (div_le_iff₀ hq).mpr (hxy.trans (by linarith))
  have hn : ‖(((x - y) / q : ℝ) : UnitAddCircle)‖ = |(x - y) / q| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr (by simpa using hsmall)
  unfold circleQuarterCover
  rw [dist_add_left, dist_eq_norm, ← AddCircle.coe_sub, ← sub_div, hn,
    abs_div, abs_of_pos hq, mul_div_cancel₀ _ hq.ne', Real.dist_eq]

theorem circleQuarterCover_center_dist (a : ZMod q) {x : ℝ} (hx : |x| ≤ 1 / 4) :
    (q : ℝ) * dist (circleQuarterCover q a x) (ZMod.toAddCircle a) ≤ 1 / 4 := by
  have h := circleQuarterCover_dist q a hx (by norm_num : |(0 : ℝ)| ≤ 1 / 4)
  rw [circleQuarterCover_zero, Real.dist_eq, sub_zero] at h
  exact h.le.trans hx

theorem circleQuarterCover_separated {a b : ZMod q} (hab : a ≠ b) {x y : ℝ}
    (hx : |x| ≤ 1 / 4) (hy : |y| ≤ 1 / 4) :
    (1 : ℝ) ≤ (2 * q) * dist (circleQuarterCover q a x) (circleQuarterCover q b y) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have ha := circleQuarterCover_center_dist q a hx
  have hb := circleQuarterCover_center_dist q b hy
  rw [dist_comm] at ha
  have ht : dist (ZMod.toAddCircle a) (ZMod.toAddCircle b) ≤
      dist (ZMod.toAddCircle a) (circleQuarterCover q a x) +
        dist (circleQuarterCover q a x) (circleQuarterCover q b y) +
          dist (circleQuarterCover q b y) (ZMod.toAddCircle b) := by
    linarith [dist_triangle (ZMod.toAddCircle a) (circleQuarterCover q a x) (ZMod.toAddCircle b),
      dist_triangle (circleQuarterCover q a x) (circleQuarterCover q b y) (ZMod.toAddCircle b)]
  have hs := CircleFourier.one_le_mul_dist_toAddCircle hab
  have hm := mul_le_mul_of_nonneg_left ht hq
  nlinarith

noncomputable def quarterCoverPoint {D : Type*} (a : D → ZMod q) (x : D → ℝ) :
    D → UnitAddCircle := fun i => circleQuarterCover q (a i) (x i)

theorem quarterCoverPoint_intCast {D : Type*} (a : D → ℤ) (x : D → ℝ) :
    quarterCoverPoint q (fun i => (a i : ZMod q)) x =
      fun i => ((((a i : ℝ) + x i) / q : ℝ) : UnitAddCircle) := by
  funext i
  change ZMod.toAddCircle (a i : ZMod q) + ((x i / q : ℝ) : UnitAddCircle) = _
  rw [ZMod.toAddCircle_intCast, ← AddCircle.coe_add, ← add_div]

theorem quarterCoverPoint_within {D : Type*} [Fintype D] (a : D → ZMod q) {x y : D → ℝ}
    (hx : ∀ i, |x i| ≤ 1 / 4) (hy : ∀ i, |y i| ≤ 1 / 4) :
    dist x y ≤ (q : ℝ) * dist (quarterCoverPoint q a x) (quarterCoverPoint q a y) := by
  apply (dist_pi_le_iff (mul_nonneg (Nat.cast_nonneg q) dist_nonneg)).mpr
  intro i
  calc
    dist (x i) (y i) = (q : ℝ) * dist (circleQuarterCover q (a i) (x i))
        (circleQuarterCover q (a i) (y i)) := (circleQuarterCover_dist q (a i) (hx i) (hy i)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (dist_le_pi_dist (quarterCoverPoint q a x) (quarterCoverPoint q a y) i) (Nat.cast_nonneg q)

theorem quarterCoverPoint_separated {D : Type*} [Fintype D] {a b : D → ZMod q} (hab : a ≠ b)
    {x y : D → ℝ} (hx : ∀ i, |x i| ≤ 1 / 4) (hy : ∀ i, |y i| ≤ 1 / 4) :
    (1 : ℝ) ≤ (2 * q) * dist (quarterCoverPoint q a x) (quarterCoverPoint q b y) := by
  obtain ⟨i, hi⟩ := not_forall.mp (fun h : ∀ i, a i = b i => hab (funext h))
  exact (circleQuarterCover_separated q hi (hx i) (hy i)).trans
    (mul_le_mul_of_nonneg_left
      (dist_le_pi_dist (quarterCoverPoint q a x) (quarterCoverPoint q b y) i) (by positivity))

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_quarter_cover_extension {D : Type*} [Fintype D] (q : ℕ) [NeZero q]
    (f : (D → ZMod q) → (D → ℝ) → ℂ) (L B : ℝ≥0)
    (hf : ∀ a, LipschitzWith L (f a)) (hb : ∀ a x, ‖f a x‖ ≤ B) :
    ∃ g : (D → UnitAddCircle) → ℂ,
      LipschitzWith (2 * max (L * q) (4 * B * q)) g ∧
      (∀ a x, (∀ i, |x i| ≤ 1 / 4) → g (quarterCoverPoint q a x) = f a x) ∧
      ∀ y, ‖g y‖ ≤ 2 * B := by
  obtain ⟨g, hg, hvalue, hbound⟩ := exists_bounded_extension_on_separated_charts
    (quarterCoverPoint (D := D) q) {x | ∀ i, |x i| ≤ 1 / 4}
    (q : ℝ≥0) (2 * q) L B
    (fun a x hx y hy => quarterCoverPoint_within q a hx hy)
    (by
      intro a b hab x hx y hy
      simpa using quarterCoverPoint_separated q hab hx hy)
    f (fun a => (hf a).lipschitzOnWith) (fun a x _ => hb a x)
  refine ⟨g, ?_, hvalue, hbound⟩
  have heq : 2 * B * (2 * (q : ℝ≥0)) = 4 * B * q := by ring
  simpa only [heq] using hg

theorem exists_integer_quarter_cover_extension {D : Type*} [Fintype D] (q : ℕ) [NeZero q]
    (f : (D → ZMod q) → (D → ℝ) → ℂ) (L B : ℝ≥0)
    (hf : ∀ a, LipschitzWith L (f a)) (hb : ∀ a x, ‖f a x‖ ≤ B) :
    ∃ g : (D → UnitAddCircle) → ℂ,
      LipschitzWith (2 * max (L * q) (4 * B * q)) g ∧ (∀ y, ‖g y‖ ≤ 2 * B) ∧
      ∀ (a : D → ℤ) (x : D → ℝ), (∀ i, |x i| ≤ 1 / 4) →
        g (fun i => ((((a i : ℝ) + x i) / q : ℝ) : UnitAddCircle)) = f (fun i => (a i : ZMod q)) x := by
  obtain ⟨g, hg, hvalue, hbound⟩ := exists_quarter_cover_extension q f L B hf hb
  refine ⟨g, hg, hbound, ?_⟩
  intro a x hx
  rw [← quarterCoverPoint_intCast]
  exact hvalue (fun i => (a i : ZMod q)) x hx

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_parametric_quarter_cover_extension
    {Y D : Type*} [PseudoMetricSpace Y] [Fintype D] (q : ℕ) [NeZero q]
    (f : (D → ZMod q) → Y × (D → ℝ) → ℂ) (L B : ℝ≥0)
    (hf : ∀ a, LipschitzWith L (f a)) (hb : ∀ a x, ‖f a x‖ ≤ B) :
    ∃ g : Y × (D → UnitAddCircle) → ℂ,
      LipschitzWith (2 * max (L * max 1 (q : ℝ≥0)) (4 * B * q)) g ∧
      (∀ a y x, (∀ i, |x i| ≤ 1 / 4) → g (y, quarterCoverPoint q a x) = f a (y, x)) ∧
      ∀ y, ‖g y‖ ≤ 2 * B := by
  let chart : (D → ZMod q) → Y × (D → ℝ) → Y × (D → UnitAddCircle) :=
    fun a p => (p.1, quarterCoverPoint q a p.2)
  let Q : Set (Y × (D → ℝ)) := {p | ∀ i, |p.2 i| ≤ 1 / 4}
  have hwithin (a : D → ZMod q) (x : Y × (D → ℝ)) (hx : x ∈ Q)
      (y : Y × (D → ℝ)) (hy : y ∈ Q) :
      dist x y ≤ (max 1 (q : ℝ≥0) : ℝ) * dist (chart a x) (chart a y) := by
    have hK1 : (1 : ℝ) ≤ (max 1 (q : ℝ≥0) : ℝ) := by
      exact_mod_cast le_max_left (1 : ℝ≥0) (q : ℝ≥0)
    have hKq : (q : ℝ) ≤ (max 1 (q : ℝ≥0) : ℝ) := by
      exact_mod_cast le_max_right (1 : ℝ≥0) (q : ℝ≥0)
    change max (dist x.1 y.1) (dist x.2 y.2) ≤
      (max 1 (q : ℝ≥0) : ℝ) * max (dist x.1 y.1)
        (dist (quarterCoverPoint q a x.2) (quarterCoverPoint q a y.2))
    apply max_le
    · calc
        dist x.1 y.1 ≤ max (dist x.1 y.1)
            (dist (quarterCoverPoint q a x.2) (quarterCoverPoint q a y.2)) := le_max_left _ _
        _ = 1 * max (dist x.1 y.1)
            (dist (quarterCoverPoint q a x.2) (quarterCoverPoint q a y.2)) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hK1 (le_trans dist_nonneg (le_max_left _ _))
    · exact (quarterCoverPoint_within q a hx hy).trans
        (mul_le_mul hKq (le_max_right _ _) dist_nonneg (by positivity))
  have hsep (a b : D → ZMod q) (hab : a ≠ b)
      (x : Y × (D → ℝ)) (hx : x ∈ Q) (y : Y × (D → ℝ)) (hy : y ∈ Q) :
      (1 : ℝ) ≤ (2 * (q : ℝ≥0) : ℝ≥0) * dist (chart a x) (chart b y) := by
    have h := quarterCoverPoint_separated q hab hx hy
    change (1 : ℝ) ≤ (2 * (q : ℝ)) * max (dist x.1 y.1)
      (dist (quarterCoverPoint q a x.2) (quarterCoverPoint q b y.2))
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  obtain ⟨g, hg, hvalue, hbound⟩ := exists_bounded_extension_on_separated_charts
    chart Q (max 1 q) (2 * q) L B hwithin hsep f
    (fun a => (hf a).lipschitzOnWith) (fun a x _ => hb a x)
  refine ⟨g, ?_, fun a y x hx => hvalue a (y, x) hx, hbound⟩
  have heq : 2 * B * (2 * (q : ℝ≥0)) = 4 * B * q := by ring
  simpa only [heq] using hg

theorem exists_parametric_integer_quarter_cover_extension
    {Y D : Type*} [PseudoMetricSpace Y] [Fintype D] (q : ℕ) [NeZero q]
    (f : (D → ZMod q) → Y × (D → ℝ) → ℂ) (L B : ℝ≥0)
    (hf : ∀ a, LipschitzWith L (f a)) (hb : ∀ a x, ‖f a x‖ ≤ B) :
    ∃ g : Y × (D → UnitAddCircle) → ℂ,
      LipschitzWith (2 * max (L * max 1 (q : ℝ≥0)) (4 * B * q)) g ∧
      (∀ y, ‖g y‖ ≤ 2 * B) ∧
      ∀ (a : D → ℤ) (y : Y) (x : D → ℝ), (∀ i, |x i| ≤ 1 / 4) →
        g (y, fun i => ((((a i : ℝ) + x i) / q : ℝ) : UnitAddCircle)) =
          f (fun i => (a i : ZMod q)) (y, x) := by
  obtain ⟨g, hg, hvalue, hbound⟩ := exists_parametric_quarter_cover_extension q f L B hf hb
  refine ⟨g, hg, hbound, ?_⟩
  intro a y x hx
  rw [← quarterCoverPoint_intCast]
  exact hvalue (fun i => (a i : ZMod q)) y x hx

end Erdos3

end

section

namespace Erdos3

open Module Submodule
open scoped BigOperators Matrix NNReal Classical

variable {D I : Type*} [Fintype D] [DecidableEq D] [Fintype I] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D))
variable (bW : Basis I ℤ (latticeSection (standardEuclideanLattice D) W))
variable (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
variable (q : ℕ) [NeZero q]

theorem exists_normalized_sheet_residue_map :
    ∃ r : (D → ZMod q) → (Fin n → ZMod q), ∀ (z : Fin n → ℤ) (w : I → ℤ),
      r (fun i => (latticeDeckInteger W bW b hb z w i : ZMod q)) = fun i => (z i : ZMod q) := by
  obtain ⟨A, _hA, hres⟩ := standardLatticeCoordinates_residue W bW b hb q
  refine ⟨fun a i => (integerResidueMatrix A q *ᵥ a) (Sum.inl i), ?_⟩
  intro z w
  funext i
  change (integerResidueMatrix A q *ᵥ
    integerResidueMap D q (latticeDeckInteger W bW b hb z w)) (Sum.inl i) = _
  rw [← hres, latticeDeckInteger_coordinates]
  rfl

omit [DecidableEq D] in
theorem exists_normalized_representative_offset (u : W) (x : W × (Fin n → ℤ))
    (hu : (QuotientAddGroup.mk u : W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) =
      normalizedLatticeQuotient W b hb x) :
    ∃ w : I → ℤ, normalizedLatticeRepresentative W b hb x + (bW.equivFun.symm w).val = u := by
  have hmem : u - normalizedLatticeRepresentative W b hb x ∈
      (latticeSection (standardEuclideanLattice D) W).toAddSubgroup :=
    QuotientAddGroup.eq_iff_sub_mem.mp (hu.trans (normalizedLatticeRepresentative_mk W b hb x).symm)
  let c : latticeSection (standardEuclideanLattice D) W := ⟨u - normalizedLatticeRepresentative W b hb x, hmem⟩
  refine ⟨bW.equivFun c, ?_⟩
  rw [LinearEquiv.symm_apply_apply]
  change _ + (u - _) = u
  abel

theorem exists_normalized_cover_site_extension
    (f : (Fin n → ZMod q) → (D → ℝ) → ℂ) (L B : ℝ≥0)
    (hf : ∀ a, LipschitzWith L (f a)) (hbound : ∀ a x, ‖f a x‖ ≤ B) :
    ∃ g : (D → UnitAddCircle) → ℂ,
      LipschitzWith (2 * max (L * q) (4 * B * q)) g ∧ (∀ y, ‖g y‖ ≤ 2 * B) ∧
      ∀ (x : W × (Fin n → ℤ)) (w : I → ℤ),
        (∀ i, |normalizedLatticePoint W b x i| ≤ 1 / 4) →
        g (fun i => (((normalizedLatticeRepresentative W b hb x + (bW.equivFun.symm w).val).val i /
          q : ℝ) : UnitAddCircle)) =
          f (fun i => (x.2 i : ZMod q)) (fun i => normalizedLatticePoint W b x i) := by
  obtain ⟨r, hr⟩ := exists_normalized_sheet_residue_map W bW b hb q
  obtain ⟨g, hg, hgb, hvalue⟩ := exists_integer_quarter_cover_extension q
    (fun a x => f (r a) x) L B (fun a => hf (r a)) (fun a x => hbound (r a) x)
  refine ⟨g, hg, hgb, ?_⟩
  intro x w hx
  have heq := hvalue (latticeDeckInteger W bW b hb x.2 w)
    (fun i => normalizedLatticePoint W b x i) hx
  rw [hr] at heq
  have hpoint : (fun i =>
      ((((latticeDeckInteger W bW b hb x.2 w i : ℝ) + normalizedLatticePoint W b x i) / q : ℝ) : UnitAddCircle)) =
      fun i => (((normalizedLatticeRepresentative W b hb x + (bW.equivFun.symm w).val).val i / q : ℝ) : UnitAddCircle) := by
    funext i
    have hi := congrArg (fun v : EuclideanSpace ℝ D => v i) (normalizedDeckPoint_identity W bW b hb x w)
    change (normalizedLatticeRepresentative W b hb x + (bW.equivFun.symm w).val).val i =
      normalizedLatticePoint W b x i + (latticeDeckInteger W bW b hb x.2 w i : ℝ) at hi
    rw [hi, add_comm (latticeDeckInteger W bW b hb x.2 w i : ℝ)]
  simpa only [hpoint] using heq

include bW in
theorem exists_normalized_quotient_cover_site_extension
    (f : (Fin n → ZMod q) → (D → ℝ) → ℂ) (L B : ℝ≥0)
    (hf : ∀ a, LipschitzWith L (f a)) (hbound : ∀ a x, ‖f a x‖ ≤ B) :
    ∃ g : (D → UnitAddCircle) → ℂ,
      LipschitzWith (2 * max (L * q) (4 * B * q)) g ∧ (∀ y, ‖g y‖ ≤ 2 * B) ∧
      ∀ (u : W) (x : W × (Fin n → ℤ)),
        (QuotientAddGroup.mk u : W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) =
          normalizedLatticeQuotient W b hb x →
        (∀ i, |normalizedLatticePoint W b x i| ≤ 1 / 4) →
        g (fun i => ((u.val i / q : ℝ) : UnitAddCircle)) =
          f (fun i => (x.2 i : ZMod q)) (fun i => normalizedLatticePoint W b x i) := by
  obtain ⟨g, hg, hgb, hvalue⟩ := exists_normalized_cover_site_extension W bW b hb q f L B hf hbound
  refine ⟨g, hg, hgb, ?_⟩
  intro u x hu hx
  obtain ⟨w, hw⟩ := exists_normalized_representative_offset W bW b hb u x hu
  simpa only [hw] using hvalue x w hx

end Erdos3

end

section

namespace Erdos3

open Module Submodule

theorem exists_covered_representative_offset
    {D E : Type*} [Fintype D] [Fintype E] {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ D))
    (bW : Basis E ℤ (latticeSection (standardEuclideanLattice D) W))
    (b : Basis (Fin n) ℝ Wᗮ)
    (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    (d : ℕ) [NeZero d] (u : W) (x : W × (Fin n → ℤ)) (r : E → ZMod d)
    (hu : (QuotientAddGroup.mk u : W ⧸
      (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) =
        normalizedCoveredChart W b hb bW d (x, r)) :
    ∃ w : E → ℤ, normalizedLatticeRepresentative W b hb x + (bW.equivFun.symm w).val =
        (d : ℝ) • u ∧ integerResidueMap E d w = r := by
  let Γ := (latticeSection (standardEuclideanLattice D) W).toAddSubgroup
  let e := coverKernelBasisEquiv Γ bW d (NeZero.pos d)
  have hp := congrArg (quotientIntegerCover Γ d) hu
  change quotientIntegerCover Γ d (QuotientAddGroup.mk' Γ u) =
    quotientIntegerCover Γ d (normalizedCoverLift W b hb d x + (e r).val) at hp
  rw [quotientIntegerCover_mk, map_add, (e r).property, add_zero,
    normalizedCoverLift_projection W b hb d (NeZero.pos d)] at hp
  obtain ⟨w, hw⟩ := exists_normalized_representative_offset W bW b hb ((d : ℝ) • u) x hp
  refine ⟨w, hw, ?_⟩
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have he := normalizedCoverLift_add_deck W bW b hb d (NeZero.pos d) x w
  rw [hw, smul_smul, inv_mul_cancel₀ hd0, one_smul] at he
  have hsum : normalizedCoverLift W b hb d x + (e (integerResidueMap E d w)).val =
      normalizedCoverLift W b hb d x + (e r).val := he.trans hu
  apply e.injective
  exact Subtype.ext (add_left_cancel hsum)

end Erdos3

end

section

namespace Erdos3

open Module Submodule
open scoped NNReal Classical

variable {M : Type*} [Fintype M] {D E : M → Type*}
variable [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (E j)]
variable {n : M → ℕ}
variable (W : ∀ j, Submodule ℝ (EuclideanSpace ℝ (D j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (D j)) (W j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (W j)ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (W j))
variable (q : ℕ) [NeZero q]

local notation "ambient" => (Σ j : M, D j)

include bW in
theorem exists_layered_cover_site_extension
    (f : (∀ j, Fin (n j) → ZMod q) → (ambient → ℝ) → ℂ) (L B : ℝ≥0)
    (hf : ∀ a, LipschitzWith L (f a)) (hbound : ∀ a x, ‖f a x‖ ≤ B) :
    ∃ g : (ambient → UnitAddCircle) → ℂ,
      LipschitzWith (2 * max (L * q) (4 * B * q)) g ∧ (∀ y, ‖g y‖ ≤ 2 * B) ∧
      ∀ (u : ∀ j, W j) (x : ∀ j, W j × (Fin (n j) → ℤ)),
        (∀ j, (QuotientAddGroup.mk (u j) : W j ⧸
          (latticeSection (standardEuclideanLattice (D j)) (W j)).toAddSubgroup) =
            normalizedLatticeQuotient (W j) (b j) (hb j) (x j)) →
        (∀ j i, |normalizedLatticePoint (W j) (b j) (x j) i| ≤ 1 / 4) →
        g (fun a => ((((u a.1).val a.2) / q : ℝ) : UnitAddCircle)) =
          f (fun j i => ((x j).2 i : ZMod q))
            (fun a => normalizedLatticePoint (W a.1) (b a.1) (x a.1) a.2) := by
  choose r hr using (fun j => exists_normalized_sheet_residue_map (W j) (bW j) (b j) (hb j) q)
  let R : (ambient → ZMod q) → (∀ j, Fin (n j) → ZMod q) :=
    fun a j => r j (fun i => a ⟨j, i⟩)
  let F := fun a v => f (R a) v
  obtain ⟨g, hg, hgb, hvalue⟩ := exists_integer_quarter_cover_extension q F L B
    (fun a => hf (R a)) (fun a v => hbound (R a) v)
  refine ⟨g, hg, hgb, ?_⟩
  intro u x hu hx
  choose w hw using (fun j => exists_normalized_representative_offset
    (W j) (bW j) (b j) (hb j) (u j) (x j) (hu j))
  let β : ambient → ℤ := fun a => latticeDeckInteger (W a.1) (bW a.1) (b a.1) (hb a.1)
    (x a.1).2 (w a.1) a.2
  let v : ambient → ℝ := fun a => normalizedLatticePoint (W a.1) (b a.1) (x a.1) a.2
  have hrβ : R (fun a => (β a : ZMod q)) = fun j i => ((x j).2 i : ZMod q) := by
    funext j
    exact hr j (x j).2 (w j)
  have heq := hvalue β v (fun a => hx a.1 a.2)
  change g (fun a => ((((β a : ℝ) + v a) / q : ℝ) : UnitAddCircle)) =
    f (R (fun a => (β a : ZMod q))) v at heq
  rw [hrβ] at heq
  have hpoint : (fun a => ((((β a : ℝ) + v a) / q : ℝ) : UnitAddCircle)) =
      fun a => ((((u a.1).val a.2) / q : ℝ) : UnitAddCircle) := by
    funext a
    rcases a with ⟨j, i⟩
    have h := normalizedDeckPoint_identity (W j) (bW j) (b j) (hb j) (x j) (w j)
    rw [hw j] at h
    have hi := congrArg (fun z : EuclideanSpace ℝ (D j) => z i) h
    change (u j).val i = v ⟨j, i⟩ + (β ⟨j, i⟩ : ℝ) at hi
    rw [hi, add_comm (β ⟨j, i⟩ : ℝ)]
  simpa only [hpoint] using heq

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.MixedCoveredIntegerReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule
open scoped BigOperators

variable {D Q : Type*} [Fintype D] [Fintype Q] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
variable (bW : Basis Q ℤ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup)
variable (d : ℕ) [NeZero d]

theorem normalizedCoveredChart_sum_zsmul {S : Type*} (s : Finset S)
    (a : S → ℤ) (x : S → W × (Fin n → ℤ)) (r : S → Q → ZMod d) :
    normalizedCoveredChart W b hb bW d (∑ i ∈ s, a i • x i, ∑ i ∈ s, a i • r i) =
      ∑ i ∈ s, a i • normalizedCoveredChart W b hb bW d (x i, r i) := by
  let Γ := (latticeSection (standardEuclideanLattice D) W).toAddSubgroup
  let e := coverKernelBasisEquiv Γ bW d (Nat.pos_of_ne_zero (NeZero.ne d))
  let deck : (Q → ZMod d) →+ W ⧸ Γ := (quotientIntegerCover Γ d).ker.subtype.comp e.toAddMonoidHom
  change normalizedCoverLift W b hb d (∑ i ∈ s, a i • x i) + deck (∑ i ∈ s, a i • r i) =
    ∑ i ∈ s, a i • (normalizedCoverLift W b hb d (x i) + deck (r i))
  rw [normalizedCoverLift_sum_zsmul]
  simp only [map_sum, map_zsmul, smul_add, Finset.sum_add_distrib]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {I O P J Q : Fin m → Type*} {n : Fin m → ℕ}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] [∀ j, Fintype (Q j)]

noncomputable def mixedCoveredJetIntegerImage (d : ℕ)
    (A : ∀ j, Matrix (P j) (O j) ℤ) (z : MixedCoveredJetSource I O Q n d) :
    MixedCoveredJetSource I P Q n d :=
  (fun j => mixedArrayIntegerImage (A j) (z.1 j),
    fun j t k => ∑ r, A j t r • z.2 j r k)

variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

theorem mixedCoveredJetIntegerImage_chart
    (A : ∀ j, Matrix (P j) (O j) ℤ) (z : MixedCoveredJetSource I O Q n d)
    (j : Fin m) (t : P j) :
    mixedCoveredJetChart U o b hb bW d (mixedCoveredJetIntegerImage d A z) j t =
      ∑ r, A j t r • mixedCoveredJetChart U o b hb bW d z j r := by
  change normalizedCoveredChart (euclideanSubspace (U j)) (b j) (hb j) (bW j) d
    (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (mixedArrayIntegerImage (A j) (z.1 j)) t),
      fun k => ∑ r, A j t r • z.2 j r k) = _
  rw [mixedArrayIntegerImage_regroup, orthonormalMixedChart_sum_zsmul]
  have hdeck : (fun k => ∑ r, A j t r • z.2 j r k) = ∑ r, A j t r • z.2 j r := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply]
  rw [hdeck]
  exact normalizedCoveredChart_sum_zsmul (euclideanSubspace (U j)) (b j) (hb j) (bW j) d
      Finset.univ (A j t) (fun r => orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (z.1 j) r))
      (z.2 j)

omit [∀ j, Fintype (Q j)] [NeZero d] in
theorem mixedCoveredJetIntegerImage_point
    (A : ∀ j, Matrix (P j) (O j) ℤ) (z : MixedCoveredJetSource I O Q n d)
    (j : Fin m) (t : P j) :
    normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (mixedCoveredJetCoordinates U o d (mixedCoveredJetIntegerImage d A z) j t).1 =
      ∑ r, A j t r • normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (mixedCoveredJetCoordinates U o d z j r).1 := by
  exact mixedArrayIntegerImage_point (euclideanSubspace (U j)) (b j) (o j) (A j) (z.1 j) t

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedCoveredRowReindex
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical

variable {m : ℕ} {O J I B : Fin m → Type*}
variable [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

noncomputable def mixedCoveredJetEquiv (d : ℕ) :
    ((∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) ×
      (∀ j, O j → B j → ZMod d)) ≃ᵐ CoveredJetChartSource U O B n d :=
  (dependentPiProd (Fin m)
    (fun j => (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))
    (fun j => O j → B j → ZMod d)).symm.trans
      (MeasurableEquiv.piCongrRight (fun j =>
        arrayResidueChart (O := O j) (Z := Fin (n j)) (R := B j → ZMod d) (o j)))

omit [∀ j, Fintype (O j)] in
theorem mixedCoveredJetEquiv_apply (d : ℕ)
    (p : (∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) ×
      (∀ j, O j → B j → ZMod d)) :
    mixedCoveredJetEquiv U o d p = mixedCoveredJetCoordinates U o d p := rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical BigOperators ENNReal

variable {m : ℕ} {O J I B : Fin m → Type*}
variable [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] [∀ j, Fintype (I j)]
variable [∀ j, Fintype (B j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

noncomputable def coveredJetArrayReference (d : ℕ) [NeZero d] :
    Measure ((∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) ×
      (∀ j, O j → B j → ZMod d)) :=
  (Measure.pi (fun j =>
    (ENNReal.ofReal (ZLattice.covolume
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))))⁻¹ ^
        Fintype.card (O j) • mixedArrayReference (I j) (Fin (n j)) (O j))).prod
    (PMF.uniformOnFinite (∀ j, O j → B j → ZMod d)).toMeasure

variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

theorem coveredJetArrayReference_eq_smul (d : ℕ) [NeZero d] :
    coveredJetArrayReference (O := O) (I := I) (B := B) (n := n) U d =
      (∏ j, (ENNReal.ofReal (ZLattice.covolume
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))))⁻¹ ^
          Fintype.card (O j)) •
        ((Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j))).prod
          (PMF.uniformOnFinite (∀ j, O j → B j → ZMod d)).toMeasure) := by
  unfold coveredJetArrayReference
  rw [pi_smul_finite _ _ (fun j => ENNReal.pow_ne_top
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (ZLattice.covolume_pos _ volume)).ne')),
    Measure.prod_smul_left]

theorem coveredJetArrayReference_sigmaFinite (d : ℕ) [NeZero d] :
    SigmaFinite (coveredJetArrayReference (O := O) (I := I) (B := B) (n := n) U d) := by
  let c := fun j => (ENNReal.ofReal (ZLattice.covolume
    (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))))⁻¹
  have hc (j) : c j ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (ZLattice.covolume_pos _ volume)).ne'
  let : ∀ j, SigmaFinite (c j ^ Fintype.card (O j) •
      mixedArrayReference (I j) (Fin (n j)) (O j)) := fun j =>
    ennreal_smul_sigmaFinite (mixedArrayReference (I j) (Fin (n j)) (O j)) _
      (ENNReal.pow_ne_top (hc j))
  unfold coveredJetArrayReference
  infer_instance

theorem mixedCoveredJetEquiv_measurePreserving
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))) (d : ℕ) [NeZero d] :
    MeasurePreserving (mixedCoveredJetEquiv (O := O) (B := B) (n := n) U o d)
      (coveredJetArrayReference U d) (coveredJetReference U d) := by
  let c := fun j => (ENNReal.ofReal (ZLattice.covolume
    (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))))⁻¹
  have hc (j) : c j ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (ZLattice.covolume_pos _ volume)).ne'
  let μ := fun j => c j ^ Fintype.card (O j) • mixedArrayReference (I j) (Fin (n j)) (O j)
  let ν := fun j => (PMF.uniformOnFinite (O j → B j → ZMod d)).toMeasure
  let : ∀ j, SigmaFinite (μ j) := fun j =>
    ennreal_smul_sigmaFinite (mixedArrayReference (I j) (Fin (n j)) (O j)) _
      (ENNReal.pow_ne_top (hc j))
  let : ∀ j, SigmaFinite (normalizedCoveredReference (R := B j) (n := n j)
      (euclideanSubspace (U j)) d) := fun j => normalizedCoveredReference_sigmaFinite _ d
  have h (j) : MeasurePreserving
      (arrayResidueChart (O := O j) (Z := Fin (n j)) (R := B j → ZMod d) (o j))
      ((μ j).prod (ν j)) (Measure.pi (fun _ : O j =>
        normalizedCoveredReference (R := B j) (n := n j) (euclideanSubspace (U j)) d)) := by
    simpa only [μ, ν, normalizedCoveredReference, uniformPMF_toMeasure_pi] using
      arrayResidueChart_measurePreserving (O := O j) (Z := Fin (n j)) (o j)
        (PMF.uniformOnFinite (B j → ZMod d)).toMeasure (c j) (hc j)
  have h₁ := (dependentPiProd_measurePreserving μ ν).symm
    (dependentPiProd (Fin m)
      (fun j => (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))
      (fun j => O j → B j → ZMod d))
  have h₂ := measurePreserving_pi (fun j => (μ j).prod (ν j))
    (fun j => Measure.pi (fun _ : O j =>
      normalizedCoveredReference (R := B j) (n := n j) (euclideanSubspace (U j)) d)) h
  change MeasurePreserving _ ((Measure.pi μ).prod
    (PMF.uniformOnFinite (∀ j, O j → B j → ZMod d)).toMeasure) (coveredJetReference U d)
  rw [uniformPMF_toMeasure_pi]
  exact h₂.comp h₁

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {O J I B : Fin m → Type*}
variable [∀ j, Fintype (O j)] [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

noncomputable def coveredJetArrayScale : ℝ :=
  ∏ j, (ZLattice.covolume
    (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))⁻¹ ^ Fintype.card (O j)

variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

theorem coveredJetArrayScale_pos : 0 < coveredJetArrayScale (O := O) U :=
  Finset.prod_pos (fun _ _ => pow_pos (inv_pos.mpr (ZLattice.covolume_pos _ volume)) _)

variable [∀ j, Fintype (I j)] [∀ j, Fintype (B j)] {n : Fin m → ℕ}

theorem coveredJetArrayReference_eq_real_smul (d : ℕ) [NeZero d] :
    coveredJetArrayReference (O := O) (I := I) (B := B) (n := n) U d =
      ENNReal.ofReal (coveredJetArrayScale (O := O) U) •
        ((Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j))).prod
          (PMF.uniformOnFinite (∀ j, O j → B j → ZMod d)).toMeasure) := by
  rw [coveredJetArrayReference_eq_smul]
  congr 1
  symm
  rw [coveredJetArrayScale, ENNReal.ofReal_prod_of_nonneg (fun j _ =>
    pow_nonneg (inv_nonneg.mpr (ZLattice.covolume_pos _ volume).le) _)]
  apply Finset.prod_congr rfl
  intro j _
  rw [ENNReal.ofReal_pow (inv_nonneg.mpr (ZLattice.covolume_pos _ volume).le),
    ENNReal.ofReal_inv_of_pos (ZLattice.covolume_pos _ volume)]

theorem coveredJetArrayReference_density (d : ℕ) [NeZero d]
    (f : ((∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) ×
      (∀ j, O j → B j → ZMod d)) → ℝ) :
    realDensityMeasure (coveredJetArrayReference U d)
      (fun x => f x / coveredJetArrayScale (O := O) U) =
    realDensityMeasure
      ((Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j))).prod
        (PMF.uniformOnFinite (∀ j, O j → B j → ZMod d)).toMeasure) f := by
  rw [coveredJetArrayReference_eq_real_smul,
    realDensityMeasure_smul_real _ _ (coveredJetArrayScale_pos U).le]
  congr 1
  funext x
  field_simp [(coveredJetArrayScale_pos (O := O) U).ne']

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open MeasureTheory Module Submodule
open scoped Classical ENNReal

theorem count_isOpenPosMeasure (X : Type*)
    [TopologicalSpace X] [MeasurableSpace X] [MeasurableSingletonClass X] :
    (Measure.count : Measure X).IsOpenPosMeasure := by
  constructor
  intro S _ hS
  obtain ⟨x, hx⟩ := hS
  apply ne_of_gt
  have h : (0 : ℝ≥0∞) < (Measure.count : Measure X) {x} := by simp
  exact h.trans_le (measure_mono (Set.singleton_subset_iff.mpr hx))

theorem uniformPMF_isOpenPosMeasure (X : Type*) [Fintype X] [Nonempty X]
    [TopologicalSpace X] [MeasurableSpace X] [MeasurableSingletonClass X] :
    (PMF.uniformOnFinite X).toMeasure.IsOpenPosMeasure := by
  constructor
  intro S _ hS
  obtain ⟨x, hx⟩ := hS
  apply ne_of_gt
  apply lt_of_lt_of_le _ (measure_mono (Set.singleton_subset_iff.mpr hx))
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), PMF.uniformOnFinite_apply]
  exact ENNReal.inv_pos.mpr (by simp)

theorem normalizedCoveredReference_isOpenPosMeasure {D B : Type*}
    [Fintype D] [Fintype B] {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ D))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)] (d : ℕ) [NeZero d] :
    (normalizedCoveredReference (R := B) (n := n) W d).IsOpenPosMeasure := by
  let : (PMF.uniformOnFinite (B → ZMod d)).toMeasure.IsOpenPosMeasure :=
    uniformPMF_isOpenPosMeasure _
  let : (Measure.count : Measure (Fin n → ℤ)).IsOpenPosMeasure := count_isOpenPosMeasure _
  let : ((volume : Measure W).prod (Measure.count : Measure (Fin n → ℤ))).IsOpenPosMeasure := inferInstance
  let : ((ENNReal.ofReal (ZLattice.covolume (latticeSection (standardEuclideanLattice D) W)))⁻¹ •
      ((volume : Measure W).prod (Measure.count : Measure (Fin n → ℤ)))).IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  unfold normalizedCoveredReference
  infer_instance

namespace VectorPolynomial

variable {m : ℕ} {O J I B : Fin m → Type*}
variable [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (B j)]
variable {n : Fin m → ℕ} (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

omit [∀ j, Fintype (O j)] [∀ j, Fintype (B j)] in
theorem mixedCoveredJetEquiv_continuous (d : ℕ) :
    Continuous (mixedCoveredJetEquiv (O := O) (B := B) (n := n) U o d) := by
  change Continuous (fun p : ((∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) ×
      (∀ j, O j → B j → ZMod d)) => fun (j : Fin m) (t : O j) =>
    ((orthonormalChart (o j) (fun i => (p.1 j).1 i t), fun i => (p.1 j).2 i t), p.2 j t))
  fun_prop

omit [∀ j, Fintype (O j)] [∀ j, Fintype (B j)] in
theorem mixedCoveredJetEquiv_symm_continuous (d : ℕ) :
    Continuous (mixedCoveredJetEquiv (O := O) (B := B) (n := n) U o d).symm := by
  change Continuous (fun x : CoveredJetChartSource U O B n d =>
    (fun (j : Fin m) => (fun i (t : O j) => (orthonormalChart (o j)).symm (x j t).1.1 i,
      fun i t => (x j t).1.2 i), fun j t => (x j t).2))
  fun_prop

omit [∀ j, Fintype (B j)] in
theorem coveredJetSourceRegion_isOpen
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ) (d : ℕ)
    (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j))) (hΩ : ∀ j t, IsOpen (Ω j t)) :
    IsOpen (coveredJetSourceRegion (B := B) U b d Ω) := by
  apply isOpen_set_pi Set.finite_univ
  intro j _
  apply isOpen_set_pi Set.finite_univ
  intro t _
  exact ((hΩ j t).preimage (normalizedLatticePoint_continuous _ (b j))).prod isOpen_univ

theorem coveredJetReference_isOpenPosMeasure
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (d : ℕ) [NeZero d] :
    (coveredJetReference (O := O) (B := B) (n := n) U d).IsOpenPosMeasure := by
  let : ∀ j, (normalizedCoveredReference (R := B j) (n := n j) (euclideanSubspace (U j)) d).IsOpenPosMeasure :=
    fun j => normalizedCoveredReference_isOpenPosMeasure _ d
  let : ∀ j, SigmaFinite (normalizedCoveredReference (R := B j) (n := n j) (euclideanSubspace (U j)) d) :=
    fun j => normalizedCoveredReference_sigmaFinite _ d
  unfold coveredJetReference
  infer_instance

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule _root_.Set
open scoped Classical BigOperators

variable {m : ℕ} {I O O' E J : Fin m → Type*} {n : Fin m → ℕ}
variable (e : ∀ j, O' j ≃ O j)

noncomputable def mixedCoveredRowsReindex (d : ℕ) :
    MixedCoveredJetSource I O E n d ≃ MixedCoveredJetSource I O' E n d where
  toFun z := (fun j => (fun i t => (z.1 j).1 i (e j t), fun i t => (z.1 j).2 i (e j t)),
    fun j t => z.2 j (e j t))
  invFun z := (fun j => (fun i t => (z.1 j).1 i ((e j).symm t), fun i t => (z.1 j).2 i ((e j).symm t)),
    fun j t => z.2 j ((e j).symm t))
  left_inv z := by simp only [Equiv.apply_symm_apply]
  right_inv z := by simp only [Equiv.symm_apply_apply]

variable [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))

noncomputable def euclideanJetRowsReindex : EuclideanJetLayers U O ≃ᵐ EuclideanJetLayers U O' :=
  MeasurableEquiv.piCongrRight (fun j =>
    (MeasurableEquiv.piCongrLeft (fun _ : O j => euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) (e j)).symm)

variable [∀ j, Fintype (O j)] [∀ j, Fintype (O' j)]

theorem euclideanJetRowsReindex_measurePreserving
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, SigmaFinite (ν j)] :
    MeasurePreserving (euclideanJetRowsReindex e U)
      (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j)))
      (Measure.pi (fun j => Measure.pi (fun _ : O' j => ν j))) :=
  measurePreserving_pi _ _ (fun j => (measurePreserving_piCongrLeft (fun _ : O j => ν j) (e j)).symm)

include e in
theorem coveredJetArrayScale_reindex_rows :
    coveredJetArrayScale (O := O') U = coveredJetArrayScale (O := O) U := by
  unfold coveredJetArrayScale
  exact Finset.prod_congr rfl (fun j _ => congrArg (fun k => _ ^ k) (Fintype.card_congr (e j)))

variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

omit [∀ j, Fintype (O j)] [∀ j, Fintype (O' j)] in
theorem mixedCoveredJetChart_reindex_rows [∀ j, Fintype (O j)] [∀ j, Fintype (O' j)]
    (z : MixedCoveredJetSource I O E n d) :
    mixedCoveredJetChart U o b hb bW d (mixedCoveredRowsReindex e d z) =
      euclideanJetRowsReindex e U (mixedCoveredJetChart U o b hb bW d z) := rfl

omit [∀ j, Fintype (O j)] [∀ j, Fintype (O' j)] [∀ j, Fintype (E j)] [NeZero d] in
theorem mixedCoveredJetRegion_reindex_rows [∀ j, Fintype (O j)] [∀ j, Fintype (O' j)]
    [∀ j, Fintype (E j)] [NeZero d] (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
    (z : MixedCoveredJetSource I O E n d) :
    mixedCoveredRowsReindex e d z ∈ mixedCoveredJetRegion U o b d (fun j => Ω j ∘ e j) ↔
      z ∈ mixedCoveredJetRegion U o b d Ω := by
  constructor
  · intro hz j hj t ht
    have h := hz j hj ((e j).symm t) (Set.mem_univ _)
    change mixedCoveredJetCoordinates U o d z j (e j ((e j).symm t)) ∈
      (normalizedLatticePoint (euclideanSubspace (U j)) (b j) ⁻¹' Ω j (e j ((e j).symm t))) ×ˢ univ at h
    simpa only [Equiv.apply_symm_apply] using h
  · intro hz j hj t ht
    exact hz j hj (e j t) (Set.mem_univ _)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.MixedCoveredDensityMass
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical

variable {m : ℕ} {O J I B : Fin m → Type*}
variable [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] [∀ j, Fintype (I j)]
variable [∀ j, Fintype (B j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (B j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

theorem coveredJetArray_density_law (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
    (hΩm : ∀ j t, MeasurableSet (Ω j t))
    (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))
    (f : ((∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) ×
      (∀ j, O j → B j → ZMod d)) → ℝ)
    (hf : ∀ p, mixedCoveredJetCoordinates U o d p ∉ coveredJetSourceRegion U b d Ω → f p = 0) :
    (realDensityMeasure (coveredJetArrayReference U d) f).map
      (fun p => coveredJetChart U b hb bW d (mixedCoveredJetCoordinates U o d p)) =
    realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j)))
      (restrictedChartDensity (coveredJetChart U b hb bW d) (coveredJetSourceRegion U b d Ω) 1
        (fun x => f ((mixedCoveredJetEquiv U o d).symm x))) := by
  let e := mixedCoveredJetEquiv (O := O) (B := B) (n := n) U o d
  have he : MeasurePreserving e (coveredJetArrayReference U d) (coveredJetReference U d) :=
    mixedCoveredJetEquiv_measurePreserving U o d
  have hq := (coveredJetChart_continuous (O := O) U b hb bW d).measurable
  change (realDensityMeasure (coveredJetArrayReference U d) f).map
    (coveredJetChart U b hb bW d ∘ e) = _
  rw [← Measure.map_map hq e.measurable, realDensityMeasure_map_equiv, he.map_eq]
  apply coveredJetChart_density_law U b hb bW d ν Ω hΩm hΩ
  intro x hx
  apply hf
  change e (e.symm x) ∉ coveredJetSourceRegion U b d Ω
  simpa only [e.apply_symm_apply] using hx

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set
open scoped Classical

variable {m : ℕ} {I O J E : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
variable (hΩm : ∀ j t, MeasurableSet (Ω j t))
variable (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))

noncomputable def mixedCoveredJetRawReference : Measure (MixedCoveredJetSource I O E n d) :=
  (Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j))).prod
    (PMF.uniformOnFinite (∀ j, O j → E j → ZMod d)).toMeasure

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d Ω
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := O) (E := E) (n := n) d

include hΩm hΩ

theorem mixedCoveredJet_density_law (f : MixedCoveredJetSource I O E n d → ℝ)
    (hf : ∀ z ∉ region, f z = 0) :
    Measure.map chart (realDensityMeasure (coveredJetArrayReference U d) f) =
      realDensityMeasure haar (restrictedChartDensity chart region 1 f) := by
  have h := coveredJetArray_density_law U o b hb bW d ν Ω hΩm hΩ f hf
  have he : restrictedChartDensity (coveredJetChart U b hb bW d)
      (coveredJetSourceRegion U b d Ω) 1 (fun z => f ((mixedCoveredJetEquiv U o d).symm z)) =
      restrictedChartDensity chart region 1 f := by
    apply restrictedChartDensity_eq_of_values chart region
      (mixedCoveredJetChart_injOn U o b hb bW d Ω hΩ)
    · intro z hz
      rw [mixedCoveredJetChart, restrictedChartDensity_apply _ _ _ _
        (coveredJetChart_injOn U b hb bW d Ω hΩ) hz, one_mul]
      exact congrArg f ((mixedCoveredJetEquiv U o d).symm_apply_apply z)
    · intro y hy
      apply restrictedChartDensity_zero
      rwa [← mixedCoveredJetChart_image U o b hb bW d Ω]
  rw [he] at h
  exact h

theorem mixedCoveredJet_normalized_density_law (f : MixedCoveredJetSource I O E n d → ℝ) :
    Measure.map chart (realDensityMeasure raw (Set.indicator region f)) =
      realDensityMeasure haar (restrictedChartDensity chart region 1
        (fun z => f z / coveredJetArrayScale (O := O) U)) := by
  have he : (fun z => Set.indicator region f z / coveredJetArrayScale (O := O) U) =
      Set.indicator region (fun z => f z / coveredJetArrayScale (O := O) U) := by
    funext z
    by_cases hz : z ∈ region
    · simp only [Set.indicator_of_mem hz]
    · simp only [Set.indicator_of_notMem hz, zero_div]
  unfold mixedCoveredJetRawReference
  rw [← coveredJetArrayReference_density U d (Set.indicator region f)]
  rw [he, mixedCoveredJet_density_law U o b hb bW d ν Ω hΩm hΩ _
    (fun z hz => Set.indicator_of_notMem hz _), restrictedChartDensity_indicator]

theorem mixedCoveredJet_normalized_lintegral (f : MixedCoveredJetSource I O E n d → ℝ) :
    (∫⁻ y, ENNReal.ofReal (restrictedChartDensity chart region 1
      (fun z => f z / coveredJetArrayScale (O := O) U) y) ∂haar) =
      ∫⁻ z in region, ENNReal.ofReal (f z) ∂raw := by
  have h := realDensityMeasure_lintegral_of_map raw haar chart
    ((coveredJetChart_continuous (O := O) U b hb bW d).measurable.comp
      (mixedCoveredJetCoordinates_measurable (O := O) (B := E) (n := n) U o d))
    (Set.indicator region f) _ (mixedCoveredJet_normalized_density_law U o b hb bW d ν Ω hΩm hΩ f)
  rw [h]
  have hS : MeasurableSet region := (coveredJetSourceRegion_measurable U b d Ω hΩm).preimage
    (mixedCoveredJetCoordinates_measurable (O := O) (B := E) (n := n) U o d)
  have he : (fun z => ENNReal.ofReal (Set.indicator region f z)) =
      Set.indicator region (fun z => ENNReal.ofReal (f z)) := by
    funext z
    by_cases hz : z ∈ region
    · simp only [Set.indicator_of_mem hz]
    · simp only [Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
  rw [he, lintegral_indicator hS]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RoundedAffineLifts
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

def jointIntegerFrame {K I : Type*}
    (z : (I → ℤ) × (Option K × I → ℤ)) : Option K → I → ℤ :=
  fun k i => match k with
    | none => z.1 i + z.2 (none,i)
    | some k => z.2 (some k,i)

theorem integerAffineMap_jointIntegerFrame {K I : Type*} [Fintype K]
    (z : (I → ℤ) × (Option K × I → ℤ)) (root : K → ℤ) :
    integerAffineMap (fun i k => jointIntegerFrame z (some k) i) (jointIntegerFrame z none) root =
      jointIntegerPhysicalSite root z := by
  funext i
  simp only [integerAffineMap, jointIntegerFrame, jointIntegerPhysicalSite,
    integerPhysicalSite, Pi.add_apply]
  rw [add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

end Erdos3.BooleanCubeKernel

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators

theorem AffinePolynomialLiftProperties.joint_frame {K V : Type*} [Fintype K]
    {m : ℕ} {J : Fin m → Type*}
    {p : ∀ j, VectorPolynomial V ℝ (J j → ℝ)} {center : ∀ j, J j → ℝ}
    {T : K → ℝ} (a : V → ℤ) (z : Option K × V → ℤ)
    {Y : ∀ j, J j → MvPolynomial K ℝ} {β : ∀ j, J j → MvPolynomial K ℤ}
    (h : AffinePolynomialLiftProperties (fun j => translate (fun v => (a v : ℝ)) (p j))
      center (fun k v => (z (k,v) : ℝ)) T Y β) :
    AffinePolynomialLiftProperties p center (fun k v => (jointIntegerFrame (a,z) k v : ℝ)) T Y β := by
  obtain ⟨hY, hβ, hcoeff, hbox, heq⟩ := h
  refine ⟨hY, hβ, hcoeff, hbox, ?_⟩
  intro j i x
  have he := heq j i x
  rw [eval_translate] at he
  have hx :
      (fun v => (z (none,v) : ℝ) + ∑ k, (z (some k,v) : ℝ) * x k + (a v : ℝ)) =
      (fun v => (jointIntegerFrame (a,z) none v : ℝ) +
        ∑ k, (jointIntegerFrame (a,z) (some k) v : ℝ) * x k) := by
    funext v
    simp only [jointIntegerFrame, Int.cast_add]
    ring
  rwa [hx] at he

theorem HasAffinePolynomialLifts.joint_frame {K V : Type*} [Fintype K]
    {m : ℕ} {J : Fin m → Type*}
    {p : ∀ j, VectorPolynomial V ℝ (J j → ℝ)} {center : ∀ j, J j → ℝ}
    {T : K → ℝ} (a : V → ℤ) (z : Option K × V → ℤ)
    (h : HasAffinePolynomialLifts (fun j => translate (fun v => (a v : ℝ)) (p j))
      center (fun k v => (z (k,v) : ℝ)) T) :
    HasAffinePolynomialLifts p center (fun k v => (jointIntegerFrame (a,z) k v : ℝ)) T := by
  obtain ⟨Y, β, hYβ⟩ := h
  exact ⟨Y, β, hYβ.joint_frame a z⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule

variable {m : ℕ} {G V : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (p : ∀ j, VectorPolynomial V ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (p j) d ∈ U j) (center : ∀ j, U j)

noncomputable def allocatedAffineDensity
    (frame : Option (LayerSamplerVariables G I n B) → V → ℝ) : ℝ :=
  allocatedCoefficientDensity B U b hb o hR hσ S (centeredAffineCoefficientTorus U p hm center frame)

theorem allocatedAffineDensity_lifts
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (hp : ∀ j, DegreeLE (1 : V → ℕ) (j.val + 1) (p j))
    (frame : Option (LayerSamplerVariables G I n B) → V → ℝ)
    (hframe : allocatedAffineDensity B U b hb o hR hσ S p hm center frame ≠ 0) :
    HasAffinePolynomialLifts p (fun j => (center j).val) frame (layerSamplerBox B U b S) := by
  obtain ⟨Y, β, heq, hY, hβ, hcoeff, hbox⟩ :=
    allocatedCoefficientDensity_polynomial_decomposition B U b hb o hR hσ S hσ1 C hC hchart hsmall
      (centeredAffineCoefficientArray U p hm center frame) hframe
  refine ⟨Y, β, hY, hβ, hcoeff, hbox, ?_⟩
  intro j i x
  rw [← coefficientRowPolynomial_centered_affine_eval U p hm hp center frame j i x, heq j i, map_add]

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

theorem allocatedAffineDensity_nonneg (frame : Option (LayerSamplerVariables G I n B) → V → ℝ) :
    0 ≤ allocatedAffineDensity B U b hb o hR hσ S p hm center frame :=
  canonicalCoefficientDensity_nonneg U b hb o (allocatedLayerCenters B U b S)
    (allocatedLayerWidths B U b S) (allocatedLayerIntegerPMFs B U b hR hσ S)
    (allocatedLayerWidths_pos B U b hR hσ S) _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory

variable {m : ℕ} {G V : Type*} [Fintype G] [Fintype V]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (p : ∀ j, VectorPolynomial V ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (p j) d ∈ U j) (center : ∀ j, U j)

noncomputable def allocatedAffineSpatialDensity
    (frame : Option (LayerSamplerVariables G I n B) × V → ℤ) : ℝ :=
  allocatedAffineDensity B U b hb o hR hσ S p hm center (fun k v => (frame (k, v) : ℝ))

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

omit [Fintype V] in
theorem allocatedAffineSpatialDensity_nonneg (frame : Option (LayerSamplerVariables G I n B) × V → ℤ) :
    0 ≤ allocatedAffineSpatialDensity B U b hb o hR hσ S p hm center frame :=
  allocatedAffineDensity_nonneg B U b hb o hR hσ S p hm center _

variable (modulus : V → ℕ)
variable (Γ : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) V modulus))
variable (width : Option (LayerSamplerVariables G I n B) × V → ℝ) (hwidth : ∀ z, 0 < width z)
variable (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus Γ width x)
variable (hD : 0 < selectedResidueDensityMass modulus Γ width
  (allocatedAffineSpatialDensity B U b hb o hR hσ S p hm center))

noncomputable def allocatedAffineSpatialPMF : PMF (Option (LayerSamplerVariables G I n B) × V → ℤ) :=
  selectedResidueDensityPMF modulus Γ width hwidth hZ
    (allocatedAffineSpatialDensity B U b hb o hR hσ S p hm center)
    (allocatedAffineSpatialDensity_nonneg B U b hb o hR hσ S p hm center) hD

theorem allocatedAffineSpatialPMF_toReal (frame : Option (LayerSamplerVariables G I n B) × V → ℤ) :
    (allocatedAffineSpatialPMF B U b hb o hR hσ S p hm center modulus Γ width hwidth hZ hD frame).toReal =
      (selectedResidueSmoothPMF modulus Γ width hwidth hZ frame).toReal *
        allocatedAffineSpatialDensity B U b hb o hR hσ S p hm center frame /
          selectedResidueDensityMass modulus Γ width
            (allocatedAffineSpatialDensity B U b hb o hR hσ S p hm center) :=
  selectedResidueDensityPMF_toReal modulus Γ width hwidth hZ _ _ hD frame

variable (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
variable (hp : ∀ j, DegreeLE (1 : V → ℕ) (j.val + 1) (p j))

include hσ1 C hC hchart hsmall hp

theorem allocatedAffineSpatialPMF_support_lifts
    (frame : Option (LayerSamplerVariables G I n B) × V → ℤ)
    (hframe : frame ∈ (allocatedAffineSpatialPMF B U b hb o hR hσ S p hm center
      modulus Γ width hwidth hZ hD).support) :
    HasAffinePolynomialLifts p (fun j => (center j).val)
      (fun k v => (frame (k, v) : ℝ)) (layerSamplerBox B U b S) := by
  have hn : (allocatedAffineSpatialPMF B U b hb o hR hσ S p hm center
      modulus Γ width hwidth hZ hD frame).toReal ≠ 0 :=
    (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hframe) (PMF.apply_ne_top _ _)).ne'
  have hd : allocatedAffineSpatialDensity B U b hb o hR hσ S p hm center frame ≠ 0 := by
    intro hz
    apply hn
    rw [allocatedAffineSpatialPMF_toReal, hz, mul_zero, zero_div]
  exact allocatedAffineDensity_lifts B U b hb o hR hσ S p hm center hσ1 C hC hchart hsmall hp _ hd

theorem allocatedAffineSpatialPMF_ae_lifts :
    ∀ᵐ frame ∂(allocatedAffineSpatialPMF B U b hb o hR hσ S p hm center
      modulus Γ width hwidth hZ hD).toMeasure,
      HasAffinePolynomialLifts p (fun j => (center j).val)
        (fun k v => (frame (k, v) : ℝ)) (layerSamplerBox B U b S) := by
  apply (pmf_support_ae _).mono
  intro frame hframe
  exact allocatedAffineSpatialPMF_support_lifts B U b hb o hR hσ S p hm center
    modulus Γ width hwidth hZ hD hσ1 C hC hchart hsmall hp frame hframe

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel

def HasQuarterAffinePolynomialLifts {K V : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (p : ∀ j, VectorPolynomial V ℝ (J j → ℝ)) (center : ∀ j, J j → ℝ)
    (frame : Option K → V → ℝ) (T : K → ℝ) : Prop :=
  ∃ Y β, AffinePolynomialLiftProperties p center frame T Y β ∧
    ∀ j (x : K → ℝ), (∀ v, |x v| ≤ T v) → ∀ i, |MvPolynomial.eval x (Y j i)| < 1/4

theorem HasQuarterAffinePolynomialLifts.to_hasAffinePolynomialLifts
    {K V : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
    {p : ∀ j, VectorPolynomial V ℝ (J j → ℝ)} {center : ∀ j, J j → ℝ}
    {frame : Option K → V → ℝ} {T : K → ℝ}
    (h : HasQuarterAffinePolynomialLifts p center frame T) :
    HasAffinePolynomialLifts p center frame T := by
  obtain ⟨Y, β, hYβ, _⟩ := h
  exact ⟨Y, β, hYβ⟩

theorem HasQuarterAffinePolynomialLifts.joint_frame {K V : Type*} [Fintype K]
    {m : ℕ} {J : Fin m → Type*}
    {p : ∀ j, VectorPolynomial V ℝ (J j → ℝ)} {center : ∀ j, J j → ℝ}
    {T : K → ℝ} (a : V → ℤ) (z : Option K × V → ℤ)
    (h : HasQuarterAffinePolynomialLifts (fun j => translate (fun v => (a v : ℝ)) (p j))
      center (fun k v => (z (k,v) : ℝ)) T) :
    HasQuarterAffinePolynomialLifts p center (fun k v => (jointIntegerFrame (a,z) k v : ℝ)) T := by
  obtain ⟨Y, β, hYβ, hquarter⟩ := h
  exact ⟨Y, β, hYβ.joint_frame a z, hquarter⟩

variable {m : ℕ} {G V : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (p : ∀ j, VectorPolynomial V ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (p j) d ∈ U j) (center : ∀ j, U j)

theorem allocatedAffineDensity_quarter_lifts
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (hp : ∀ j, DegreeLE (1 : V → ℕ) (j.val + 1) (p j))
    (frame : Option (LayerSamplerVariables G I n B) → V → ℝ)
    (hframe : allocatedAffineDensity B U b hb o hR hσ S p hm center frame ≠ 0) :
    HasQuarterAffinePolynomialLifts p (fun j => (center j).val) frame (layerSamplerBox B U b S) := by
  obtain ⟨Y, β, heq, hY, hβ, hcoeff, hquarter⟩ :=
    allocatedCoefficientDensity_quarter_decomposition B U b hR hσ S hσ1 o C hC hchart hsmall hb
      (centeredAffineCoefficientArray U p hm center frame) hframe
  refine ⟨Y, β, ⟨hY, hβ, hcoeff, ?_, ?_⟩, hquarter⟩
  · intro j x hx i
    exact (hquarter j x hx i).trans (by norm_num)
  · intro j i x
    rw [← coefficientRowPolynomial_centered_affine_eval U p hm hp center frame j i x, heq j i, map_add]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel

variable {K V : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}

noncomputable def roundedPolynomialIntegerLift
    (p : ∀ j, VectorPolynomial V ℝ (J j → ℝ)) (center : ∀ j, J j → ℝ)
    (u : V → ℤ) (j : Fin m) (i : J j) : ℤ :=
  round (eval (fun v => (u v : ℝ)) (p j) i - center j i)

noncomputable def roundedPolynomialSmallLift
    (p : ∀ j, VectorPolynomial V ℝ (J j → ℝ)) (center : ∀ j, J j → ℝ)
    (u : V → ℤ) (j : Fin m) (i : J j) : ℝ :=
  eval (fun v => (u v : ℝ)) (p j) i - center j i - roundedPolynomialIntegerLift p center u j i

theorem AffinePolynomialLiftProperties.rounded_evaluation
    {p : ∀ j, VectorPolynomial V ℝ (J j → ℝ)} {center : ∀ j, J j → ℝ}
    {frame : Option K → V → ℤ} {T : K → ℝ}
    {Y : ∀ j, J j → MvPolynomial K ℝ} {β : ∀ j, J j → MvPolynomial K ℤ}
    (h : AffinePolynomialLiftProperties p center (fun k v => (frame k v : ℝ)) T Y β)
    (x : K → ℤ) (hx : ∀ k, |(x k : ℝ)| ≤ T k) (j : Fin m) :
    let u := integerAffineMap (fun v k => frame (some k) v) (frame none) x
    (fun i => MvPolynomial.eval (fun k => (x k : ℝ)) (Y j i)) = roundedPolynomialSmallLift p center u j ∧
    (fun i => MvPolynomial.eval x (β j i)) = roundedPolynomialIntegerLift p center u j := by
  let u := integerAffineMap (fun v k => frame (some k) v) (frame none) x
  have he (i : J j) := h.integer_evaluation j i x
  have hr (i : J j) : roundedPolynomialIntegerLift p center u j i = MvPolynomial.eval x (β j i) := by
    apply round_eq_iff.mpr
    have hy := abs_lt.mp (h.2.2.2.1 j (fun k => (x k : ℝ)) hx i)
    constructor <;> linarith [he i]
  constructor
  · funext i
    change MvPolynomial.eval (fun k => (x k : ℝ)) (Y j i) =
      eval (fun v => (u v : ℝ)) (p j) i - center j i - roundedPolynomialIntegerLift p center u j i
    rw [hr i]
    linarith [he i]
  · exact funext (fun i => (hr i).symm)

theorem HasQuarterAffinePolynomialLifts.rounded_joint
    {p : ∀ j, VectorPolynomial V ℝ (J j → ℝ)} {center : ∀ j, J j → ℝ}
    (z : (V → ℤ) × (Option K × V → ℤ)) {T : K → ℝ}
    (h : HasQuarterAffinePolynomialLifts p center (fun k v => (jointIntegerFrame z k v : ℝ)) T) :
    ∃ Y β, AffinePolynomialLiftProperties p center (fun k v => (jointIntegerFrame z k v : ℝ)) T Y β ∧
      (∀ j (x : K → ℝ), (∀ k, |x k| ≤ T k) → ∀ i, |MvPolynomial.eval x (Y j i)| < 1/4) ∧
      ∀ x : K → ℤ, (∀ k, |(x k : ℝ)| ≤ T k) → ∀ j,
        (fun i => MvPolynomial.eval (fun k => (x k : ℝ)) (Y j i)) =
          roundedPolynomialSmallLift p center (jointIntegerPhysicalSite x z) j ∧
        (fun i => MvPolynomial.eval x (β j i)) =
          roundedPolynomialIntegerLift p center (jointIntegerPhysicalSite x z) j := by
  obtain ⟨Y, β, hYβ, hquarter⟩ := h
  refine ⟨Y, β, hYβ, hquarter, ?_⟩
  intro x hx j
  simpa only [integerAffineMap_jointIntegerFrame] using hYβ.rounded_evaluation x hx j

theorem HasQuarterAffinePolynomialLifts.rounded_joint_residue
    {p : ∀ j, VectorPolynomial V ℝ (J j → ℝ)} {center : ∀ j, J j → ℝ}
    (z : (V → ℤ) × (Option K × V → ℤ)) {T : K → ℝ}
    (h : HasQuarterAffinePolynomialLifts p center (fun k v => (jointIntegerFrame z k v : ℝ)) T)
    (q : ℕ) (x x' : K → ℤ) (hx : ∀ k, |(x k : ℝ)| ≤ T k) (hx' : ∀ k, |(x' k : ℝ)| ≤ T k)
    (hmod : integerResidueMap K q x = integerResidueMap K q x') (j : Fin m) (i : J j) :
    (roundedPolynomialIntegerLift p center (jointIntegerPhysicalSite x z) j i : ZMod q) =
      (roundedPolynomialIntegerLift p center (jointIntegerPhysicalSite x' z) j i : ZMod q) := by
  obtain ⟨Y, β, _, _, heval⟩ := h.rounded_joint z
  rw [← congrFun (heval x hx j).2 i, ← congrFun (heval x' hx' j).2 i]
  exact integerPolynomial_eval_congr (β j i) q hmod

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ConstantCenterUniformLifts
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {X Y R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

noncomputable def subtractConstant (c : V) (p : VectorPolynomial X R V) :
    VectorPolynomial X R V := p - monomial 0 c

theorem coefficients_subtractConstant (c : V) (p : VectorPolynomial X R V) (d : X →₀ ℕ) :
    coefficients (subtractConstant c p) d = coefficients p d - if d = 0 then c else 0 := by
  classical
  simp [subtractConstant, Finsupp.single_apply, eq_comm]

theorem eval_subtractConstant (c : V) (p : VectorPolynomial X R V) (x : X → R) :
    eval x (subtractConstant c p) = eval x p - c := by
  simp [subtractConstant]

theorem substitute_subtractConstant (f : X → MvPolynomial Y R) (c : V)
    (p : VectorPolynomial X R V) :
    substitute f (subtractConstant c p) = subtractConstant c (substitute f p) := by
  simp [subtractConstant, monomial]

theorem DegreeLE.subtractConstant {w : X → ℕ} {h : ℕ} {p : VectorPolynomial X R V}
    (hp : DegreeLE w h p) (c : V) : DegreeLE w h (subtractConstant c p) := by
  intro d hd
  have hd0 : d ≠ 0 := by
    intro he
    subst d
    simp at hd
  rw [coefficients_subtractConstant, hp d hd, ite_eq_right hd0, sub_zero]

theorem coefficients_subtractConstant_mem (U : Submodule R V) (c : U)
    (p : VectorPolynomial X R V) (hp : ∀ d, coefficients p d ∈ U) (d : X →₀ ℕ) :
    coefficients (subtractConstant c.val p) d ∈ U := by
  classical
  rw [coefficients_subtractConstant]
  split_ifs
  · exact U.sub_mem (hp d) c.property
  · simpa using hp d

theorem homogeneousPart_subtractConstant {h : ℕ} (hh : 0 < h) (c : V)
    (p : VectorPolynomial X R V) :
    homogeneousPart h (subtractConstant c p) = homogeneousPart h p := by
  classical
  apply coefficients.injective
  ext d
  by_cases hd : d.degree = h
  · have hd0 : d ≠ 0 := by
      intro he
      subst d
      have : h = 0 := by simpa using hd.symm
      omega
    simp only [coefficients_homogeneousPart, hd, ite_true, coefficients_subtractConstant,
      hd0, ite_false, sub_zero]
  · simp only [coefficients_homogeneousPart, hd, ite_false]

theorem hasLayerSamplingRank_subtractConstant_iff {I J : Type*} [Fintype J]
    {h : ℕ} (hh : 0 < h) (T : I → ℝ) (R : ℝ) (U : Submodule ℝ (J → ℝ))
    (c : J → ℝ) (p : VectorPolynomial I ℝ (J → ℝ)) :
    HasLayerSamplingRank h T R U (subtractConstant c p) ↔ HasLayerSamplingRank h T R U p := by
  rw [← hasLayerSamplingRank_homogeneousPart_iff h T R U (subtractConstant c p),
    homogeneousPart_subtractConstant hh, hasLayerSamplingRank_homogeneousPart_iff]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem AffinePolynomialLiftProperties.of_subtractConstant {K X : Type*} [Fintype K]
    {m : ℕ} {J : Fin m → Type*}
    {p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)} {c : ∀ j, J j → ℝ}
    {frame : Option K → X → ℝ} {T : K → ℝ}
    {Y : ∀ j, J j → MvPolynomial K ℝ} {β : ∀ j, J j → MvPolynomial K ℤ}
    (h : AffinePolynomialLiftProperties (fun j => subtractConstant (c j) (p j))
      (fun _ => 0) frame T Y β) :
    AffinePolynomialLiftProperties p c frame T Y β := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  intro j i x
  simpa only [eval_subtractConstant, Pi.sub_apply, Pi.zero_apply, sub_zero] using h.2.2.2.2 j i x

theorem HasQuarterAffinePolynomialLifts.of_subtractConstant {K X : Type*} [Fintype K]
    {m : ℕ} {J : Fin m → Type*}
    {p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)} {c : ∀ j, J j → ℝ}
    {frame : Option K → X → ℝ} {T : K → ℝ}
    (h : HasQuarterAffinePolynomialLifts (fun j => subtractConstant (c j) (p j))
      (fun _ => 0) frame T) :
    HasQuarterAffinePolynomialLifts p c frame T := by
  obtain ⟨Y, β, hYβ, hquarter⟩ := h
  exact ⟨Y, β, hYβ.of_subtractConstant, hquarter⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule

theorem centeredAffineCoefficientTorus_zero {K X : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (frame : Option K → X → ℝ) :
    centeredAffineCoefficientTorus U p hm (fun _ => 0) frame =
      affineSampleCoefficientTorus U p hm frame := by
  change QuotientAddGroup.mk' (coefficientIntegerLattice U)
      (affineSampleCoefficientArray U p hm frame - constantCoefficientArray U 0) = _
  rw [map_zero, sub_zero]
  rfl

variable {m : ℕ} {G X : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (L₀ : ℕ)

theorem selectedPhysicalDensity_quarter_lifts
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hz : selectedPhysicalDensity B U b hb o R σ hR hσ L₀ p hm z ≠ 0) :
    HasQuarterAffinePolynomialLifts p (fun _ => 0) (fun k x => (z (k,x) : ℝ))
      (layerSamplerBox B U b (selectedLayerSamplerScale B U b R σ hR hσ L₀)) := by
  apply allocatedAffineDensity_quarter_lifts B U b hb o hR hσ
    (selectedLayerSamplerScale B U b R σ hR hσ L₀) p hm (fun _ => 0)
    hσ1 C hC hchart hsmall hp
  simpa only [allocatedAffineDensity, centeredAffineCoefficientTorus_zero,
    selectedPhysicalDensity, selectedCoefficientDensity] using hz

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule

theorem affineSampleCoefficientArray_subtractConstant {K X : Type*} [Fintype K]
    {m : ℕ} {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (c : ∀ j, U j) (frame : Option K → X → ℝ) :
    affineSampleCoefficientArray U (fun j => subtractConstant (c j).val (p j))
      (fun j => coefficients_subtractConstant_mem (U j) (c j) (p j) (hm j)) frame =
      centeredAffineCoefficientArray U p hm c frame := by
  funext s
  apply Subtype.ext
  simp only [centeredAffineCoefficientArray, Pi.sub_apply, Submodule.coe_sub,
    affineSampleCoefficientArray_val, substitute_subtractConstant, coefficients_subtractConstant]
  by_cases hs : s.2.val = 0
  · simp [constantCoefficientArray, hs]
  · simp [constantCoefficientArray, hs]

theorem affineSampleCoefficientTorus_subtractConstant {K X : Type*} [Fintype K]
    {m : ℕ} {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (c : ∀ j, U j) (frame : Option K → X → ℝ) :
    affineSampleCoefficientTorus U (fun j => subtractConstant (c j).val (p j))
      (fun j => coefficients_subtractConstant_mem (U j) (c j) (p j) (hm j)) frame =
      centeredAffineCoefficientTorus U p hm c frame := by
  exact congrArg (QuotientAddGroup.mk' (coefficientIntegerLattice U))
    (affineSampleCoefficientArray_subtractConstant U p hm c frame)

variable {m : ℕ} {G X : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (L₀ : ℕ)

theorem selectedPhysicalDensity_subtractConstant
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (c : ∀ j, U j)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    selectedPhysicalDensity B U b hb o R σ hR hσ L₀ (fun j => subtractConstant (c j).val (p j))
      (fun j => coefficients_subtractConstant_mem (U j) (c j) (p j) (hm j)) z =
      translatedSelectedPhysicalDensity B U b hb o R σ hR hσ L₀
        (-(QuotientAddGroup.mk' (coefficientIntegerLattice U)
          (constantCoefficientArray U (fun s => c s.1)))) p hm z := by
  rw [selectedPhysicalDensity, affineSampleCoefficientTorus_subtractConstant,
    centeredAffineCoefficientTorus_eq_subtractive]
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule

variable {m : ℕ} {G X : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (L₀ : ℕ)

theorem exists_constant_center_uniform_lifts
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (x : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :
    ∃ c : ∀ j, U j, coefficientConstantCenter U x =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U) (constantCoefficientArray U (fun s => c s.1))) ∧
      ∀ z : Option (LayerSamplerVariables G I n B) × X → ℤ,
        translatedSelectedPhysicalDensity B U b hb o R σ hR hσ L₀
          (coefficientConstantCenter U x) p hm z ≠ 0 →
        HasQuarterAffinePolynomialLifts p (fun j => (c j).val) (fun k v => (z (k,v) : ℝ))
          (layerSamplerBox B U b (selectedLayerSamplerScale B U b R σ hR hσ L₀)) := by
  obtain ⟨c, hc⟩ := exists_subtractive_constant_center (K := LayerSamplerVariables G I n B) U x
  refine ⟨c, hc, ?_⟩
  intro z hz
  let p' := fun j => subtractConstant (c j).val (p j)
  let hm' := fun j => coefficients_subtractConstant_mem (U j) (c j) (p j) (hm j)
  have hp' (j) : DegreeLE (1 : X → ℕ) (j.val+1) (p' j) := (hp j).subtractConstant _
  have hz' : selectedPhysicalDensity B U b hb o R σ hR hσ L₀ p' hm' z ≠ 0 := by
    change selectedPhysicalDensity B U b hb o R σ hR hσ L₀
      (fun j => subtractConstant (c j).val (p j))
      (fun j => coefficients_subtractConstant_mem (U j) (c j) (p j) (hm j)) z ≠ 0
    rw [selectedPhysicalDensity_subtractConstant, ← hc]
    exact hz
  exact HasQuarterAffinePolynomialLifts.of_subtractConstant
    (selectedPhysicalDensity_quarter_lifts B U b hb o R σ hR hσ L₀ hσ1 C hC hchart hsmall p' hp' hm' z hz')

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MixedCoveredChartCompact
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule MeasureTheory
open scoped Classical

theorem normalizedLatticePoint_isClosedEmbedding {D : Type*} [Fintype D] {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ) :
    Topology.IsClosedEmbedding (normalizedLatticePoint W b) := by
  have hi (i : Fin n) : Topology.IsClosedEmbedding (fun z : ℤ => (z : ℝ) / basisAxisScale b i) := by
    have hbi : (basisAxisScale b i : ℝ) ≠ 0 := by exact_mod_cast (basisAxisScale_pos b i).ne'
    simpa only [Function.comp_def, Homeomorph.coe_mulRight₀, div_eq_mul_inv] using
      (Homeomorph.mulRight₀ (basisAxisScale b i : ℝ)⁻¹ (inv_ne_zero hbi)).isClosedEmbedding.comp
        Real.isClosedEmbedding_intCast
  have hp := Topology.IsClosedEmbedding.prodMap (Homeomorph.refl W).isClosedEmbedding
    (Topology.IsClosedEmbedding.piMap hi)
  exact (normalizedOrthogonalChart W b).symm.toHomeomorph.isClosedEmbedding.comp hp

theorem normalizedLatticePoint_preimage_compact {D : Type*} [Fintype D] {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
    {S : Set (EuclideanSpace ℝ D)} (hS : IsCompact S) :
    IsCompact (normalizedLatticePoint W b ⁻¹' S) :=
  (normalizedLatticePoint_isClosedEmbedding W b).isCompact_preimage hS

namespace VectorPolynomial

variable {m : ℕ} {O J B : Fin m → Type*}
variable [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] [∀ j, Fintype (B j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

omit [∀ j, Fintype (O j)] [∀ j, Fintype (B j)] in
theorem coveredJetSourceRegion_isCompact (d : ℕ) [NeZero d]
    (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j))) (hΩ : ∀ j t, IsCompact (Ω j t)) :
    IsCompact (coveredJetSourceRegion (B := B) U b d Ω) :=
  isCompact_univ_pi (fun j => isCompact_univ_pi (fun t =>
    (normalizedLatticePoint_preimage_compact _ (b j) (hΩ j t)).prod isCompact_univ))

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical

variable {m : ℕ} {I O J E : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

 theorem mixedCoveredJetCoordinatesEquiv_symm_continuous (d : ℕ) :
    Continuous (mixedCoveredJetCoordinatesEquiv (O := O) (E := E) (n := n) U o d).symm := by
  change Continuous (fun z : CoveredJetChartSource U O E n d =>
    (fun j => (fun i t => (orthonormalChart (o j)).symm (z j t).1.1 i,
      fun i t => (z j t).1.2 i), fun j t => (z j t).2))
  fun_prop

variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

 theorem mixedCoveredJetRegion_isCompact (d : ℕ) [NeZero d]
    (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
    (hΩ : ∀ j t, IsCompact (Ω j t)) :
    IsCompact (mixedCoveredJetRegion (E := E) U o b d Ω) := by
  have h := (coveredJetSourceRegion_isCompact (B := E) U b d Ω hΩ).image
    (mixedCoveredJetCoordinatesEquiv_symm_continuous U o d)
  convert h using 1
  ext z
  constructor
  · intro hz
    exact ⟨mixedCoveredJetCoordinates U o d z, hz,
      (mixedCoveredJetCoordinatesEquiv U o d).symm_apply_apply z⟩
  · rintro ⟨w, hw, rfl⟩
    change mixedCoveredJetCoordinates U o d
      ((mixedCoveredJetCoordinatesEquiv U o d).symm w) ∈ coveredJetSourceRegion U b d Ω
    change (mixedCoveredJetCoordinatesEquiv U o d)
      ((mixedCoveredJetCoordinatesEquiv U o d).symm w) ∈ coveredJetSourceRegion U b d Ω
    rwa [Equiv.apply_symm_apply]

variable [∀ j, Fintype (O j)] [∀ j, Fintype (E j)]

instance mixedCoveredJetRawReference_isFiniteMeasureOnCompacts (d : ℕ) [NeZero d] :
    IsFiniteMeasureOnCompacts
      (mixedCoveredJetRawReference (I := I) (O := O) (E := E) (n := n) d) := by
  let hc : ∀ j, IsFiniteMeasureOnCompacts
      (Measure.count : Measure (Fin (n j) → O j → ℤ)) := fun j => by
    constructor
    intro K hK
    exact Measure.count_apply_lt_top.mpr hK.finite_of_discrete
  let hm : ∀ j, IsFiniteMeasureOnCompacts
      (mixedArrayReference (I j) (Fin (n j)) (O j)) := fun j => by
    unfold mixedArrayReference
    infer_instance
  unfold mixedCoveredJetRawReference
  infer_instance

 theorem mixedCoveredJetRawReference_integrable_of_continuous_of_support
    (d : ℕ) [NeZero d]
    (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
    (hΩ : ∀ j t, IsCompact (Ω j t))
    (f : MixedCoveredJetSource I O E n d → ℂ) (hf : Continuous f)
    (hs : Function.support f ⊆ mixedCoveredJetRegion U o b d Ω) :
    Integrable f (mixedCoveredJetRawReference d) := by
  let : ∀ j, BorelSpace (O j → ℝ) := fun j => Pi.borelSpace
  let : ∀ j, BorelSpace (I j → O j → ℝ) := fun j => Pi.borelSpace
  let : ∀ j, BorelSpace (O j → ℤ) := fun j => Pi.borelSpace
  let : ∀ j, BorelSpace (Fin (n j) → O j → ℤ) := fun j => Pi.borelSpace
  let : ∀ j, BorelSpace ((I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) :=
    fun j => Prod.borelSpace
  let : ∀ j, BorelSpace (E j → ZMod d) := fun j => Pi.borelSpace
  let : ∀ j, BorelSpace (O j → E j → ZMod d) := fun j => Pi.borelSpace
  let : BorelSpace (∀ j, O j → E j → ZMod d) := Pi.borelSpace
  let : BorelSpace (∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) := Pi.borelSpace
  let : BorelSpace (MixedCoveredJetSource I O E n d) := Prod.borelSpace
  apply hf.integrable_of_hasCompactSupport
  exact (mixedCoveredJetRegion_isCompact U o b d Ω hΩ).of_isClosed_subset
    isClosed_closure (closure_minimal hs
      (mixedCoveredJetRegion_isCompact U o b d Ω hΩ).isClosed)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.JetAxisReference
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical

variable {m : ℕ} (O I : Fin m → Type*) (n : Fin m → ℕ)
variable [∀ j, Fintype (O j)] [∀ j, Fintype (I j)]

theorem coefficientJetAxisEquiv_measurePreserving :
    MeasurePreserving (coefficientJetAxisEquiv O I n)
      (Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j)))
      (Measure.pi (coefficientJetAxisReference O)) := by
  let laws := coefficientJetAxisReference (I := I) (n := n) O
  have hinner (j : Fin m) : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi
        (fun a : I j ⊕ Fin (n j) => CoefficientJetAxisRow O ⟨j, a⟩)).symm
      (mixedArrayReference (I j) (Fin (n j)) (O j))
      (Measure.pi (fun a : I j ⊕ Fin (n j) => laws ⟨j, a⟩)) := by
    have hc : (Measure.pi (fun _ : Fin (n j) => (Measure.count : Measure (O j → ℤ)))) =
        Measure.count := pi_count_measure
    have h := measurePreserving_sumPiEquivProdPi_symm
      (fun a : I j ⊕ Fin (n j) => laws ⟨j, a⟩)
    change MeasurePreserving _
      ((Measure.pi (fun _ : I j => (volume : Measure (O j → ℝ)))).prod
        (Measure.pi (fun _ : Fin (n j) => (Measure.count : Measure (O j → ℤ))))) _ at h
    rw [hc] at h
    change MeasurePreserving _
      ((volume : Measure (I j → O j → ℝ)).prod
        (Measure.count : Measure (Fin (n j) → O j → ℤ))) _
    rw [volume_pi]
    exact h
  have houter := measurePreserving_pi
    (fun j => mixedArrayReference (I j) (Fin (n j)) (O j))
    (fun j => Measure.pi (fun a : I j ⊕ Fin (n j) => laws ⟨j, a⟩)) hinner
  have hflat : MeasurePreserving
      (MeasurableEquiv.piCurry
        (fun j (a : I j ⊕ Fin (n j)) => CoefficientJetAxisRow O ⟨j, a⟩)).symm
      (Measure.pi (fun j => Measure.pi (fun a : I j ⊕ Fin (n j) => laws ⟨j, a⟩)))
      (Measure.pi laws) :=
    ⟨(MeasurableEquiv.piCurry
      (fun j (a : I j ⊕ Fin (n j)) => CoefficientJetAxisRow O ⟨j, a⟩)).symm.measurable,
      sigmaFiniteProductMeasure_flatten laws⟩
  exact hflat.comp houter

def coefficientJetAxisSplit (P : LayerSamplerAxis I n → Prop) [DecidablePred P] :
    (∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) ≃ᵐ
      (∀ a : {a // P a}, CoefficientJetAxisRow O a.val) ×
        (∀ a : {a // ¬P a}, CoefficientJetAxisRow O a.val) :=
  (coefficientJetAxisEquiv O I n).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (CoefficientJetAxisRow O) P)

theorem coefficientJetAxisSplit_measurePreserving
    (P : LayerSamplerAxis I n → Prop) [DecidablePred P] :
    MeasurePreserving (coefficientJetAxisSplit O I n P)
      (Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j)))
      ((Measure.pi (fun a : {a // P a} => coefficientJetAxisReference O a.val)).prod
        (Measure.pi (fun a : {a // ¬P a} => coefficientJetAxisReference O a.val))) :=
  (measurePreserving_piEquivPiSubtypeProd (coefficientJetAxisReference O) P).comp
    (coefficientJetAxisEquiv_measurePreserving O I n)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CountingKernelOuter
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def countingFeature (b t : ℝ) (sigma : Bool) (u : ℝ) : ℝ :=
  1 + (b + if sigma then t else -t) * (u - 1)

noncomputable def countingKernel (b u v : ℝ) : ℝ :=
  1 + b * (u + v - 2) + (2 * b ^ 2 - b) * (u - 1) * (v - 1)

noncomputable def positiveCountingKernel (b u v : ℝ) : ℝ := 1 - b + b * u * v

theorem countingFeature_pair (b t r u v : ℝ) :
    (𝔼 sigma : Bool, countingFeature b t sigma u * countingFeature b r sigma v) =
      1 + b * (u + v - 2) + (b ^ 2 + t * r) * (u - 1) * (v - 1) := by
  rw [Fintype.expect_eq_sum_div_card]
  norm_num [countingFeature]
  ring

theorem countingFeature_opposite {b t : ℝ} (ht : t ^ 2 = b * (1 - b)) (u v : ℝ) :
    (𝔼 sigma : Bool, countingFeature b t sigma u * countingFeature b (-t) sigma v) =
      countingKernel b u v := by
  have hc : b ^ 2 + t * (-t) = 2 * b ^ 2 - b := by nlinarith
  rw [countingFeature_pair, hc]
  rfl

theorem countingFeature_same {b t : ℝ} (ht : t ^ 2 = b * (1 - b)) (u v : ℝ) :
    (𝔼 sigma : Bool, countingFeature b t sigma u * countingFeature b t sigma v) =
      positiveCountingKernel b u v := by
  have hc : b ^ 2 + t * t = b := by nlinarith
  rw [countingFeature_pair, hc]
  unfold positiveCountingKernel
  ring

theorem countingFeature_sqrt_opposite {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (u v : ℝ) :
    (𝔼 sigma : Bool, countingFeature b (Real.sqrt (b * (1 - b))) sigma u *
      countingFeature b (-Real.sqrt (b * (1 - b))) sigma v) = countingKernel b u v :=
  countingFeature_opposite (Real.sq_sqrt (mul_nonneg hb (sub_nonneg.mpr hb1))) u v

theorem countingFeature_sqrt_same {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (u v : ℝ) :
    (𝔼 sigma : Bool, countingFeature b (Real.sqrt (b * (1 - b))) sigma u *
      countingFeature b (Real.sqrt (b * (1 - b))) sigma v) = positiveCountingKernel b u v :=
  countingFeature_same (Real.sq_sqrt (mul_nonneg hb (sub_nonneg.mpr hb1))) u v

theorem countingKernel_one (u v : ℝ) : countingKernel 1 u v = u * v := by
  unfold countingKernel
  ring

theorem countingKernel_quarter (u v : ℝ) :
    countingKernel (1 / 4) u v = 3 / 8 + (3 / 8) * u + (3 / 8) * v - (1 / 8) * u * v := by
  unfold countingKernel
  ring

theorem positiveCountingKernel_nonneg {b u v : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ positiveCountingKernel b u v :=
  add_nonneg (sub_nonneg.mpr hb1) (mul_nonneg (mul_nonneg hb hu) hv)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def countingFeatureProduct {I X : Type*} [Fintype I] [DecidableEq I]
    (b t : ℝ) (f : I → X → ℝ) (sigma : I → Bool) (x : X) : ℝ :=
  ∏ i, countingFeature b t (sigma i) (f i x)

noncomputable def countingKernelProductAverage {I X Y : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] (b : ℝ) (f : I → X → ℝ) (g : I → Y → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, ∏ i, countingKernel b (f i x) (g i y)

noncomputable def positiveKernelGram {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (b : ℝ) (f : I → X → ℝ) : ℝ := 𝔼 x, 𝔼 y, ∏ i, positiveCountingKernel b (f i x) (f i y)

theorem countingFeatureProduct_pair {I X Y : Type*} [Fintype I] [DecidableEq I]
    (b t r : ℝ) (f : I → X → ℝ) (g : I → Y → ℝ) (x : X) (y : Y) :
    (𝔼 sigma : I → Bool, countingFeatureProduct b t f sigma x * countingFeatureProduct b r g sigma y) =
      ∏ i, (𝔼 sigma : Bool, countingFeature b t sigma (f i x) * countingFeature b r sigma (g i y)) := by
  classical
  simp only [countingFeatureProduct, ← Finset.prod_mul_distrib]
  exact (FixedDensity.prod_mean (fun i sigma => countingFeature b t sigma (f i x) *
    countingFeature b r sigma (g i y))).symm

theorem countingFeatureProduct_mean_pair {I X Y : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] (b t r : ℝ)
    (f : I → X → ℝ) (g : I → Y → ℝ) :
    (𝔼 sigma : I → Bool, (𝔼 x, countingFeatureProduct b t f sigma x) *
      (𝔼 y, countingFeatureProduct b r g sigma y)) =
      𝔼 x, 𝔼 y, ∏ i, (𝔼 sigma : Bool,
        countingFeature b t sigma (f i x) * countingFeature b r sigma (g i y)) := by
  simp_rw [Finset.expect_mul_expect]
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro y _
  exact countingFeatureProduct_pair b t r f g x y

theorem countingKernelProductAverage_factorization {I X Y : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] {b t : ℝ} (ht : t ^ 2 = b * (1 - b))
    (f : I → X → ℝ) (g : I → Y → ℝ) :
    countingKernelProductAverage b f g =
      𝔼 sigma : I → Bool, (𝔼 x, countingFeatureProduct b t f sigma x) *
        (𝔼 y, countingFeatureProduct b (-t) g sigma y) := by
  simpa only [countingFeature_opposite ht, countingKernelProductAverage] using
    (countingFeatureProduct_mean_pair b t (-t) f g).symm

theorem countingFeatureProduct_square {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    {b t : ℝ} (ht : t ^ 2 = b * (1 - b)) (f : I → X → ℝ) :
    (𝔼 sigma : I → Bool, (𝔼 x, countingFeatureProduct b t f sigma x) ^ 2) = positiveKernelGram b f := by
  simpa only [pow_two, countingFeature_same ht, positiveKernelGram] using
    countingFeatureProduct_mean_pair b t t f f

theorem positiveKernelGram_nonneg {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (f : I → X → ℝ) : 0 ≤ positiveKernelGram b f := by
  rw [← countingFeatureProduct_square (Real.sq_sqrt (mul_nonneg hb (sub_nonneg.mpr hb1))) f]
  exact Finset.expect_nonneg (fun _ _ => sq_nonneg _)

theorem countingKernelProductAverage_sq_le {I X Y : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (f : I → X → ℝ) (g : I → Y → ℝ) :
    countingKernelProductAverage b f g ^ 2 ≤ positiveKernelGram b f * positiveKernelGram b g := by
  let t := Real.sqrt (b * (1 - b))
  have ht : t ^ 2 = b * (1 - b) := Real.sq_sqrt (mul_nonneg hb (sub_nonneg.mpr hb1))
  have hnt : (-t) ^ 2 = b * (1 - b) := by simpa only [neg_sq] using ht
  rw [countingKernelProductAverage_factorization ht f g]
  calc
    _ ≤ (𝔼 sigma : I → Bool, (𝔼 x, countingFeatureProduct b t f sigma x) ^ 2) *
        (𝔼 sigma : I → Bool, (𝔼 y, countingFeatureProduct b (-t) g sigma y) ^ 2) :=
      Finset.expect_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = _ := by rw [countingFeatureProduct_square ht, countingFeatureProduct_square hnt]

theorem countingKernelProductAverage_abs_le {I X Y : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] {b A : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hA : 0 ≤ A)
    (f : I → X → ℝ) (g : I → Y → ℝ)
    (hf : positiveKernelGram b f ≤ A) (hg : positiveKernelGram b g ≤ A) :
    |countingKernelProductAverage b f g| ≤ A := by
  have hsq := (countingKernelProductAverage_sq_le hb hb1 f g).trans
    (mul_le_mul hf hg (positiveKernelGram_nonneg hb hb1 g) hA)
  nlinarith [sq_abs (countingKernelProductAverage b f g), abs_nonneg (countingKernelProductAverage b f g)]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def countingBernoulli {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    FiniteProbabilityWeights Bool where
  weight sigma := if sigma then b else 1 - b
  nonneg sigma := by cases sigma <;> simp <;> linarith
  total := by simp

theorem countingBernoulli_mean {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (u : ℝ) :
    (countingBernoulli hb hb1).mean (fun sigma => if sigma then u else 1) = 1 - b + b * u := by
  simpa [FiniteProbabilityWeights.mean, countingBernoulli] using add_comm (b * u) (1 - b)

theorem countingBernoulli_product {I : Type*} [Fintype I] [DecidableEq I]
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (u : I → ℝ) :
    (FiniteProbabilityWeights.pi (fun _ : I => countingBernoulli hb hb1)).mean
      (fun choice => ∏ i, if choice i then u i else 1) = ∏ i, (1 - b + b * u i) := by
  rw [FiniteProbabilityWeights.mean_pi_product (fun _ : I => countingBernoulli hb hb1)
    (fun i sigma => if sigma then u i else 1)]
  simp only [countingBernoulli_mean]

theorem positiveKernelGram_le_of_boolean_products {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    {b A : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (f : I → X → ℝ)
    (h : ∀ choice : I → Bool, (𝔼 x, 𝔼 y, ∏ i, if choice i then f i x * f i y else 1) ≤ A) :
    positiveKernelGram b f ≤ A := by
  classical
  let p := FiniteProbabilityWeights.pi (fun _ : I => countingBernoulli hb hb1)
  have hpoint (x y : X) : (∏ i, positiveCountingKernel b (f i x) (f i y)) =
      p.mean (fun choice => ∏ i, if choice i then f i x * f i y else 1) := by
    simpa only [positiveCountingKernel, mul_assoc] using
      (countingBernoulli_product hb hb1 (fun i => f i x * f i y)).symm
  calc
    positiveKernelGram b f =
        p.mean (fun choice => 𝔼 x, 𝔼 y, ∏ i, if choice i then f i x * f i y else 1) := by
      simp only [positiveKernelGram, hpoint, FiniteProbabilityWeights.mean_finset_expect]
    _ ≤ p.mean (fun _ => A) := p.mean_mono h
    _ = A := p.mean_const A

theorem countingKernelProductAverage_abs_le_of_boolean_products {I X Y : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] {b A : ℝ}
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hA : 0 ≤ A) (f : I → X → ℝ) (g : I → Y → ℝ)
    (hf : ∀ choice : I → Bool, (𝔼 x, 𝔼 y, ∏ i, if choice i then f i x * f i y else 1) ≤ A)
    (hg : ∀ choice : I → Bool, (𝔼 x, 𝔼 y, ∏ i, if choice i then g i x * g i y else 1) ≤ A) :
    |countingKernelProductAverage b f g| ≤ A :=
  countingKernelProductAverage_abs_le hb hb1 hA f g
    (positiveKernelGram_le_of_boolean_products hb hb1 f hf)
    (positiveKernelGram_le_of_boolean_products hb hb1 g hg)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem countingKernelProductAverage_outer_sq_le {I X Y Z : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Fintype Z]
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (f : Z → I → X → ℝ) (g : Z → I → Y → ℝ) :
    (𝔼 z, countingKernelProductAverage b (f z) (g z)) ^ 2 ≤
      (𝔼 z, positiveKernelGram b (f z)) * (𝔼 z, positiveKernelGram b (g z)) := by
  let t := Real.sqrt (b * (1 - b))
  have ht : t ^ 2 = b * (1 - b) := Real.sq_sqrt (mul_nonneg hb (sub_nonneg.mpr hb1))
  have hnt : (-t) ^ 2 = b * (1 - b) := by simpa only [neg_sq] using ht
  let U : Z × (I → Bool) → ℝ := fun q => 𝔼 x, countingFeatureProduct b t (f q.1) q.2 x
  let V : Z × (I → Bool) → ℝ := fun q => 𝔼 y, countingFeatureProduct b (-t) (g q.1) q.2 y
  have hleft : (𝔼 q, U q * V q) = 𝔼 z, countingKernelProductAverage b (f z) (g z) := by
    rw [expect_prod_split]
    simp only [U, V, ← countingKernelProductAverage_factorization ht]
  have hrightU : (𝔼 q, U q ^ 2) = 𝔼 z, positiveKernelGram b (f z) := by
    rw [expect_prod_split]
    simp only [U, countingFeatureProduct_square ht]
  have hrightV : (𝔼 q, V q ^ 2) = 𝔼 z, positiveKernelGram b (g z) := by
    rw [expect_prod_split]
    simp only [V, countingFeatureProduct_square hnt]
  simpa only [hleft, hrightU, hrightV] using
    Finset.expect_mul_sq_le_sq_mul_sq Finset.univ U V

theorem mean_positiveKernelGram_le_of_boolean_products {I X Z : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
    {b A : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (f : Z → I → X → ℝ)
    (h : ∀ choice : I → Bool,
      (𝔼 z, 𝔼 x, 𝔼 y, ∏ i, if choice i then f z i x * f z i y else 1) ≤ A) :
    (𝔼 z, positiveKernelGram b (f z)) ≤ A := by
  classical
  let p := FiniteProbabilityWeights.pi (fun _ : I => countingBernoulli hb hb1)
  have hpoint (z : Z) (x y : X) : (∏ i, positiveCountingKernel b (f z i x) (f z i y)) =
      p.mean (fun choice => ∏ i, if choice i then f z i x * f z i y else 1) := by
    simpa only [positiveCountingKernel, mul_assoc] using
      (countingBernoulli_product hb hb1 (fun i => f z i x * f z i y)).symm
  calc
    (𝔼 z, positiveKernelGram b (f z)) =
        p.mean (fun choice => 𝔼 z, 𝔼 x, 𝔼 y, ∏ i, if choice i then f z i x * f z i y else 1) := by
      simp only [positiveKernelGram, hpoint, FiniteProbabilityWeights.mean_finset_expect]
    _ ≤ p.mean (fun _ => A) := p.mean_mono h
    _ = A := p.mean_const A

theorem countingKernelProductAverage_outer_abs_le {I X Y Z : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Fintype Z]
    {b A : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hA : 0 ≤ A)
    (f : Z → I → X → ℝ) (g : Z → I → Y → ℝ)
    (hf : ∀ choice : I → Bool,
      (𝔼 z, 𝔼 x, 𝔼 y, ∏ i, if choice i then f z i x * f z i y else 1) ≤ A)
    (hg : ∀ choice : I → Bool,
      (𝔼 z, 𝔼 x, 𝔼 y, ∏ i, if choice i then g z i x * g z i y else 1) ≤ A) :
    |𝔼 z, countingKernelProductAverage b (f z) (g z)| ≤ A := by
  have hsq := (countingKernelProductAverage_outer_sq_le hb hb1 f g).trans
    (mul_le_mul (mean_positiveKernelGram_le_of_boolean_products hb hb1 f hf)
      (mean_positiveKernelGram_le_of_boolean_products hb hb1 g hg)
      (Finset.expect_nonneg (fun z _ => positiveKernelGram_nonneg hb hb1 (g z))) hA)
  nlinarith [sq_abs (𝔼 z, countingKernelProductAverage b (f z) (g z)),
    abs_nonneg (𝔼 z, countingKernelProductAverage b (f z) (g z))]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CountingDeficitDetection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def countingKernelAverage {X : Type*} [Fintype X]
    (b : ℝ) (w f g : X → ℝ) : ℝ := 𝔼 x, w x * countingKernel b (f x) (g x)

theorem countingKernelAverage_one {X : Type*} [Fintype X] (w f g : X → ℝ) :
    countingKernelAverage 1 w f g = 𝔼 x, w x * f x * g x := by
  simp only [countingKernelAverage, countingKernel_one, mul_assoc]

theorem countingKernelAverage_quarter {X : Type*} [Fintype X] (w f g : X → ℝ) :
    countingKernelAverage (1 / 4) w f g =
      (3 / 8) * (𝔼 x, w x) + (3 / 8) * (𝔼 x, w x * f x) +
      (3 / 8) * (𝔼 x, w x * g x) - (1 / 8) * (𝔼 x, w x * f x * g x) := by
  have hpoint (x) : w x * countingKernel (1 / 4) (f x) (g x) =
      (3 / 8) * w x + (3 / 8) * (w x * f x) +
      (3 / 8) * (w x * g x) - (1 / 8) * (w x * f x * g x) := by
    rw [countingKernel_quarter]
    ring
  simp only [countingKernelAverage, hpoint, Finset.expect_add_distrib,
    Finset.expect_sub_distrib, ← Finset.mul_expect]

theorem quarterKernel_deficit_surplus {A00 A10 A01 A11 tau : ℝ}
    (h00 : |A00 - 1| ≤ tau / 18) (h10 : |A10 - 1| ≤ tau / 18)
    (h01 : |A01 - 1| ≤ tau / 18) (h11 : A11 < 1 - tau) :
    1 + tau / 16 < (3 / 8) * A00 + (3 / 8) * A10 + (3 / 8) * A01 - (1 / 8) * A11 := by
  obtain ⟨h00l, _⟩ := abs_le.mp h00
  obtain ⟨h10l, _⟩ := abs_le.mp h10
  obtain ⟨h01l, _⟩ := abs_le.mp h01
  linarith

theorem exists_countingKernel_surplus {X : Type*} [Fintype X] {tau : ℝ} (htau : 0 < tau)
    (w f g : X → ℝ) (h00 : |(𝔼 x, w x) - 1| ≤ tau / 18)
    (h10 : |(𝔼 x, w x * f x) - 1| ≤ tau / 18)
    (h01 : |(𝔼 x, w x * g x) - 1| ≤ tau / 18)
    (hbad : tau < |(𝔼 x, w x * f x * g x) - 1|) :
    ∃ b : ℝ, (b = 1 ∨ b = 1 / 4) ∧ 1 + tau / 16 < countingKernelAverage b w f g := by
  rcases lt_abs.mp hbad with hsurplus | hdeficit
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [countingKernelAverage_one]
    linarith
  · refine ⟨1 / 4, Or.inr rfl, ?_⟩
    rw [countingKernelAverage_quarter]
    exact quarterKernel_deficit_surplus h00 h10 h01 (by linarith)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FiniteKernelCounting
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem subset_counting_error_scale {m n : ℕ} (hmn : m < n) {delta : ℝ} (hdelta : 0 ≤ delta) :
    (18 : ℝ) ^ m * delta ≤ ((18 : ℝ) ^ n * delta) / 18 := by
  calc
    (18 : ℝ) ^ m * delta = ((18 : ℝ) ^ (m + 1) * delta) / 18 := by rw [pow_succ]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hdelta)
      (by norm_num)

theorem finite_products_near_one_of_kernel_bound {I X : Type*}
    [DecidableEq I] [Fintype X] [Nonempty X] (s : ℕ) {delta : ℝ} (hdelta : 0 < delta)
    (F : I → X → ℝ) (hmean : ∀ i, |(𝔼 x, F i x) - 1| ≤ delta)
    (hkernel : ∀ (S : Finset I), S.card ≤ s → ∀ i j : I, i ∉ S → j ∉ S → i ≠ j →
      ∀ b : ℝ, (b = 1 ∨ b = 1 / 4) →
        countingKernelAverage b (fun x => ∏ k ∈ S, F k x) (F i) (F j) ≤ 1 + delta / 16)
    (T : Finset I) (hT : T.card ≤ s + 2) :
    |(𝔼 x, ∏ i ∈ T, F i x) - 1| ≤ (18 : ℝ) ^ T.card * delta := by
  induction T using Finset.strongInductionOn
  rename_i T ih
  rcases T.eq_empty_or_nonempty with rfl | hnonempty
  · simp only [Finset.prod_empty, Fintype.expect_const, sub_self, abs_zero,
      Finset.card_empty, pow_zero, one_mul]
    exact le_of_lt hdelta
  by_cases hsmall : T.card ≤ 1
  · obtain ⟨i, hi⟩ := hnonempty
    have heq : T = {i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hi, fun j hj => Finset.card_le_one.mp hsmall j hj i hi⟩
    rw [heq]
    simp only [Finset.prod_singleton, Finset.card_singleton, pow_one]
    exact (hmean i).trans (by linarith)
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
  let S := (T.erase i).erase j
  have hj' : j ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
  have hSi : i ∉ S := by simp [S]
  have hSj : j ∉ S := by simp [S]
  have hSji : insert j S = T.erase i := Finset.insert_erase hj'
  have hSij : insert i S = T.erase j := by
    dsimp [S]
    rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hij, hi⟩)]
  have hform : T = insert i (insert j S) := by rw [hSji, Finset.insert_erase hi]
  have hScard : S.card ≤ s := by
    dsimp [S]
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi]
    omega
  have hproper (U : Finset I) (hU : U ⊂ T) :
      |(𝔼 x, ∏ k ∈ U, F k x) - 1| ≤ ((18 : ℝ) ^ T.card * delta) / 18 :=
    (ih U hU ((Finset.card_le_card (le_of_lt hU)).trans hT)).trans
      (subset_counting_error_scale (Finset.card_lt_card hU) (le_of_lt hdelta))
  have h00 := hproper S (lt_of_le_of_lt (Finset.erase_subset j (T.erase i))
    (Finset.erase_ssubset hi))
  have h10 : |(𝔼 x, (∏ k ∈ S, F k x) * F i x) - 1| ≤
      ((18 : ℝ) ^ T.card * delta) / 18 := by
    have h := hproper (insert i S) (by rw [hSij]; exact Finset.erase_ssubset hj)
    simpa only [Finset.prod_insert hSi, mul_comm] using h
  have h01 : |(𝔼 x, (∏ k ∈ S, F k x) * F j x) - 1| ≤
      ((18 : ℝ) ^ T.card * delta) / 18 := by
    have h := hproper (insert j S) (by rw [hSji]; exact Finset.erase_ssubset hi)
    simpa only [Finset.prod_insert hSj, mul_comm] using h
  have hprod (x : X) : (∏ k ∈ T, F k x) = (∏ k ∈ S, F k x) * F i x * F j x := by
    rw [hform, Finset.prod_insert (by simp [hij, hSi]), Finset.prod_insert hSj]
    ring
  by_contra! hbad
  simp only [hprod] at hbad
  obtain ⟨b, hb, hsurplus⟩ := exists_countingKernel_surplus
    (mul_pos (pow_pos (by norm_num) _) hdelta) (fun x => ∏ k ∈ S, F k x)
    (F i) (F j) h00 h10 h01 hbad
  have hu := hkernel S hScard i j hSi hSj hij b hb
  have hscale : delta ≤ (18 : ℝ) ^ T.card * delta := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (show (1 : ℝ) ≤ 18 by norm_num)) (le_of_lt hdelta)
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ParametricFullResidueCoveredExtension
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule
open scoped Classical NNReal Matrix

theorem exists_normalized_full_residue_map
    {D E : Type*} [Fintype D] [Fintype E] {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ D))
    (bW : Basis E ℤ (latticeSection (standardEuclideanLattice D) W))
    (b : Basis (Fin n) ℝ Wᗮ)
    (hb : span ℤ (Set.range b) = projectedIntegerLattice W) (q : ℕ) [NeZero q] :
    ∃ r : (D → ZMod q) → (Fin n ⊕ E → ZMod q),
      ∀ (z : Fin n → ℤ) (w : E → ℤ),
        r (fun i => (latticeDeckInteger W bW b hb z w i : ZMod q)) =
          Sum.elim (fun i => (z i : ZMod q)) (fun i => (w i : ZMod q)) := by
  obtain ⟨A, _hA, hres⟩ := standardLatticeCoordinates_residue W bW b hb q
  refine ⟨fun a => integerResidueMatrix A q *ᵥ a, ?_⟩
  intro z w
  change integerResidueMatrix A q *ᵥ
    integerResidueMap D q (latticeDeckInteger W bW b hb z w) = _
  rw [← hres, latticeDeckInteger_coordinates]
  funext i
  cases i <;> rfl

theorem exists_layered_full_residue_extension
    {M : Type*} [Fintype M] {D E : M → Type*}
    [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (E j)] {n : M → ℕ}
    (W : ∀ j, Submodule ℝ (EuclideanSpace ℝ (D j)))
    (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (D j)) (W j)))
    (b : ∀ j, Basis (Fin (n j)) ℝ (W j)ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (W j))
    (q : ℕ) [NeZero q]
    (f : (∀ j, Fin (n j) ⊕ E j → ZMod q) → ((Σ j, D j) → ℝ) → ℂ)
    (L B : ℝ≥0) (hf : ∀ a, LipschitzWith L (f a)) (hbound : ∀ a v, ‖f a v‖ ≤ B) :
    ∃ g : ((Σ j, D j) → UnitAddCircle) → ℂ,
      LipschitzWith (2 * max (L * q) (4 * B * q)) g ∧ (∀ y, ‖g y‖ ≤ 2 * B) ∧
      ∀ (x : ∀ j, W j × (Fin (n j) → ℤ)) (w : ∀ j, E j → ℤ),
        (∀ j i, |normalizedLatticePoint (W j) (b j) (x j) i| ≤ 1 / 4) →
        g (fun a => (((normalizedLatticeRepresentative (W a.1) (b a.1) (hb a.1) (x a.1) +
          ((bW a.1).equivFun.symm (w a.1)).val).val a.2 / q : ℝ) : UnitAddCircle)) =
        f (fun j => Sum.elim (fun i => ((x j).2 i : ZMod q)) (fun i => (w j i : ZMod q)))
          (fun a => normalizedLatticePoint (W a.1) (b a.1) (x a.1) a.2) := by
  choose r hr using (fun j => exists_normalized_full_residue_map (W j) (bW j) (b j) (hb j) q)
  let label : ((Σ j, D j) → ZMod q) → (∀ j, Fin (n j) ⊕ E j → ZMod q) :=
    fun a j => r j (fun i => a ⟨j, i⟩)
  obtain ⟨g, hg, hgb, hvalue⟩ := exists_integer_quarter_cover_extension q
    (fun a v => f (label a) v) L B (fun a => hf (label a)) (fun a v => hbound (label a) v)
  refine ⟨g, hg, hgb, ?_⟩
  intro x w hx
  let β : (Σ j, D j) → ℤ := fun a =>
    latticeDeckInteger (W a.1) (bW a.1) (b a.1) (hb a.1) (x a.1).2 (w a.1) a.2
  let v : (Σ j, D j) → ℝ := fun a => normalizedLatticePoint (W a.1) (b a.1) (x a.1) a.2
  have hlabel : label (fun a => (β a : ZMod q)) =
      fun j => Sum.elim (fun i => ((x j).2 i : ZMod q)) (fun i => (w j i : ZMod q)) := by
    funext j
    exact hr j (x j).2 (w j)
  have h := hvalue β v (fun a => hx a.1 a.2)
  rw [hlabel] at h
  have hpoint : (fun a => ((((β a : ℝ) + v a) / q : ℝ) : UnitAddCircle)) =
      fun a => (((normalizedLatticeRepresentative (W a.1) (b a.1) (hb a.1) (x a.1) +
        ((bW a.1).equivFun.symm (w a.1)).val).val a.2 / q : ℝ) : UnitAddCircle) := by
    funext a
    have he := congrArg (fun z : EuclideanSpace ℝ (D a.1) => z a.2)
      (normalizedDeckPoint_identity (W a.1) (bW a.1) (b a.1) (hb a.1) (x a.1) (w a.1))
    change (normalizedLatticeRepresentative (W a.1) (b a.1) (hb a.1) (x a.1) +
      ((bW a.1).equivFun.symm (w a.1)).val).val a.2 = v a + (β a : ℝ) at he
    rw [he, add_comm (β a : ℝ)]
  simpa only [hpoint] using h

end Erdos3

end

section

namespace Erdos3
open Module Submodule
open scoped Classical NNReal

theorem intCast_eq_residue_val_of_dvd {q d : ℕ} [NeZero d]
    (hqd : q ∣ d) (z : ℤ) (r : ZMod d) (hz : (z : ZMod d) = r) :
    (z : ZMod q) = (r.val : ZMod q) := by
  rw [← Int.cast_natCast]
  apply (ZMod.intCast_eq_intCast_iff z (r.val : ℤ) q).mpr
  apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hqd)
  apply (ZMod.intCast_eq_intCast_iff z (r.val : ℤ) d).mp
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hz

theorem exists_layered_full_residue_covered_extension
    {M : Type*} [Fintype M] {D E : M → Type*}
    [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (E j)] {n : M → ℕ}
    (W : ∀ j, Submodule ℝ (EuclideanSpace ℝ (D j)))
    (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (D j)) (W j)))
    (b : ∀ j, Basis (Fin (n j)) ℝ (W j)ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (W j))
    (q d : ℕ) [NeZero q] [NeZero d] (hqd : q ∣ d)
    (f : (∀ j, Fin (n j) ⊕ E j → ZMod q) → ((Σ j, D j) → ℝ) → ℂ)
    (L B : ℝ≥0) (hf : ∀ a, LipschitzWith L (f a)) (hbound : ∀ a v, ‖f a v‖ ≤ B) :
    ∃ g : ((Σ j, D j) → UnitAddCircle) → ℂ,
      LipschitzWith (2 * max (L * q) (4 * B * q)) g ∧ (∀ y, ‖g y‖ ≤ 2 * B) ∧
      ∀ (u : ∀ j, W j) (x : ∀ j, W j × (Fin (n j) → ℤ)) (r : ∀ j, E j → ZMod d),
        (∀ j, (QuotientAddGroup.mk ((d : ℝ)⁻¹ • u j) : W j ⧸
          (latticeSection (standardEuclideanLattice (D j)) (W j)).toAddSubgroup) =
            normalizedCoveredChart (W j) (b j) (hb j) (bW j) d (x j, r j)) →
        (∀ j i, |normalizedLatticePoint (W j) (b j) (x j) i| ≤ 1 / 4) →
        g (fun a => (((u a.1).val a.2 / q : ℝ) : UnitAddCircle)) =
          f (fun j => Sum.elim (fun i => ((x j).2 i : ZMod q)) (fun i => ((r j i).val : ZMod q)))
            (fun a => normalizedLatticePoint (W a.1) (b a.1) (x a.1) a.2) := by
  obtain ⟨g, hg, hgb, hvalue⟩ := exists_layered_full_residue_extension W bW b hb q f L B hf hbound
  refine ⟨g, hg, hgb, ?_⟩
  intro u x r hu hx
  choose w hw hr using (fun j =>
    exists_covered_representative_offset (W j) (bW j) (b j) (hb j) d
      ((d : ℝ)⁻¹ • u j) (x j) (r j) (hu j))
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [smul_smul, mul_inv_cancel₀ hd, one_smul] at hw
  have he : (fun j => Sum.elim (fun i => ((x j).2 i : ZMod q)) (fun i => (w j i : ZMod q))) =
      (fun j => Sum.elim (fun i => ((x j).2 i : ZMod q)) (fun i => ((r j i).val : ZMod q))) := by
    funext j i
    cases i with
    | inl i => rfl
    | inr i => exact intCast_eq_residue_val_of_dvd hqd (w j i) (r j i) (congrFun (hr j) i)
  simpa only [hw, he] using hvalue x w hx

end Erdos3

end

section

namespace Erdos3

open Module Submodule
open scoped Classical NNReal Matrix

theorem exists_parametric_layered_full_residue_extension
    {Y : Type*} [PseudoMetricSpace Y]
    {M : Type*} [Fintype M] {D E : M → Type*}
    [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (E j)] {n : M → ℕ}
    (W : ∀ j, Submodule ℝ (EuclideanSpace ℝ (D j)))
    (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (D j)) (W j)))
    (b : ∀ j, Basis (Fin (n j)) ℝ (W j)ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (W j))
    (q : ℕ) [NeZero q]
    (f : (∀ j, Fin (n j) ⊕ E j → ZMod q) → Y × ((Σ j, D j) → ℝ) → ℂ)
    (L B : ℝ≥0) (hf : ∀ a, LipschitzWith L (f a)) (hbound : ∀ a v, ‖f a v‖ ≤ B) :
    ∃ g : Y × ((Σ j, D j) → UnitAddCircle) → ℂ,
      LipschitzWith (2 * max (L * max 1 (q : ℝ≥0)) (4 * B * q)) g ∧ (∀ y, ‖g y‖ ≤ 2 * B) ∧
      ∀ (y : Y) (x : ∀ j, W j × (Fin (n j) → ℤ)) (w : ∀ j, E j → ℤ),
        (∀ j i, |normalizedLatticePoint (W j) (b j) (x j) i| ≤ 1 / 4) →
        g (y, fun a => (((normalizedLatticeRepresentative (W a.1) (b a.1) (hb a.1) (x a.1) +
          ((bW a.1).equivFun.symm (w a.1)).val).val a.2 / q : ℝ) : UnitAddCircle)) =
        f (fun j => Sum.elim (fun i => ((x j).2 i : ZMod q)) (fun i => (w j i : ZMod q)))
          (y, fun a => normalizedLatticePoint (W a.1) (b a.1) (x a.1) a.2) := by
  choose r hr using (fun j => exists_normalized_full_residue_map (W j) (bW j) (b j) (hb j) q)
  let label : ((Σ j, D j) → ZMod q) → (∀ j, Fin (n j) ⊕ E j → ZMod q) :=
    fun a j => r j (fun i => a ⟨j, i⟩)
  obtain ⟨g, hg, hgb, hvalue⟩ := exists_parametric_integer_quarter_cover_extension q
    (fun a v => f (label a) v) L B (fun a => hf (label a)) (fun a v => hbound (label a) v)
  refine ⟨g, hg, hgb, ?_⟩
  intro y x w hx
  let β : (Σ j, D j) → ℤ := fun a =>
    latticeDeckInteger (W a.1) (bW a.1) (b a.1) (hb a.1) (x a.1).2 (w a.1) a.2
  let v : (Σ j, D j) → ℝ := fun a => normalizedLatticePoint (W a.1) (b a.1) (x a.1) a.2
  have hlabel : label (fun a => (β a : ZMod q)) =
      fun j => Sum.elim (fun i => ((x j).2 i : ZMod q)) (fun i => (w j i : ZMod q)) := by
    funext j
    exact hr j (x j).2 (w j)
  have h := hvalue β y v (fun a => hx a.1 a.2)
  rw [hlabel] at h
  have hpoint : (fun a => ((((β a : ℝ) + v a) / q : ℝ) : UnitAddCircle)) =
      fun a => (((normalizedLatticeRepresentative (W a.1) (b a.1) (hb a.1) (x a.1) +
        ((bW a.1).equivFun.symm (w a.1)).val).val a.2 / q : ℝ) : UnitAddCircle) := by
    funext a
    have he := congrArg (fun z : EuclideanSpace ℝ (D a.1) => z a.2)
      (normalizedDeckPoint_identity (W a.1) (bW a.1) (b a.1) (hb a.1) (x a.1) (w a.1))
    change (normalizedLatticeRepresentative (W a.1) (b a.1) (hb a.1) (x a.1) +
      ((bW a.1).equivFun.symm (w a.1)).val).val a.2 = v a + (β a : ℝ) at he
    rw [he, add_comm (β a : ℝ)]
  simpa only [hpoint] using h

end Erdos3

end

section

namespace Erdos3

open Module Submodule
open scoped Classical NNReal

theorem exists_parametric_layered_full_residue_covered_extension
    {Y : Type*} [PseudoMetricSpace Y]
    {M : Type*} [Fintype M] {D E : M → Type*}
    [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (E j)] {n : M → ℕ}
    (W : ∀ j, Submodule ℝ (EuclideanSpace ℝ (D j)))
    (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (D j)) (W j)))
    (b : ∀ j, Basis (Fin (n j)) ℝ (W j)ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (W j))
    (q d : ℕ) [NeZero q] [NeZero d] (hqd : q ∣ d)
    (f : (∀ j, Fin (n j) ⊕ E j → ZMod q) → Y × ((Σ j, D j) → ℝ) → ℂ)
    (L B : ℝ≥0) (hf : ∀ a, LipschitzWith L (f a)) (hbound : ∀ a v, ‖f a v‖ ≤ B) :
    ∃ g : Y × ((Σ j, D j) → UnitAddCircle) → ℂ,
      LipschitzWith (2 * max (L * max 1 (q : ℝ≥0)) (4 * B * q)) g ∧ (∀ y, ‖g y‖ ≤ 2 * B) ∧
      ∀ (y : Y) (u : ∀ j, W j) (x : ∀ j, W j × (Fin (n j) → ℤ)) (r : ∀ j, E j → ZMod d),
        (∀ j, (QuotientAddGroup.mk ((d : ℝ)⁻¹ • u j) : W j ⧸
          (latticeSection (standardEuclideanLattice (D j)) (W j)).toAddSubgroup) =
            normalizedCoveredChart (W j) (b j) (hb j) (bW j) d (x j, r j)) →
        (∀ j i, |normalizedLatticePoint (W j) (b j) (x j) i| ≤ 1 / 4) →
        g (y, fun a => (((u a.1).val a.2 / q : ℝ) : UnitAddCircle)) =
          f (fun j => Sum.elim (fun i => ((x j).2 i : ZMod q)) (fun i => ((r j i).val : ZMod q)))
            (y, fun a => normalizedLatticePoint (W a.1) (b a.1) (x a.1) a.2) := by
  obtain ⟨g, hg, hgb, hvalue⟩ := exists_parametric_layered_full_residue_extension W bW b hb q f L B hf hbound
  refine ⟨g, hg, hgb, ?_⟩
  intro y u x r hu hx
  choose w hw hr using (fun j =>
    exists_covered_representative_offset (W j) (bW j) (b j) (hb j) d
      ((d : ℝ)⁻¹ • u j) (x j) (r j) (hu j))
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [smul_smul, mul_inv_cancel₀ hd, one_smul] at hw
  have he : (fun j => Sum.elim (fun i => ((x j).2 i : ZMod q)) (fun i => (w j i : ZMod q))) =
      (fun j => Sum.elim (fun i => ((x j).2 i : ZMod q)) (fun i => ((r j i).val : ZMod q))) := by
    funext j i
    cases i with
    | inl i => rfl
    | inr i => exact intCast_eq_residue_val_of_dvd hqd (w j i) (r j i) (congrFun (hr j) i)
  simpa only [hw, he] using hvalue y x w hx

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CoveredPolynomialSiteFactor
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped NNReal

noncomputable def coverCoordinatePolynomial {X D : Type*} [Fintype D]
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (q : ℕ) (p : VectorPolynomial X ℝ W) :
    VectorPolynomial X ℝ (D → ℝ) :=
  map ((q : ℝ)⁻¹ • ((EuclideanSpace.equiv D ℝ).toLinearMap.comp W.subtype)) p

theorem coverCoordinatePolynomial_eval {X D : Type*} [Fintype D]
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (q : ℕ) (p : VectorPolynomial X ℝ W) (t : X → ℝ) :
    eval t (coverCoordinatePolynomial W q p) = fun i => (eval t p).val i / q := by
  rw [coverCoordinatePolynomial, eval_map]
  funext i
  change (q : ℝ)⁻¹ * (eval t p).val i = (eval t p).val i / q
  ring

theorem coverCoordinatePolynomial_degree {X D : Type*} [Fintype D]
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (q : ℕ) (p : VectorPolynomial X ℝ W)
    {w : X → ℕ} {d : ℕ} (hp : DegreeLE w d p) :
    DegreeLE w d (coverCoordinatePolynomial W q p) := hp.map _

noncomputable def coverPolynomialOrbit {X M : Type*} {D : M → Type*} [∀ j, Fintype (D j)]
    (W : ∀ j, Submodule ℝ (EuclideanSpace ℝ (D j))) (q : ℕ)
    (p : ∀ j, VectorPolynomial X ℝ (W j)) (t : X → ℝ) : (Σ j, D j) → UnitAddCircle :=
  fun a => (eval t (coverCoordinatePolynomial (W a.1) q (p a.1)) a.2 : UnitAddCircle)

theorem coverPolynomialOrbit_eq {X M : Type*} {D : M → Type*} [∀ j, Fintype (D j)]
    (W : ∀ j, Submodule ℝ (EuclideanSpace ℝ (D j))) (q : ℕ)
    (p : ∀ j, VectorPolynomial X ℝ (W j)) (t : X → ℝ) :
    coverPolynomialOrbit W q p t = fun a => (((eval t (p a.1)).val a.2 / q : ℝ) : UnitAddCircle) := by
  funext a
  rw [coverPolynomialOrbit, coverCoordinatePolynomial_eval]

variable {X M : Type*} [Fintype M] {D E : M → Type*}
variable [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (E j)]
variable {n : M → ℕ}
variable (W : ∀ j, Submodule ℝ (EuclideanSpace ℝ (D j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (D j)) (W j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (W j)ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (W j))
variable (q : ℕ) [NeZero q]

include bW in
theorem exists_layered_cover_polynomial_site_factor
    (f : (∀ j, Fin (n j) → ZMod q) → ((Σ j, D j) → ℝ) → ℂ) (L B : ℝ≥0)
    (hf : ∀ a, LipschitzWith L (f a)) (hbound : ∀ a x, ‖f a x‖ ≤ B) :
    ∃ g : ((Σ j, D j) → UnitAddCircle) → ℂ,
      LipschitzWith (2 * max (L * q) (4 * B * q)) g ∧ (∀ y, ‖g y‖ ≤ 2 * B) ∧
      ∀ (p : ∀ j, VectorPolynomial X ℝ (W j)) (t : X → ℝ)
        (x : ∀ j, W j × (Fin (n j) → ℤ)),
        (∀ j, (QuotientAddGroup.mk (eval t (p j)) : W j ⧸
          (latticeSection (standardEuclideanLattice (D j)) (W j)).toAddSubgroup) =
            normalizedLatticeQuotient (W j) (b j) (hb j) (x j)) →
        (∀ j i, |normalizedLatticePoint (W j) (b j) (x j) i| ≤ 1 / 4) →
        g (coverPolynomialOrbit W q p t) =
          f (fun j i => ((x j).2 i : ZMod q))
            (fun a => normalizedLatticePoint (W a.1) (b a.1) (x a.1) a.2) := by
  obtain ⟨g, hg, hgb, hvalue⟩ := exists_layered_cover_site_extension W bW b hb q f L B hf hbound
  refine ⟨g, hg, hgb, ?_⟩
  intro p t x hu hx
  rw [coverPolynomialOrbit_eq]
  exact hvalue (fun j => eval t (p j)) x hu hx

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped NNReal Classical

noncomputable def coveredSiteCoordinatePolynomial {X D : Type*} [Fintype D]
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (q d : ℕ) (p : VectorPolynomial X ℝ W) :
    VectorPolynomial X ℝ (D → ℝ) :=
  coverCoordinatePolynomial W q (map ((d : ℝ) • LinearMap.id) p)

theorem coveredSiteCoordinatePolynomial_eval {X D : Type*} [Fintype D]
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (q d : ℕ) (p : VectorPolynomial X ℝ W)
    (t : X → ℝ) :
    eval t (coveredSiteCoordinatePolynomial W q d p) =
      fun i => (d : ℝ) * (eval t p).val i / q := by
  rw [coveredSiteCoordinatePolynomial, coverCoordinatePolynomial_eval, eval_map]
  rfl

theorem coveredSiteCoordinatePolynomial_degree {X D : Type*} [Fintype D]
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (q d : ℕ) (p : VectorPolynomial X ℝ W)
    {weight : X → ℕ} {degree : ℕ} (hp : DegreeLE weight degree p) :
    DegreeLE weight degree (coveredSiteCoordinatePolynomial W q d p) :=
  coverCoordinatePolynomial_degree W q _ (hp.map _)

theorem exists_layered_covered_polynomial_site_factor
    {X M : Type*} [Fintype M] {D E : M → Type*}
    [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (E j)] {n : M → ℕ}
    (W : ∀ j, Submodule ℝ (EuclideanSpace ℝ (D j)))
    (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (D j)) (W j)))
    (b : ∀ j, Basis (Fin (n j)) ℝ (W j)ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (W j))
    (q d : ℕ) [NeZero q] [NeZero d]
    (f : (∀ j, Fin (n j) ⊕ E j → ZMod q) → ((Σ j, D j) → ℝ) → ℂ)
    (L B : ℝ≥0) (hf : ∀ a, LipschitzWith L (f a)) (hbound : ∀ a v, ‖f a v‖ ≤ B) :
    ∃ g : ((Σ j, D j) → UnitAddCircle) → ℂ,
      LipschitzWith (2 * max (L * q) (4 * B * q)) g ∧ (∀ y, ‖g y‖ ≤ 2 * B) ∧
      ∀ (p : ∀ j, VectorPolynomial X ℝ (W j)) (t : X → ℝ)
        (x : ∀ j, W j × (Fin (n j) → ℤ)) (r : ∀ j, E j → ZMod d),
        (∀ j, (QuotientAddGroup.mk (eval t (p j)) : W j ⧸
          (latticeSection (standardEuclideanLattice (D j)) (W j)).toAddSubgroup) =
            normalizedCoveredChart (W j) (b j) (hb j) (bW j) d (x j, r j)) →
        (∀ j i, |normalizedLatticePoint (W j) (b j) (x j) i| ≤ 1 / 4) →
        ∃ w : ∀ j, E j → ℤ,
          (∀ j, normalizedLatticeRepresentative (W j) (b j) (hb j) (x j) +
            ((bW j).equivFun.symm (w j)).val = (d : ℝ) • eval t (p j)) ∧
          (∀ j, integerResidueMap (E j) d (w j) = r j) ∧
          g (fun a => (eval t (coveredSiteCoordinatePolynomial (W a.1) q d (p a.1)) a.2 :
            UnitAddCircle)) =
          f (fun j => Sum.elim (fun i => ((x j).2 i : ZMod q)) (fun i => (w j i : ZMod q)))
            (fun a => normalizedLatticePoint (W a.1) (b a.1) (x a.1) a.2) := by
  obtain ⟨g, hg, hgb, hvalue⟩ := exists_layered_full_residue_extension W bW b hb q f L B hf hbound
  refine ⟨g, hg, hgb, ?_⟩
  intro p t x r hu hx
  choose w hw hr using (fun j =>
    exists_covered_representative_offset (W j) (bW j) (b j) (hb j) d (eval t (p j)) (x j) (r j) (hu j))
  refine ⟨w, hw, hr, ?_⟩
  have h := hvalue x w hx
  simpa only [hw, coveredSiteCoordinatePolynomial_eval, Submodule.coe_smul,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CoefficientDeckResidueMask
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule
open scoped Matrix

variable {D I : Type*} [Fintype D] [DecidableEq D] [Fintype I] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D))
variable (bW : Basis I ℤ (latticeSection (standardEuclideanLattice D) W))
variable (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
variable (q : ℕ) [NeZero q]

noncomputable def normalizedDeckResidueRead (a : D → ZMod q) : Fin n ⊕ I → ZMod q :=
  integerResidueMatrix (Classical.choose (standardLatticeCoordinates_residue W bW b hb q)) q
    *ᵥ (-a)

theorem normalizedDeckResidueRead_neg_integer (β : D → ℤ) :
    normalizedDeckResidueRead W bW b hb q (fun i => -(β i : ZMod q)) =
      integerResidueMap (Fin n ⊕ I) q (standardLatticeCoordinates W bW b hb β) := by
  have hres := (Classical.choose_spec (standardLatticeCoordinates_residue W bW b hb q)).2 β
  unfold normalizedDeckResidueRead
  rw [show -(fun i => -(β i : ZMod q)) = integerResidueMap D q β by
    funext i
    exact neg_neg _]
  exact hres.symm

theorem normalizedDeckResidueRead_latticeDeckInteger (z : Fin n → ℤ) (w : I → ℤ) :
    normalizedDeckResidueRead W bW b hb q
        (fun i => -(latticeDeckInteger W bW b hb z w i : ZMod q)) =
      Sum.elim (fun i => (z i : ZMod q)) (fun i => (w i : ZMod q)) := by
  rw [normalizedDeckResidueRead_neg_integer, latticeDeckInteger_coordinates]
  funext i
  cases i <;> rfl

theorem normalizedDeckResidueRead_neg_latticeDeckInteger (z : Fin n → ℤ) (w : I → ℤ) :
    normalizedDeckResidueRead W bW b hb q
        (integerResidueMap D q (-latticeDeckInteger W bW b hb z w)) =
      Sum.elim (fun i => (z i : ZMod q)) (fun i => (w i : ZMod q)) := by
  convert normalizedDeckResidueRead_latticeDeckInteger W bW b hb q z w using 1
  congr 1
  funext i
  change ((-(latticeDeckInteger W bW b hb z w i) : ℤ) : ZMod q) = _
  exact Int.cast_neg _

noncomputable def normalizedDeckResidueMask {V : Type*}
    (mask : (Fin n ⊕ I → ZMod q) → V) : (D → ZMod q) → V :=
  fun a => mask (normalizedDeckResidueRead W bW b hb q a)

theorem normalizedDeckResidueMask_latticeDeckInteger {V : Type*}
    (mask : (Fin n ⊕ I → ZMod q) → V) (z : Fin n → ℤ) (w : I → ℤ) :
    normalizedDeckResidueMask W bW b hb q mask
        (fun i => -(latticeDeckInteger W bW b hb z w i : ZMod q)) =
      mask (Sum.elim (fun i => (z i : ZMod q)) (fun i => (w i : ZMod q))) := by
  unfold normalizedDeckResidueMask
  rw [normalizedDeckResidueRead_latticeDeckInteger]

theorem normalizedDeckResidueRead_curried_mask {V : Type*}
    (mask : (Fin n → ZMod q) → (I → ZMod q) → V)
    (z : Fin n → ℤ) (w : I → ℤ) :
    mask
        (fun i => normalizedDeckResidueRead W bW b hb q
          (fun j => -(latticeDeckInteger W bW b hb z w j : ZMod q)) (Sum.inl i))
        (fun i => normalizedDeckResidueRead W bW b hb q
          (fun j => -(latticeDeckInteger W bW b hb z w j : ZMod q)) (Sum.inr i)) =
      mask (fun i => (z i : ZMod q)) (fun i => (w i : ZMod q)) := by
  simp only [normalizedDeckResidueRead_latticeDeckInteger, Sum.elim_inl, Sum.elim_inr]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule

variable {K : Type*} [Fintype K] {m : ℕ} {J I E : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

abbrev CoefficientChartResidues (K : Type*) {m : ℕ} (n : Fin m → ℕ) (E : Fin m → Type*) (q : ℕ) :=
  ∀ j, BoundedCoefficientExponent K (j.val + 1) → (Fin (n j) ⊕ E j) → ZMod q

noncomputable def coefficientDeckResidueRead (q : ℕ) [NeZero q]
    (a : CoefficientAmbientIndex K J → ZMod q) : CoefficientChartResidues K n E q :=
  fun j e => normalizedDeckResidueRead (euclideanSubspace (U j)) (bW j) (b j) (hb j) q
    (fun i => a ⟨⟨j, e⟩, i⟩)

def coefficientSamplerChartResidues (q : ℕ)
    (x : CoefficientSamplerArrays (K := K) I n) (r : CoefficientDeckResidues (K := K) E q) :
    CoefficientChartResidues K n E q :=
  fun j e => Sum.elim (fun i => ((x j).2 i e : ZMod q)) (r j e)

omit [Fintype K] [∀ j, Fintype (I j)] in
theorem coefficientDeckResidueRead_integer_chart (q : ℕ) [NeZero q]
    (x : CoefficientSamplerArrays (K := K) I n)
    (w : ∀ j, BoundedCoefficientExponent K (j.val + 1) → E j → ℤ) :
    coefficientDeckResidueRead U bW b hb q
      (fun a => (-coefficientSamplerDeckInteger U bW b hb x w a : ZMod q)) =
      coefficientSamplerChartResidues q x (fun j e => integerResidueMap (E j) q (w j e)) := by
  funext j e
  exact normalizedDeckResidueRead_latticeDeckInteger (euclideanSubspace (U j))
    (bW j) (b j) (hb j) q (fun i => (x j).2 i e) (w j e)

noncomputable def coefficientDeckResidueMask (q : ℕ) [NeZero q]
    (test : CoefficientChartResidues K n E q → ℝ) :
    (CoefficientAmbientIndex K J → ZMod q) → ℝ :=
  fun a => test (coefficientDeckResidueRead U bW b hb q a)

omit [Fintype K] [∀ j, Fintype (I j)] in
theorem coefficientDeckResidueMask_integer_chart (q : ℕ) [NeZero q]
    (test : CoefficientChartResidues K n E q → ℝ)
    (x : CoefficientSamplerArrays (K := K) I n)
    (w : ∀ j, BoundedCoefficientExponent K (j.val + 1) → E j → ℤ) :
    coefficientDeckResidueMask U bW b hb q test
      (fun a => (-coefficientSamplerDeckInteger U bW b hb x w a : ZMod q)) =
      test (coefficientSamplerChartResidues q x (fun j e => integerResidueMap (E j) q (w j e))) := by
  unfold coefficientDeckResidueMask
  rw [coefficientDeckResidueRead_integer_chart]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoveredJetSampleMeasurable
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory
open scoped Classical

variable {K α : Type*} [Fintype K] [Fintype α] [DecidableEq α]
variable {m : ℕ} {J I Q O : Fin m → Type*} {n : Fin m → ℕ}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)]
variable [∀ j, Fintype (Q j)] [∀ j, Fintype (O j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (root : K → ℤ) (dirs : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

theorem canonicalCoefficientDeckSample_jet_measurable (d : ℕ) [NeZero d] :
    Measurable (fun p : CoefficientSamplerArrays (K := K) I n × CoefficientDeckResidues (K := K) Q d =>
      euclideanCoefficientJetMap U root dirs rows
        (canonicalCoefficientDeckSample U bW b hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) p.1 p.2)) := by
  have hchart := (coveredJetChart_continuous (O := O) U b hb bW d).measurable.comp
    (mixedCoveredJetCoordinates_measurable (O := O) (B := Q) (n := n) U o d)
  have hjet := canonicalCoefficientJetArrays_measurable (I := I) (n := n) root dirs rows
  have hdeck : Measurable (coefficientDeckJetMap (B := Q) root dirs rows d) := measurable_of_finite _
  convert hchart.comp ((hjet.comp measurable_fst).prodMk (hdeck.comp measurable_snd)) using 1
  funext p
  exact canonicalCoefficientDeckSample_chart U o root dirs rows b hb bW d p.1 p.2

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedSpatialCoefficientReferenceLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical

def coefficientIntegerDeckChartResidues {K : Type*} {m : ℕ}
    {n : Fin m → ℕ} {E : Fin m → Type*} (q : ℕ)
    (a : CoefficientIntegerScalarIndex K n → ℤ)
    (deck : CoefficientDeckResidues (K := K) E q) :
    CoefficientChartResidues K n E q :=
  fun j e => Sum.elim (fun i => (a ⟨j,e,i⟩ : ZMod q)) (deck j e)

theorem coefficientIntegerDeckChartResidues_sampler {K : Type*} {m : ℕ}
    {I E : Fin m → Type*} {n : Fin m → ℕ} (q : ℕ)
    (a : CoefficientSamplerArrays (K := K) I n)
    (deck : CoefficientDeckResidues (K := K) E q) :
    coefficientIntegerDeckChartResidues q (coefficientIntegerScalars a) deck =
      coefficientSamplerChartResidues q a deck := rfl

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J E : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

theorem allocatedSpatialCoefficientReferenceLaw
    {X : Type*} [Fintype X] (q : ℕ) [NeZero q]
    (spatial : PMF (Option (LayerSamplerVariables G I n B) × X → ℤ))
    (deck : PMF (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E q))
    (event : ((Option (LayerSamplerVariables G I n B) × X) → ZMod q) →
      CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop) :
    (∑' z, (spatial z).toReal *
      ∫ a : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n ×
          CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E q,
        (if event (fun v => (z v : ZMod q)) (coefficientSamplerChartResidues q a.1 a.2)
          then (1 : ℝ) else 0)
        ∂(allocatedCoefficientSource B U b hR hσ S).prod deck.toMeasure) =
    ((spatial.bind fun z => (allocatedCoefficientIntegerPMF B U b hR hσ S).bind
      fun a => deck.map fun r => decide
        (event (fun v => (z v : ZMod q)) (coefficientIntegerDeckChartResidues q a r))) true).toReal := by
  rw [pmf_bind_toReal]
  apply tsum_congr
  intro z
  congr 1
  exact allocatedCoefficientSource_integer_prod_indicator B U b hR hσ S deck
    (fun a r => event (fun v => (z v : ZMod q)) (coefficientIntegerDeckChartResidues q a r))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TranslatedSelectedNormalization
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory
open scoped BigOperators NNReal

theorem exists_translated_selected_sampler_normalization (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (_hP : 0 ≤ P) (_hδ : 0 < δ) (_hδsmall : δ ≤ 1/6)
    (_hδP : δ⁻¹ ≤ Real.exp P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ k, 0 < stride k)
    {Rrank S ρ : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (_hρ : 0 < ρ) (_hρP : 1/ρ ≤ Real.exp P)
    (H : X → ℝ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ H k)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) H Rrank (U j) (p j))
    (_hRrank : Real.exp ((P+A)^A) ≤ Rrank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (W : Option (LayerSamplerVariables G I n B) × X → ℝ) (hW : ∀ z, 0 < W z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ W z),
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z,
      ∀ center : CoefficientTorus (K := LayerSamplerVariables G I n B) U,
      let D := translatedSelectedPhysicalDensity (G := G) B U b hb o R σ hR hσ L₀ center p hm
      let Z := selectedResidueDensityMass stride T W D
      0 < Z ∧ |Z-1| ≤ 3*δ ∧ 1/2 ≤ Z ∧ Z ≤ 3/2 ∧
      ∃ q : PMF (Option (LayerSamplerVariables G I n B) × X → ℤ),
        ∀ z, (q z).toReal = (selectedResidueSmoothPMF stride T W hW hZ z).toReal * D z / Z := by
  obtain ⟨A, hA, hmass⟩ := exists_polynomial_coefficient_density_mass m (selectedFourierExponent m)
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U b hb o _ _ _ _ μ _ _ ν _ _
    R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀ P δ hP hδ hδsmall hδP
    hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP p hp hm stride hs Rrank S ρ
    hS hSP hstride hρ hρP H hsize hrank hRrank T hT W hW hwidth
  let scale := selectedLayerSamplerScale (G := G) B U b R σ hR hσ L₀
  let D₀ := selectedCoefficientDensity (G := G) B U b hb o R σ hR hσ L₀
  have hspec := allocatedCoefficientDensity_spec B U b hb o hR hσ scale
    hσ1 Cinv hCinv hchart hsmall μ ν
  obtain ⟨F, inst, frequency, c, _, hfreq, hcoeff, happrox⟩ :=
    exists_selected_coefficient_uniform_fourier (G := G) B U b hb o C V hC hV R σ hR hσ hσ1
      Cinv hCinv hchart hsmall L₀ hP hK hRP hσP hI hn hJ hAP hL₀P hCP hVP hδ hδP
  let _ := inst
  have hcenter (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :=
    hmass hP hX hK U μ frequency hfreq
      (fun a => c a * coefficientTorusCharacter U (frequency a) center)
      (by rw [coefficientFourier_translate_norm]; exact hcoeff)
      p hp hm stride hs hS hSP hρ hδ hρP (by simpa only [one_div] using hδP)
      hstride H hsize hrank hRrank T hT W hW hwidth (fun x => D₀ (center+x))
      (hspec.2.2.1.comp_add_left center)
      ((integral_add_left_eq_self (μ := μ) D₀ center).trans hspec.2.2.2.1)
      hδ.le (coefficientFourier_translate_approx U D₀ frequency c happrox center)
  obtain ⟨hZ, _⟩ := hcenter 0
  refine ⟨hZ, ?_⟩
  intro center
  obtain ⟨_, hclose⟩ := hcenter center
  let D := translatedSelectedPhysicalDensity (G := G) B U b hb o R σ hR hσ L₀ center p hm
  let Z := selectedResidueDensityMass stride T W D
  change |Z-1| ≤ 2*δ+δ at hclose
  have hclose' : |Z-1| ≤ 3*δ := by linarith
  have hlower : 1/2 ≤ Z := by have h := (abs_le.mp hclose').1; linarith
  have hupper : Z ≤ 3/2 := by have h := (abs_le.mp hclose').2; linarith
  have hpos : 0 < Z := by linarith
  have hD0 := translatedSelectedPhysicalDensity_nonneg (G := G) B U b hb o R σ hR hσ L₀ center p hm
  refine ⟨hpos, hclose', hlower, hupper, selectedResidueDensityPMF stride T W hW hZ D hD0 hpos, ?_⟩
  exact selectedResidueDensityPMF_toReal stride T W hW hZ D hD0 hpos

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TranslatedSelectedOneSite
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule MeasureTheory VectorPolynomial
open scoped BigOperators NNReal

theorem exists_translated_selected_sampler_oneSite_comparison (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (_hP : 0 ≤ P) (_hδ : 0 < δ) (_hδP : δ⁻¹ ≤ Real.exp P)
    (_hX : (Fintype.card X : ℝ) ≤ P) (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (root : LayerSamplerVariables G I n B → ℤ) (_hroot : ∀ k, |(root k : ℝ)| ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (p j)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ k, 0 < stride k)
    {Rrank S ρ : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (_hρ : 0 < ρ) (_hρP : 1/ρ ≤ Real.exp P)
    (H : X → ℝ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ H k)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) H Rrank (U j) (p j))
    (_hRrank : Real.exp ((P+A)^A) ≤ Rrank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (W : Option (LayerSamplerVariables G I n B) × X → ℝ) (hW : ∀ z, 0 < W z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ W z)
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (φ : (X → ℝ) → ℂ) (_hφ : ∀ v, ‖φ v‖ ≤ 1),
    let D := fun x => VectorPolynomial.selectedCoefficientDensity (G := G) B U b hb o R σ hR hσ L₀ (center+x)
    let sample := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      affineSampleCoefficientTorus U p hm (fun k j => (z (k,j) : ℝ))
    let fiber := fun z => coefficientFiberAverage U μ root D (coefficientEvaluationTorus U root (sample z))
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z,
      ‖(∑' z, ((selectedResidueSmoothPMF stride T W hW hZ z).toReal : ℂ) *
          (φ (physicalAffineSite root z) * (D (sample z) : ℂ))) -
        (∑' z, ((selectedResidueSmoothPMF stride T W hW hZ z).toReal : ℂ) *
          (φ (physicalAffineSite root z) * (fiber z : ℂ)))‖ ≤ 3*δ := by
  obtain ⟨A, hA, hcomparison⟩ := exists_polynomial_oneSite_comparison m (selectedFourierExponent m)
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U b hb o _ _ μ _ _
    R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀ P δ hP hδ hδP
    hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP root hroot p hp hm stride hs Rrank S ρ
    hS hSP hstride hρ hρP H hsize hrank hRrank T hT W hW hwidth center φ hφ
  obtain ⟨F, inst, frequency, c, _, hfreq, hcoeff, happrox⟩ :=
    exists_selected_coefficient_uniform_fourier (G := G) B U b hb o C V hC hV R σ hR hσ hσ1
      Cinv hCinv hchart hsmall L₀ hP hK hRP hσP hI hn hJ hAP hL₀P hCP hVP hδ hδP
  let _ := inst
  let D₀ := VectorPolynomial.selectedCoefficientDensity (G := G) B U b hb o R σ hR hσ L₀
  have hfiber := selectedCoefficientDensity_translate_fiber_integrable (G := G) B U b hb o R σ hR hσ L₀
    C V hC hV hσ1 Cinv hCinv hchart hsmall μ center root
  obtain ⟨hZ, he⟩ := hcomparison hP hX hK U μ root hroot frequency hfreq
    (fun a => c a * coefficientTorusCharacter U (frequency a) center)
    (by rw [coefficientFourier_translate_norm]; exact hcoeff)
    p hp hm stride hs hS hSP hρ hδ hρP (by simpa only [one_div] using hδP)
    hstride H hsize hrank hRrank T hT W hW hwidth (fun x => D₀ (center+x))
    hfiber hδ.le (coefficientFourier_translate_approx U D₀ frequency c happrox center) φ hφ
  exact ⟨hZ, he.trans_eq (by ring)⟩

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.TranslatedSelectedOneSiteLaw
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule MeasureTheory VectorPolynomial
open scoped BigOperators NNReal

theorem exists_translated_selected_sampler_oneSite_law (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (_hP : 0 ≤ P) (_hδ : 0 < δ) (_hδsmall : δ ≤ 1/6)
    (_hδP : δ⁻¹ ≤ Real.exp P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (root : LayerSamplerVariables G I n B → ℤ) (_hroot : ∀ k, |(root k : ℝ)| ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ k, 0 < stride k)
    {Rrank S ρ : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (_hρ : 0 < ρ) (_hρP : 1/ρ ≤ Real.exp P)
    (H : X → ℝ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ H k)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) H Rrank (U j) (p j))
    (_hRrank : Real.exp ((P+A)^A) ≤ Rrank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (W : Option (LayerSamplerVariables G I n B) × X → ℝ) (hW : ∀ z, 0 < W z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ W z),
    let sample := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      affineSampleCoefficientTorus U p hm (fun k j => (z (k,j) : ℝ))
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z,
      ∀ center : CoefficientTorus (K := LayerSamplerVariables G I n B) U,
      let D := translatedSelectedPhysicalDensity (G := G) B U b hb o R σ hR hσ L₀ center p hm
      let Z := selectedResidueDensityMass stride T W D
      let fiber := fun z => coefficientFiberAverage U μ root
        (fun x => VectorPolynomial.selectedCoefficientDensity (G := G) B U b hb o R σ hR hσ L₀ (center+x))
        (coefficientEvaluationTorus U root (sample z))
      ∃ hD : 0 < Z,
        |Z-1| ≤ 3*δ ∧ 1/2 ≤ Z ∧ Z ≤ 3/2 ∧
        ∀ φ : (X → ℝ) → ℂ, (∀ v, ‖φ v‖ ≤ 1) →
          ‖(∑' z, ((selectedResidueDensityPMF stride T W hW hZ D
            (translatedSelectedPhysicalDensity_nonneg (G := G) B U b hb o R σ hR hσ L₀ center p hm)
            hD z).toReal : ℂ) * φ (physicalAffineSite root z)) -
            (∑' z, ((selectedResidueSmoothPMF stride T W hW hZ z).toReal : ℂ) *
              (φ (physicalAffineSite root z) * (fiber z : ℂ)))‖ ≤ 6*δ := by
  obtain ⟨A₀, hA₀, hnormal⟩ := exists_translated_selected_sampler_normalization m
  obtain ⟨A₁, _, hcomparison⟩ := exists_translated_selected_sampler_oneSite_comparison m
  let A := max A₀ A₁
  have hA : 2 ≤ A := hA₀.trans (le_max_left _ _)
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U b hb o _ _ _ _ μ _ _ ν _ _
    R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀ P δ hP hδ hδsmall hδP
    hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP root hroot p hp hm stride hs Rrank S ρ
    hS hSP hstride hρ hρP H hsize hrank hRrank T hT W hW hwidth
  have hthreshold (a : ℕ) (ha : a ≤ A) : Real.exp ((P+a)^a) ≤ Real.exp ((P+A)^A) := by
    apply Real.exp_le_exp.mpr
    have haa : (a : ℝ) ≤ A := by exact_mod_cast ha
    have hAr : (2 : ℝ) ≤ A := by exact_mod_cast hA
    exact (pow_le_pow_left₀ (by positivity) (by linarith : P+(a:ℝ) ≤ P+A) a).trans
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P+A) ha)
  have h₀ := hthreshold A₀ (le_max_left _ _)
  have h₁ := hthreshold A₁ (le_max_right _ _)
  obtain ⟨hZ, hcenters⟩ := hnormal B U b hb o μ ν R σ hR hσ hσ1 C V hC hV
    Cinv hCinv hchart hsmall L₀ hP hδ hδsmall hδP hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP
    p hp hm stride hs hS hSP hstride hρ hρP H (fun i => h₀.trans (hsize i)) hrank
    (h₀.trans hRrank) T hT W hW hwidth
  refine ⟨hZ, ?_⟩
  intro center
  obtain ⟨hD, hclose, hlower, hupper, _⟩ := hcenters center
  refine ⟨hD, hclose, hlower, hupper, ?_⟩
  intro φ hφ
  obtain ⟨_, he⟩ := hcomparison B U b hb o μ R σ hR hσ hσ1 C V hC hV
    Cinv hCinv hchart hsmall L₀ hP hδ hδP hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP
    root hroot p hp hm stride hs hS hSP hstride hρ hρP H (fun i => h₁.trans (hsize i)) hrank
    (h₁.trans hRrank) T hT W hW hwidth center φ hφ
  have h := selectedResidueDensityPMF_error_of_bounded_test stride T W hW hZ
    (translatedSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ center p hm)
    (translatedSelectedPhysicalDensity_nonneg B U b hb o R σ hR hσ L₀ center p hm) hD
    (fun z => φ (physicalAffineSite root z)) (fun z => hφ _) he hclose
  exact h.trans_eq (by ring)

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedSelectedOneSite
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule MeasureTheory VectorPolynomial
open scoped BigOperators NNReal

theorem exists_mixed_center_selected_sampler_oneSite_law (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (_hP : 0 ≤ P) (_hδ : 0 < δ) (_hδsmall : δ ≤ 1/6)
    (_hδP : δ⁻¹ ≤ Real.exp P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (root : LayerSamplerVariables G I n B → ℤ) (_hroot : ∀ k, |(root k : ℝ)| ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ k, 0 < stride k)
    {Rrank S ρ : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (_hρ : 0 < ρ) (_hρP : 1/ρ ≤ Real.exp P)
    (H : X → ℝ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ H k)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) H Rrank (U j) (p j))
    (_hRrank : Real.exp ((P+A)^A) ≤ Rrank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (W : Option (LayerSamplerVariables G I n B) × X → ℝ) (hW : ∀ z, 0 < W z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ W z),
    let D := fun center => translatedSelectedPhysicalDensity (G := G) B U b hb o R σ hR hσ L₀
      (coefficientConstantCenter U center) p hm
    let Z := fun center => selectedResidueDensityMass stride T W (D center)
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z,
    ∃ hD : ∀ center, 0 < Z center,
      (∀ center, |Z center-1| ≤ 3*δ ∧ 1/2 ≤ Z center ∧ Z center ≤ 3/2) ∧
      ∀ φ : (X → ℝ) → ℂ, (∀ v, ‖φ v‖ ≤ 1) →
        ‖(∫ center, ∑' z, ((selectedResidueDensityPMF stride T W hW hZ (D center)
          (translatedSelectedPhysicalDensity_nonneg (G := G) B U b hb o R σ hR hσ L₀
            (coefficientConstantCenter U center) p hm) (hD center) z).toReal : ℂ) *
            φ (physicalAffineSite root z) ∂μ) -
          (∑' z, ((selectedResidueSmoothPMF stride T W hW hZ z).toReal : ℂ) *
            φ (physicalAffineSite root z))‖ ≤ 6*δ := by
  obtain ⟨A, hA, hlaw⟩ := exists_translated_selected_sampler_oneSite_law m
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U b hb o _ _ _ _ μ _ _ ν _ _
    R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀ P δ hP hδ hδsmall hδP
    hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP root hroot p hp hm stride hs Rrank S ρ
    hS hSP hstride hρ hρP H hsize hrank hRrank T hT W hW hwidth
  obtain ⟨hZ, hcenters⟩ := hlaw B U b hb o μ ν R σ hR hσ hσ1 C V hC hV
    Cinv hCinv hchart hsmall L₀ hP hδ hδsmall hδP hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP
    root hroot p hp hm stride hs hS hSP hstride hρ hρP H hsize hrank hRrank T hT W hW hwidth
  choose hD hrest using (fun center : CoefficientTorus (K := LayerSamplerVariables G I n B) U =>
    hcenters (coefficientConstantCenter U center))
  refine ⟨hZ, hD, ?_, ?_⟩
  · intro center
    exact ⟨(hrest center).1, (hrest center).2.1, (hrest center).2.2.1⟩
  · intro φ hφ
    let D₀ := VectorPolynomial.selectedCoefficientDensity (G := G) B U b hb o R σ hR hσ L₀
    have hD₀ := selectedCoefficientDensity_measurable (G := G) B U b hb o R σ hR hσ L₀
    obtain ⟨M, hM⟩ := selectedCoefficientDensity_bounded (G := G) B U b hb o R σ hR hσ L₀
      C V hC hV hσ1 Cinv hCinv hchart hsmall
    have hbound (x) : ‖D₀ x‖ ≤ M := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hM x).1]
      exact (hM x).2
    let scale := selectedLayerSamplerScale (G := G) B U b R σ hR hσ L₀
    have hspec := allocatedCoefficientDensity_spec B U b hb o hR hσ scale
      hσ1 Cinv hCinv hchart hsmall μ ν
    let D := fun center => translatedSelectedPhysicalDensity (G := G) B U b hb o R σ hR hσ L₀
      (coefficientConstantCenter U center) p hm
    let sample := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      affineSampleCoefficientTorus U p hm (fun k j => (z (k,j) : ℝ))
    let F := fun center z => coefficientFiberAverage U μ root
      (fun x => D₀ (coefficientConstantCenter U center+x))
      (coefficientEvaluationTorus U root (sample z))
    apply selectedResidue_center_mixture_compare μ stride T W hW hZ D
      (fun z => (translatedSelectedPhysicalDensity_measurable_center B U b hb o R σ hR hσ L₀ p hm z).comp
        (coefficientConstantCenter_continuous U).measurable)
      (fun center => translatedSelectedPhysicalDensity_nonneg B U b hb o R σ hR hσ L₀
        (coefficientConstantCenter U center) p hm) hD F
      (fun z => coefficientMixedFiber_integrable U μ D₀ hD₀ hbound root _)
      (fun z => (coefficientMixedFiber_average U μ D₀ hD₀ hbound root _).trans hspec.2.2.2.1)
      (fun z => φ (physicalAffineSite root z)) (fun z => hφ _)
    intro center
    exact (hrest center).2.2.2 φ hφ

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ExplicitMixedUniformBox
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule MeasureTheory VectorPolynomial
open scoped BigOperators NNReal

theorem exists_mixed_selected_sampler_uniform_box_law (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (_hP : 0 ≤ P) (_hδ : 0 < δ) (_hδsmall : δ ≤ 1/6)
    (_hδP : δ⁻¹ ≤ Real.exp P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (root : LayerSamplerVariables G I n B → ℤ) (_hroot : ∀ k, |(root k : ℝ)| ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ k, 0 < stride k)
    {Rrank S ρ : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (_hρ : 0 < ρ) (_hρP : 1/ρ ≤ Real.exp P)
    (H : X → ℝ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ H k)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) H Rrank (U j) (p j))
    (_hRrank : Real.exp ((P+A)^A) ≤ Rrank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (W : Option (LayerSamplerVariables G I n B) × X → ℝ) (hW : ∀ z, 0 < W z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ W z)
    (N margin : X → ℕ) (_hmargin : ∀ i, 2 * margin i < N i)
    (_hfit : ∀ i, physicalSiteWidth root W i ≤ (margin i : ℝ)),
    let pa := fun (a : X → ℤ) j => translate (fun i => (a i : ℝ)) (p j)
    let hma := fun (a : X → ℤ) j => coefficients_translate_mem (U j) (fun i => (a i : ℝ)) (p j) (hm j)
    let D := fun a center => translatedSelectedPhysicalDensity (G := G) B U b hb o R σ hR hσ L₀
      (coefficientConstantCenter U center) (pa a) (hma a)
    let Z := fun a center => selectedResidueDensityMass stride T W (D a center)
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z,
    ∃ hD : ∀ a center, 0 < Z a center,
      (∀ a center, |Z a center-1| ≤ 3*δ ∧ 1/2 ≤ Z a center ∧ Z a center ≤ 3/2) ∧
      ∀ φ : (X → ℝ) → ℂ, (∀ v, ‖φ v‖ ≤ 1) →
        ‖(𝔼 a ∈ trimmedIntegerBox N margin,
          ∫ center, ∑' z, ((selectedResidueDensityPMF stride T W hW hZ (D a center)
            (translatedSelectedPhysicalDensity_nonneg (G := G) B U b hb o R σ hR hσ L₀
              (coefficientConstantCenter U center) (pa a) (hma a)) (hD a center) z).toReal : ℂ) *
              φ ((fun i => (a i : ℝ)) + physicalAffineSite root z) ∂μ) -
            (𝔼 x ∈ integerBox N, φ (fun i => (x i : ℝ)))‖ ≤
          6*δ + 2 * ∑ i, 2 * (margin i : ℝ) / N i := by
  obtain ⟨A, hA, hlaw⟩ := exists_mixed_center_selected_sampler_oneSite_law m
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U b hb o _ _ _ _ μ _ _ ν _ _
    R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀ P δ hP hδ hδsmall hδP
    hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP root hroot p hp hm stride hs Rrank S ρ
    hS hSP hstride hρ hρP H hsize hrank hRrank T hT W hW hwidth N margin hmargin hfit
  let pa := fun (a : X → ℤ) j => translate (fun i => (a i : ℝ)) (p j)
  let hma := fun (a : X → ℤ) j => coefficients_translate_mem (U j) (fun i => (a i : ℝ)) (p j) (hm j)
  have hlocal (a : X → ℤ) := hlaw B U b hb o μ ν R σ hR hσ hσ1 C V hC hV
    Cinv hCinv hchart hsmall L₀ hP hδ hδsmall hδP hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP
    root hroot (pa a)
    (fun j => degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ (p j) (hp j))
    (hma a) stride hs hS hSP hstride hρ hρP H hsize
    (fun j => (hasLayerSamplingRank_translate_iff _ _ H Rrank (U j) (p j) (hp j)).mpr (hrank j))
    hRrank T hT W hW hwidth
  choose hZ hD hrest using hlocal
  refine ⟨hZ 0, hD, fun a => (hrest a).1, ?_⟩
  intro φ hφ
  refine selectedResidue_trimmed_comparison_transfer root N margin hmargin stride T W hW (hZ 0)
    hfit (fun x => φ (fun i => (x i : ℝ))) (fun x _ => hφ _) _ ?_
  intro a _
  have h := (hrest a).2 (fun v => φ ((fun i => (a i : ℝ)) + v)) (fun v => hφ _)
  have hcast (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
      (fun i => ((a + integerPhysicalSite root z) i : ℝ)) =
        (fun i => (a i : ℝ)) + physicalAffineSite root z := by
    funext i
    simp only [Pi.add_apply, Int.cast_add, integerPhysicalSite_cast_apply]
  simpa only [hcast] using h

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule MeasureTheory VectorPolynomial
open scoped BigOperators NNReal

theorem exists_explicit_mixed_uniform_box_sampler (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (_hP : 0 ≤ P) (_hδ : 0 < δ) (_hδsmall : δ ≤ 1/6)
    (_hδP : δ⁻¹ ≤ Real.exp P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (root : LayerSamplerVariables G I n B → ℤ) (_hroot : ∀ k, |(root k : ℝ)| ≤ Real.exp P)
    (τ : ℝ) (_hτ : 0 < τ) (_hτhalf : τ ≤ 1/2) (_hτP : τ⁻¹ ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ k, 0 < stride k)
    {Rrank S : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (N : X → ℕ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ (N k : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) (fun i => (N i : ℝ)) Rrank (U j) (p j))
    (_hRrank : Real.exp ((P+A)^A) ≤ Rrank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let W := trimmedSpatialWidths (K := LayerSamplerVariables G I n B) (Real.exp (2*P)) τ N
    let margin := spatialTrimMargin τ N
    let pa := fun (a : X → ℤ) j => translate (fun i => (a i : ℝ)) (p j)
    let hma := fun (a : X → ℤ) j => coefficients_translate_mem (U j) (fun i => (a i : ℝ)) (p j) (hm j)
    let D := fun a center => translatedSelectedPhysicalDensity (G := G) B U b hb o R σ hR hσ L₀
      (coefficientConstantCenter U center) (pa a) (hma a)
    let Z := fun a center => selectedResidueDensityMass stride T W (D a center)
    ∃ hW : ∀ z, 0 < W z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z,
    ∃ hD : ∀ a center, 0 < Z a center,
      (∀ a center, |Z a center-1| ≤ 3*δ ∧ 1/2 ≤ Z a center ∧ Z a center ≤ 3/2) ∧
      ∀ φ : (X → ℝ) → ℂ, (∀ v, ‖φ v‖ ≤ 1) →
        ‖(𝔼 a ∈ trimmedIntegerBox N margin,
          ∫ center, ∑' z, ((selectedResidueDensityPMF stride T W hW hZ (D a center)
            (translatedSelectedPhysicalDensity_nonneg (G := G) B U b hb o R σ hR hσ L₀
              (coefficientConstantCenter U center) (pa a) (hma a)) (hD a center) z).toReal : ℂ) *
              φ ((fun i => (a i : ℝ)) + physicalAffineSite root z) ∂μ) -
            (𝔼 x ∈ integerBox N, φ (fun i => (x i : ℝ)))‖ ≤
          6*δ + 2 * (Fintype.card X : ℝ) * τ := by
  obtain ⟨A₀, _, hlaw⟩ := exists_mixed_selected_sampler_uniform_box_law m
  let A := 2*A₀+256
  have hA : 256 ≤ A := by dsimp [A]; omega
  refine ⟨A, by omega, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U b hb o _ _ _ _ μ _ _ ν _ _
    R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀ P δ hP hδ hδsmall hδP
    hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP root hroot τ hτ hτhalf hτP p hp hm
    stride hs Rrank S hS hSP hstride N hsize hrank hRrank T hT
  have hPQ := le_spatialSamplingBudget hP
  have he := Real.exp_le_exp.mpr hPQ
  have hthreshold := spatial_threshold_dominates hP hA (show 2*A₀ ≤ A by dsimp [A]; omega)
  have hN (i) : 0 < N i := by
    have := four_le_of_spatial_threshold hP hA (N i) (hsize i)
    omega
  have hmarginSize (i) : 4 ≤ τ * (N i : ℝ) :=
    spatialTrimMargin_size_of_exp_size hP hτ hτP
      ((spatial_threshold_large hP hA).trans (hsize i))
  let W := trimmedSpatialWidths (K := LayerSamplerVariables G I n B) (Real.exp (2*P)) τ N
  have hW : ∀ z, 0 < W z := trimmedSpatialWidths_pos (Real.exp_pos _).le hτ N hN
  have hrootSum := root_sum_le_spatial_budget hK root hroot
  obtain ⟨hZ, hD, hclose, htest⟩ :=
    hlaw B U b hb o μ ν R σ hR hσ hσ1 C V hC hV
      Cinv hCinv hchart hsmall L₀ (hP.trans hPQ) hδ hδsmall (hδP.trans he)
      (hX.trans hPQ) (hK.trans hPQ)
      (fun j => (hI j).trans hPQ) (fun j => (hn j).trans hPQ) (fun j => (hJ j).trans hPQ)
      (hAP.trans he) (hL₀P.trans he) (fun j => (hCP j).trans he) (fun j => (hVP j).trans he)
      (fun j => (hRP j).trans he) (fun j => (hσP j).trans he)
      root (fun k => (hroot k).trans he) p hp hm stride hs hS (hSP.trans he) hstride
      (spatialWidthFraction_pos P hτ) (spatialWidthFraction_inv_le hP hτ hτP)
      (fun i => (N i : ℝ)) (fun i => hthreshold.trans (hsize i)) hrank (hthreshold.trans hRrank)
      T hT W hW (spatialWidthFraction_le_trimmed_width P hτ.le N)
      N (spatialTrimMargin τ N) (spatialTrimMargin_proper hτhalf N hN hmarginSize)
      (spatialTrimMargin_fits (Real.exp_pos _).le hτ.le root hrootSum N)
  refine ⟨hW, hZ, hD, hclose, ?_⟩
  intro φ hφ
  exact (htest φ hφ).trans (add_le_add (le_refl (6*δ))
    (spatialTrimMargin_error_bound N hN hmarginSize))

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CanonicalJointFrameGeometry
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel
open scoped Classical

noncomputable def jointFrameSourceLo {K I : Type*} (width : Option K × I → ℝ) :
    Option K × I → ℤ :=
  fun t => match t.1 with
    | none => 0
    | some _ => -⌈width t⌉

noncomputable def jointFrameSourceHi {K I : Type*} (N : I → ℕ)
    (width : Option K × I → ℝ) : Option K × I → ℤ :=
  fun t => match t.1 with
    | none => N t.2
    | some _ => ⌈width t⌉ + 1

theorem jointFrameSource_nonempty {K I : Type*} (N : I → ℕ)
    (hN : ∀ i, 0 < N i) (width : Option K × I → ℝ) (hw : ∀ t, 0 ≤ width t) :
    ∀ t, jointFrameSourceLo width t < jointFrameSourceHi N width t := by
  rintro ⟨_ | k, i⟩
  · simpa [jointFrameSourceLo, jointFrameSourceHi] using hN i
  · have hc : (0 : ℤ) ≤ ⌈width (some k,i)⌉ := Int.ceil_nonneg (hw _)
    dsimp [jointFrameSourceLo, jointFrameSourceHi]
    omega

theorem jointIntegerFrame_mem_sourceBox {K I : Type*} [Fintype K] [Fintype I]
    [DecidableEq I] (N margin : I → ℕ) (hmargin : ∀ i, 2 * margin i ≤ N i)
    (width : Option K × I → ℝ) (hroot : ∀ i, width (none,i) ≤ (margin i : ℝ))
    (z : trimmedIntegerBox N margin × rectangularWeightIndices 0 width 1) :
    ∀ t, jointIntegerFrame (z.1.val,z.2.val) t.1 t.2 ∈
      Finset.Ico (jointFrameSourceLo width t) (jointFrameSourceHi N width t) := by
  have hb := rectangularWeightIndices_zero_bound width z.2.property
  have hconstant : (fun i => z.1.val i + z.2.val (none,i)) ∈ integerBox N := by
    apply trimmedIntegerBox_add_mem N margin hmargin z.1.property
    intro i
    have h := (hb (none,i)).trans (hroot i)
    exact_mod_cast h
  rintro ⟨_ | k, i⟩
  · simpa only [jointIntegerFrame, jointFrameSourceLo, jointFrameSourceHi,
      Finset.mem_Ico] using (mem_integerBox N _).mp hconstant i
  · have hbound : |z.2.val (some k,i)| ≤ ⌈width (some k,i)⌉ := by
      exact_mod_cast (hb (some k,i)).trans (Int.le_ceil _)
    have hparts := abs_le.mp hbound
    simp only [jointIntegerFrame, jointFrameSourceLo, jointFrameSourceHi, Finset.mem_Ico]
    omega

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped Classical

theorem jointFrameSource_window_bounds {K I : Type*} [Fintype K] [Fintype I]
    (N : I → ℕ) (width : Option K × I → ℝ) {L : ℝ} (hL : 0 < L)
    (hwide : ∀ k i, 1 ≤ width (some k, i))
    (hsmall : ∀ k i, 3 * width (some k, i) ≤ (N i : ℝ) / L) :
    (∀ z ∈ Fintype.piFinset (fun t =>
        Finset.Ico (jointFrameSourceLo width t) (jointFrameSourceHi N width t)),
      ∀ t, |(z t : ℝ)| ≤ smoothPairCoefficientScale (2 * (N t.2 : ℝ)) L t.1 / 2) ∧
    (∀ k i, |(jointFrameSourceLo width (some k, i) : ℝ)| ≤ 2 * (N i : ℝ) / L) ∧
    (∀ k i, |(jointFrameSourceHi N width (some k, i) : ℝ)| ≤ 2 * (N i : ℝ) / L) := by
  have hceil0 (k : K) (i : I) : (0 : ℝ) ≤ (⌈width (some k, i)⌉ : ℤ) := by
    exact_mod_cast Int.ceil_nonneg (zero_le_one.trans (hwide k i))
  have hceil (k : K) (i : I) :
      (⌈width (some k, i)⌉ : ℝ) + 1 ≤ (N i : ℝ) / L := by
    have hc := Int.ceil_lt_add_one (width (some k, i))
    have hw := hwide k i
    have hs := hsmall k i
    linarith
  have hdouble (i : I) : (N i : ℝ) / L ≤ 2 * (N i : ℝ) / L := by
    apply div_le_div_of_nonneg_right _ hL.le
    nlinarith [Nat.cast_nonneg (N i) (α := ℝ)]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz t
    have ht := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz t)
    rcases t with ⟨_ | k, i⟩
    · simp only [jointFrameSourceLo, jointFrameSourceHi] at ht
      have hz0 : (0 : ℝ) ≤ z (none, i) := by exact_mod_cast ht.1
      have hzN : (z (none, i) : ℝ) < N i := by exact_mod_cast ht.2
      simpa only [smoothPairCoefficientScale, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        abs_of_nonneg hz0] using hzN.le
    · have hlo : -(⌈width (some k, i)⌉ : ℝ) ≤ z (some k, i) := by
        exact_mod_cast ht.1
      have hhi : (z (some k, i) : ℝ) < (⌈width (some k, i)⌉ : ℝ) + 1 := by
        exact_mod_cast ht.2
      have hzbound : |(z (some k, i) : ℝ)| ≤ (N i : ℝ) / L := by
        apply abs_le.mpr
        constructor <;> linarith [hceil k i]
      have hscale : smoothPairCoefficientScale (2 * (N i : ℝ)) L (some k) / 2 =
          (N i : ℝ) / L := by
        dsimp [smoothPairCoefficientScale]
        ring
      rwa [hscale]
  · intro k i
    simp only [jointFrameSourceLo, Int.cast_neg, abs_neg,
      abs_of_nonneg (hceil0 k i)]
    exact (by linarith [hceil k i] : (⌈width (some k, i)⌉ : ℝ) ≤ (N i : ℝ) / L).trans
      (hdouble i)
  · intro k i
    simp only [jointFrameSourceHi, Int.cast_add, Int.cast_one,
      abs_of_nonneg (add_nonneg (hceil0 k i) zero_le_one)]
    exact (hceil k i).trans (hdouble i)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel
open scoped BigOperators Classical

private theorem jointFrame_slope_side_cap {W : ℝ} (hW : 1 ≤ W) :
    0 ≤ (2 * (⌈W⌉ : ℝ) + 1) * (2 / W) ∧
      (2 * (⌈W⌉ : ℝ) + 1) * (2 / W) ≤ 10 := by
  have hW0 : 0 < W := by linarith
  have hceil0 : (0 : ℝ) ≤ (⌈W⌉ : ℤ) := by exact_mod_cast Int.ceil_nonneg hW0.le
  constructor
  · positivity
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hW0).mpr
    have hc := Int.ceil_lt_add_one W
    nlinarith

theorem jointFrameSource_volume_cap_le {K I : Type*} [Fintype K] [Fintype I]
    (N margin : I → ℕ) (hmargin : ∀ i, 2 * margin i < N i)
    (hloss : (∑ i, 2 * (margin i : ℝ) / N i) ≤ 1/2)
    (width : Option K × I → ℝ) (hwidth : ∀ t : K × I, 1 ≤ width (some t.1,t.2)) :
    (∏ t, ((jointFrameSourceHi N width t - jointFrameSourceLo width t : ℤ) : ℝ)) *
        (((trimmedIntegerBox N margin).card : ℝ)⁻¹ *
          ∏ t : K × I, 2 / width (some t.1,t.2)) ≤ 2 * 10 ^ Fintype.card (K × I) := by
  have hvolume :
      (∏ t, ((jointFrameSourceHi N width t - jointFrameSourceLo width t : ℤ) : ℝ)) =
      (∏ i, (N i : ℝ)) *
        ∏ t : K × I, (2 * (⌈width (some t.1,t.2)⌉ : ℝ) + 1) := by
    rw [Fintype.prod_prod_type, Fintype.prod_option]
    simp only [jointFrameSourceHi, jointFrameSourceLo, sub_zero, Int.cast_natCast,
      Int.cast_sub, Int.cast_add, Int.cast_neg, Int.cast_one]
    rw [Fintype.prod_prod_type]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    apply Finset.prod_congr rfl
    intro i _
    ring
  have hproduct :
      (∏ t : K × I, (2 * (⌈width (some t.1,t.2)⌉ : ℝ) + 1) *
        (2 / width (some t.1,t.2))) ≤ 10 ^ Fintype.card (K × I) := by
    calc
      _ ≤ ∏ _t : K × I, (10 : ℝ) :=
        Finset.prod_le_prod₀ (fun t _ => (jointFrame_slope_side_cap (hwidth t)).1)
          (fun t _ => (jointFrame_slope_side_cap (hwidth t)).2)
      _ = _ := by simp
  calc
    _ = (((integerBox N).card : ℝ) / (trimmedIntegerBox N margin).card) *
        ∏ t : K × I, (2 * (⌈width (some t.1,t.2)⌉ : ℝ) + 1) *
          (2 / width (some t.1,t.2)) := by
      rw [hvolume, card_integerBox, Nat.cast_prod, Finset.prod_mul_distrib, div_eq_mul_inv]
      ring
    _ ≤ 2 * 10 ^ Fintype.card (K × I) :=
      mul_le_mul (trimmedIntegerBox_card_ratio_le_two N margin hmargin hloss) hproduct
        (Finset.prod_nonneg (fun t _ => (jointFrame_slope_side_cap (hwidth t)).1))
        (by norm_num)

theorem jointFrameSource_volume_exp_bound (d : ℕ) {p : ℝ}
    (hp : 4 * ((d : ℝ) + 1) ≤ p) :
    2 * (10 : ℝ)^d ≤ Real.exp p := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h16 : (16 : ℝ) ≤ Real.exp 4 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 4
    norm_num [← Real.exp_nat_mul] at hpow ⊢
    exact hpow
  calc
    _ ≤ Real.exp 4 * (Real.exp 4)^d := by
      gcongr <;> linarith
    _ = Real.exp (4 * ((d : ℝ) + 1)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hp

theorem jointFrameSource_volume_cap_le_exp {K I : Type*} [Fintype K] [Fintype I]
    (N margin : I → ℕ) (hmargin : ∀ i, 2 * margin i < N i)
    (hloss : (∑ i, 2 * (margin i : ℝ) / N i) ≤ 1/2)
    (width : Option K × I → ℝ) (hwidth : ∀ t : K × I, 1 ≤ width (some t.1,t.2))
    {p : ℝ} (hp : 4 * ((Fintype.card (K × I) : ℝ) + 1) ≤ p) :
    (∏ t, ((jointFrameSourceHi N width t - jointFrameSourceLo width t : ℤ) : ℝ)) *
        (((trimmedIntegerBox N margin).card : ℝ)⁻¹ *
          ∏ t : K × I, 2 / width (some t.1,t.2)) ≤ Real.exp p :=
  (jointFrameSource_volume_cap_le N margin hmargin hloss width hwidth).trans
    (jointFrameSource_volume_exp_bound _ hp)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel
open scoped BigOperators Classical

noncomputable def canonicalJointFrameWindowConstant (d : ℕ) (τ : ℝ) : ℝ :=
  16 * (2 * (d : ℝ) + 1) / τ

theorem canonicalJointFrameWindowConstant_two_le (d : ℕ) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    2 ≤ canonicalJointFrameWindowConstant d τ := by
  unfold canonicalJointFrameWindowConstant
  apply (le_div_iff₀ hτ).mpr
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  nlinarith

theorem canonicalJointFrame_slope_small {K I : Type*} (N : I → ℕ)
    {L Wsite τ : ℝ} (hL : 1 ≤ L) (hW : L ≤ Wsite) (_hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (k : K) (i : I) :
    3 * trimmedSpatialWidths Wsite τ N (some k,i) ≤ (N i : ℝ) / L := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hden : 0 < 8 * (1 + Wsite) := by linarith
  have hc : 3 * τ * L ≤ 8 * (1 + Wsite) := by
    have hh := mul_le_mul_of_nonneg_right hτ1 hLp.le
    nlinarith
  have hN : (0 : ℝ) ≤ N i := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hc hN
  dsimp only [trimmedSpatialWidths, centeredSpatialWidths]
  rw [le_div_iff₀ hLp]
  have hdiv : (3 * τ * L * (N i : ℝ)) / (8 * (1 + Wsite)) ≤ (N i : ℝ) :=
    (div_le_iff₀ hden).mpr (by simpa only [mul_comm] using hmul)
  calc
    _ = (3 * τ * L * (N i : ℝ)) / (8 * (1 + Wsite)) := by ring
    _ ≤ (N i : ℝ) := hdiv

theorem canonicalJointFrame_slope_scale (d : ℕ) (N : ℕ)
    {L Wsite τ : ℝ} (hL : 1 ≤ L) (hW0 : 0 ≤ Wsite)
    (hW : Wsite ≤ 2 * (d : ℝ) * L) (hτ : 0 < τ) :
    2 * (N : ℝ) / L ≤ canonicalJointFrameWindowConstant d τ *
      (τ * ((N : ℝ) / (8 * (1 + Wsite)))) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hden : 0 < 1 + Wsite := by linarith
  have hc : 1 + Wsite ≤ (2 * (d : ℝ) + 1) * L := by nlinarith
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * (N : ℝ) by positivity)
  have he : canonicalJointFrameWindowConstant d τ *
      (τ * ((N : ℝ) / (8 * (1 + Wsite)))) =
      2 * (2 * (d : ℝ) + 1) * (N : ℝ) / (1 + Wsite) := by
    unfold canonicalJointFrameWindowConstant
    field_simp [hτ.ne', hden.ne']
    ring
  rw [he]
  apply (div_le_div_iff₀ hLp hden).mpr
  nlinarith

theorem canonicalJointFrame_source_scale {K I : Type*} (d : ℕ) (N : I → ℕ)
    {L Wsite τ : ℝ} (hL : 1 ≤ L) (hW0 : 0 ≤ Wsite)
    (hW : Wsite ≤ 2 * (d : ℝ) * L) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (t : Option K × I) :
    smoothPairCoefficientScale (2 * (N t.2 : ℝ)) L t.1 ≤
      canonicalJointFrameWindowConstant d τ *
        ((jointFrameSourceHi N (trimmedSpatialWidths Wsite τ N) t -
          jointFrameSourceLo (trimmedSpatialWidths Wsite τ N) t : ℤ) : ℝ) := by
  have hK := canonicalJointFrameWindowConstant_two_le d hτ hτ1
  rcases t with ⟨_ | k,i⟩
  · simpa only [smoothPairCoefficientScale, jointFrameSourceHi, jointFrameSourceLo,
      sub_zero, Int.cast_natCast] using
      mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) (N i))
  · have hs := canonicalJointFrame_slope_scale d (N i) hL hW0 hW hτ
    have hw : 0 ≤ trimmedSpatialWidths Wsite τ N (some k,i) := by
      dsimp only [trimmedSpatialWidths, centeredSpatialWidths]
      positivity
    have hc := Int.le_ceil (trimmedSpatialWidths Wsite τ N (some k,i))
    have hlen : trimmedSpatialWidths Wsite τ N (some k,i) ≤
        ((jointFrameSourceHi N (trimmedSpatialWidths Wsite τ N) (some k,i) -
          jointFrameSourceLo (trimmedSpatialWidths Wsite τ N) (some k,i) : ℤ) : ℝ) := by
      dsimp only [jointFrameSourceHi, jointFrameSourceLo]
      push_cast
      linarith
    have hlen' : τ * ((N i : ℝ) / (8 * (1 + Wsite))) ≤
        ((jointFrameSourceHi N (trimmedSpatialWidths Wsite τ N) (some k,i) -
          jointFrameSourceLo (trimmedSpatialWidths Wsite τ N) (some k,i) : ℤ) : ℝ) := by
      simpa only [trimmedSpatialWidths, centeredSpatialWidths, one_mul] using hlen
    exact hs.trans (mul_le_mul_of_nonneg_left hlen' (by linarith))

theorem canonicalJointFrame_source_geometry {K I : Type*} [Fintype K] [Fintype I]
    (d : ℕ) (N : I → ℕ) {L Wsite τ : ℝ}
    (hL : 1 ≤ L) (hWL : L ≤ Wsite) (hW : Wsite ≤ 2 * (d : ℝ) * L)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hwide : ∀ i, 1 ≤ τ * ((N i : ℝ) / (8 * (1 + Wsite)))) :
    let width := trimmedSpatialWidths (K := K) Wsite τ N
    (∀ t, smoothPairCoefficientScale (2 * (N t.2 : ℝ)) L t.1 ≤
      canonicalJointFrameWindowConstant d τ *
        ((jointFrameSourceHi N width t - jointFrameSourceLo width t : ℤ) : ℝ)) ∧
    (∀ z ∈ Fintype.piFinset (fun t => Finset.Ico (jointFrameSourceLo width t)
        (jointFrameSourceHi N width t)), ∀ t,
      |(z t : ℝ) - (0 : ℤ)| ≤ smoothPairCoefficientScale (2 * (N t.2 : ℝ)) L t.1 / 2) ∧
    (∀ k i, |(jointFrameSourceLo width (some k,i) : ℝ)| ≤ 2 * (N i : ℝ) / L) ∧
    (∀ k i, |(jointFrameSourceHi N width (some k,i) : ℝ)| ≤ 2 * (N i : ℝ) / L) := by
  intro width
  have hW0 : 0 ≤ Wsite := by linarith
  have hwidth : ∀ k i, 1 ≤ width (some k,i) := by
    intro k i
    simpa only [width, trimmedSpatialWidths, centeredSpatialWidths, one_mul] using hwide i
  have hsmall : ∀ k i, 3 * width (some k,i) ≤ (N i : ℝ) / L :=
    canonicalJointFrame_slope_small N hL hWL hτ hτ1
  obtain ⟨hwindow, hlo, hhi⟩ := jointFrameSource_window_bounds N width
    (lt_of_lt_of_le zero_lt_one hL) hwidth hsmall
  refine ⟨canonicalJointFrame_source_scale d N hL hW0 hW hτ hτ1, ?_, hlo, hhi⟩
  simpa only [Int.cast_zero, sub_zero] using hwindow

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CanonicalScalarParameterBox
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel
open scoped BigOperators Classical

noncomputable def canonicalScalarParameterRadius (L : ℝ) : ℕ := ⌈2 * L⌉₊

theorem canonicalScalarParameterRadius_bounds {L : ℝ} (hL : 1 ≤ L) :
    0 < canonicalScalarParameterRadius L ∧
      2 * L ≤ (canonicalScalarParameterRadius L : ℝ) ∧
      (canonicalScalarParameterRadius L : ℝ) ≤ 3 * L := by
  have hceil : 2 * L ≤ (⌈2 * L⌉₊ : ℝ) := Nat.le_ceil _
  have hupper := Nat.ceil_lt_add_one (show 0 ≤ 2 * L by linarith)
  refine ⟨?_, hceil, ?_⟩
  · have : (0 : ℝ) < canonicalScalarParameterRadius L :=
      (by linarith : 0 < 2 * L).trans_le hceil
    exact_mod_cast this
  · change (⌈2 * L⌉₊ : ℝ) ≤ 3 * L
    linarith

theorem canonicalScalarParameterSite_bounds {d : ℕ} (hd : 2 ≤ d)
    {L : ℝ} (_hL : 1 ≤ L) (P : Fin d → ℕ)
    (hlo : ∀ j, L ≤ (P j : ℝ)) (hhi : ∀ j, (P j : ℝ) ≤ 2 * L) :
    0 ≤ (∑ j, (P j : ℝ)) ∧ L ≤ (∑ j, (P j : ℝ)) ∧
      (∑ j, (P j : ℝ)) ≤ 2 * (d : ℝ) * L := by
  refine ⟨Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _), ?_, ?_⟩
  · let j : Fin d := ⟨0, by omega⟩
    exact (hlo j).trans (Finset.single_le_sum
      (fun _ _ => Nat.cast_nonneg (α := ℝ) _) (Finset.mem_univ j))
  · have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hhi j)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_left_comm (d : ℝ) 2 L, mul_assoc] using h

theorem canonicalScalarParameterBox_bounds {d : ℕ} (hd : 2 ≤ d)
    {L : ℝ} (hL : 1 ≤ L) (P : Fin d → ℕ)
    (hlo : ∀ j, L ≤ (P j : ℝ)) (hhi : ∀ j, (P j : ℝ) ≤ 2 * L) :
    (∀ j, (0 : ℤ) < (P j : ℤ)) ∧
    0 < L ∧
    (∀ j, L ≤ (((P j : ℤ) - 0 : ℤ) : ℝ)) ∧
    (∀ j, (P j : ℤ) - 0 ≤ (canonicalScalarParameterRadius L : ℤ)) ∧
    (canonicalScalarParameterRadius L : ℝ) ≤ 3 * L ∧
    1 * L ≤ L ∧
    |(0 : ℝ) / L| ≤ 2 ∧
    (∀ j, |(((P j : ℤ) : ℝ)) / L| ≤ 2) ∧
    0 ≤ (∑ j, (P j : ℝ)) ∧ L ≤ (∑ j, (P j : ℝ)) ∧
      (∑ j, (P j : ℝ)) ≤ 2 * (d : ℝ) * L := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hrad := canonicalScalarParameterRadius_bounds hL
  refine ⟨?_, hLp, ?_, ?_, hrad.2.2, by simp, by norm_num, ?_,
    canonicalScalarParameterSite_bounds hd hL P hlo hhi⟩
  · intro j
    exact_mod_cast hLp.trans_le (hlo j)
  · simpa only [sub_zero, Int.cast_natCast] using hlo
  · intro j
    have h := (hhi j).trans hrad.2.1
    rw [sub_zero]
    exact_mod_cast h
  · intro j
    rw [Int.cast_natCast, abs_div, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hLp]
    exact (div_le_iff₀ hLp).mpr (hhi j)

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.IndexedComparableScalarParameterBox
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel
open scoped BigOperators Classical

noncomputable def comparableScalarParameterRadius (r L : ℝ) : ℕ := ⌈r * L⌉₊

theorem comparableScalarParameterRadius_bounds {r L : ℝ} (hr : 2 ≤ r) (hL : 1 ≤ L) :
    0 < comparableScalarParameterRadius r L ∧
      r * L ≤ (comparableScalarParameterRadius r L : ℝ) ∧
      (comparableScalarParameterRadius r L : ℝ) ≤ (r + 1) * L := by
  have hceil : r * L ≤ (⌈r * L⌉₊ : ℝ) := Nat.le_ceil _
  have hupper := Nat.ceil_lt_add_one (show 0 ≤ r * L by positivity)
  refine ⟨?_, hceil, ?_⟩
  · have : (0 : ℝ) < comparableScalarParameterRadius r L :=
      (by positivity : 0 < r * L).trans_le hceil
    exact_mod_cast this
  · change (⌈r * L⌉₊ : ℝ) ≤ (r + 1) * L
    nlinarith

theorem comparableScalarParameterSite_bounds {d : ℕ} (hd : 2 ≤ d)
    {r L : ℝ} (_hr : 2 ≤ r) (_hL : 1 ≤ L) (P : Fin d → ℕ)
    (hlo : ∀ j, L ≤ (P j : ℝ)) (hhi : ∀ j, (P j : ℝ) ≤ r * L) :
    0 ≤ (∑ j, (P j : ℝ)) ∧ L ≤ (∑ j, (P j : ℝ)) ∧
      (∑ j, (P j : ℝ)) ≤ r * (d : ℝ) * L := by
  refine ⟨Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _), ?_, ?_⟩
  · let j : Fin d := ⟨0, by omega⟩
    exact (hlo j).trans (Finset.single_le_sum
      (fun _ _ => Nat.cast_nonneg (α := ℝ) _) (Finset.mem_univ j))
  · have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hhi j)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_left_comm (d : ℝ) r L, mul_assoc] using h

theorem comparableScalarParameterBox_bounds {d : ℕ} (hd : 2 ≤ d)
    {r L : ℝ} (hr : 2 ≤ r) (hL : 1 ≤ L) (P : Fin d → ℕ)
    (hlo : ∀ j, L ≤ (P j : ℝ)) (hhi : ∀ j, (P j : ℝ) ≤ r * L) :
    (∀ j, (0 : ℤ) < (P j : ℤ)) ∧
    0 < L ∧
    (∀ j, L ≤ (((P j : ℤ) - 0 : ℤ) : ℝ)) ∧
    (∀ j, (P j : ℤ) - 0 ≤ (comparableScalarParameterRadius r L : ℤ)) ∧
    (comparableScalarParameterRadius r L : ℝ) ≤ (r + 1) * L ∧
    1 * L ≤ L ∧
    |(0 : ℝ) / L| ≤ r ∧
    (∀ j, |(((P j : ℤ) : ℝ)) / L| ≤ r) ∧
    0 ≤ (∑ j, (P j : ℝ)) ∧ L ≤ (∑ j, (P j : ℝ)) ∧
      (∑ j, (P j : ℝ)) ≤ r * (d : ℝ) * L := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hrad := comparableScalarParameterRadius_bounds hr hL
  refine ⟨?_, hLp, ?_, ?_, hrad.2.2, by simp, by simpa using (by linarith : (0 : ℝ) ≤ r), ?_,
    comparableScalarParameterSite_bounds hd hr hL P hlo hhi⟩
  · intro j
    exact_mod_cast hLp.trans_le (hlo j)
  · simpa only [sub_zero, Int.cast_natCast] using hlo
  · intro j
    have h := (hhi j).trans hrad.2.1
    rw [sub_zero]
    exact_mod_cast h
  · intro j
    rw [Int.cast_natCast, abs_div, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hLp]
    exact (div_le_iff₀ hLp).mpr (hhi j)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel
open scoped BigOperators Classical

theorem indexedComparableScalarParameterSite_bounds {d : ℕ} (hd : 2 ≤ d)
    {K : Type*} [Fintype K] (hK : Fintype.card K = d)
    {r L : ℝ} (_hr : 2 ≤ r) (_hL : 1 ≤ L) (P : K → ℕ)
    (hlo : ∀ j, L ≤ (P j : ℝ)) (hhi : ∀ j, (P j : ℝ) ≤ r * L) :
    0 ≤ (∑ j, (P j : ℝ)) ∧ L ≤ (∑ j, (P j : ℝ)) ∧
      (∑ j, (P j : ℝ)) ≤ r * (d : ℝ) * L := by
  refine ⟨Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _), ?_, ?_⟩
  · have hnonempty : Nonempty K := Fintype.card_pos_iff.mp (by omega)
    let j : K := Classical.choice hnonempty
    exact (hlo j).trans (Finset.single_le_sum
      (fun _ _ => Nat.cast_nonneg (α := ℝ) _) (Finset.mem_univ j))
  · have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hhi j)
    simpa only [Finset.sum_const, Finset.card_univ, hK,
      nsmul_eq_mul, mul_left_comm (d : ℝ) r L, mul_assoc] using h

theorem indexedComparableScalarParameterBox_bounds {d : ℕ} (hd : 2 ≤ d)
    {K : Type*} [Fintype K] (hK : Fintype.card K = d)
    {r L : ℝ} (hr : 2 ≤ r) (hL : 1 ≤ L) (P : K → ℕ)
    (hlo : ∀ j, L ≤ (P j : ℝ)) (hhi : ∀ j, (P j : ℝ) ≤ r * L) :
    (∀ j, (0 : ℤ) < (P j : ℤ)) ∧
    0 < L ∧
    (∀ j, L ≤ (((P j : ℤ) - 0 : ℤ) : ℝ)) ∧
    (∀ j, (P j : ℤ) - 0 ≤ (comparableScalarParameterRadius r L : ℤ)) ∧
    (comparableScalarParameterRadius r L : ℝ) ≤ (r + 1) * L ∧
    1 * L ≤ L ∧
    |(0 : ℝ) / L| ≤ r ∧
    (∀ j, |(((P j : ℤ) : ℝ)) / L| ≤ r) ∧
    0 ≤ (∑ j, (P j : ℝ)) ∧ L ≤ (∑ j, (P j : ℝ)) ∧
      (∑ j, (P j : ℝ)) ≤ r * (d : ℝ) * L := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hrad := comparableScalarParameterRadius_bounds hr hL
  refine ⟨?_, hLp, ?_, ?_, hrad.2.2, by simp, by simpa using (by linarith : (0 : ℝ) ≤ r), ?_,
    indexedComparableScalarParameterSite_bounds hd hK hr hL P hlo hhi⟩
  · intro j
    exact_mod_cast hLp.trans_le (hlo j)
  · simpa only [sub_zero, Int.cast_natCast] using hlo
  · intro j
    have h := (hhi j).trans hrad.2.1
    rw [sub_zero]
    exact_mod_cast h
  · intro j
    rw [Int.cast_natCast, abs_div, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hLp]
    exact (div_le_iff₀ hLp).mpr (hhi j)

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MeasurableConstantCenterRepresentative
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module

variable {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
variable [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))

theorem exists_measurable_coefficient_representative_of_layers
    [MeasurableSpace (CoefficientTorus (K := K) U)]
    [BorelSpace (CoefficientTorus (K := K) U)]
    (hsection : ∀ j, ∃ r : (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) →
        euclideanSubspace (U j), Measurable r ∧
        ∀ x, QuotientAddGroup.mk' _ (r x) = x) :
    ∃ r : CoefficientTorus (K := K) U → CoefficientArray (K := K) U,
      Measurable r ∧ ∀ x, QuotientAddGroup.mk' (coefficientIntegerLattice U) (r x) = x := by
  classical
  choose r hr hright using hsection
  let f : CoefficientTorus (K := K) U → CoefficientArray (K := K) U :=
    fun x s => euclideanSubspaceArrayEquiv (U s.1)
      (r s.1 (euclideanCoefficientEquiv U x s.1 s.2)) ()
  refine ⟨f, ?_, ?_⟩
  · apply Measurable.of_eval
    intro s
    exact (measurable_pi_apply ()).comp
      ((euclideanSubspaceArrayEquiv (U s.1)).continuous.measurable.comp
        ((hr s.1).comp ((measurable_pi_apply s.2).comp
          ((measurable_pi_apply s.1).comp
            (euclideanCoefficientEquiv_continuous U).measurable))))
  · intro x
    apply coefficientCoordinateTorus_injective U
    funext s
    rw [coefficientCoordinateTorus_mk]
    have hunit : (fun _ : Unit => f x s) = euclideanSubspaceArrayEquiv (U s.1)
        (r s.1 (euclideanCoefficientEquiv U x s.1 s.2)) := by
      funext a
      cases a
      rfl
    rw [hunit, ← euclideanSubspaceTorusEquiv_mk, hright]
    exact (euclideanSubspaceTorusEquiv (U s.1)).apply_symm_apply _

theorem exists_measurable_subtractive_constant_center_of_representative
    [MeasurableSpace (CoefficientTorus (K := K) U)]
    [BorelSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := Empty) U)]
    [BorelSpace (CoefficientTorus (K := Empty) U)]
    (r : CoefficientTorus (K := Empty) U → CoefficientArray (K := Empty) U)
    (hr : Measurable r)
    (hright : ∀ x, QuotientAddGroup.mk' (coefficientIntegerLattice U) (r x) = x) :
    ∃ c : CoefficientTorus (K := K) U → ∀ j, U j, Measurable c ∧
      ∀ x, coefficientConstantCenter U x =
        -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
          (constantCoefficientArray (K := K) U (fun s => c x s.1))) := by
  let v : CoefficientTorus (K := K) U → CoefficientArray (K := Empty) U :=
    fun x => r (-(coefficientEvaluationTorus U 0 x))
  let c : CoefficientTorus (K := K) U → ∀ j, U j :=
    fun x j => v x ⟨j, zeroCoefficientExponent Empty (j.val + 1)⟩
  refine ⟨c, ?_, ?_⟩
  · apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply _).comp
      (hr.comp (coefficientEvaluationTorus_continuous U 0).neg.measurable)
  · intro x
    have hc : (fun s : CoefficientSlot Empty m => c x s.1) = v x := by
      funext s
      rcases s with ⟨j,d⟩
      rw [emptyCoefficientExponent_eq (j.val + 1) d]
    rw [← constantCoefficientTorusMap_mk, hc]
    change coefficientConstantCenter U x = -(constantCoefficientTorusMap U
      (QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (r (-(coefficientEvaluationTorus U 0 x)))))
    rw [hright, map_neg, neg_neg]
    rfl

theorem exists_measurable_subtractive_constant_center
    [MeasurableSpace (CoefficientTorus (K := K) U)]
    [BorelSpace (CoefficientTorus (K := K) U)]
    [∀ j, IsZLattice ℝ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {B : Fin m → Type*} [∀ j, Fintype (B j)]
    (bW : ∀ j, Basis (B j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))) :
    ∃ c : CoefficientTorus (K := K) U → ∀ j, U j, Measurable c ∧
      ∀ x, coefficientConstantCenter U x =
        -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
          (constantCoefficientArray (K := K) U (fun s => c x s.1))) := by
  let : MeasurableSpace (CoefficientTorus (K := Empty) U) := borel _
  let : BorelSpace (CoefficientTorus (K := Empty) U) := ⟨rfl⟩
  obtain ⟨r, hr, hright⟩ := exists_measurable_coefficient_representative_of_layers
    (K := Empty) U (fun j => lattice_exists_measurable_representative
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))) (bW j))
  exact exists_measurable_subtractive_constant_center_of_representative U r hr hright

end Erdos3.VectorPolynomial

end

end OAI
end

