import Conjectures.Erdos.ProgressionsPort.G0043
import Conjectures.Erdos.ProgressionsPort.G0044
import Conjectures.Erdos.ProgressionsPort.G0045

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Lattices.ProjectedLatticeSheetCover
noncomputable section
namespace OAI

section

namespace Erdos3

open _root_.Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

def latticeSmallLiftRegion (Λ : Submodule ℤ E) (W : Submodule ℝ E) (Ω : Set E) :
    Set (W ⧸ (latticeSection Λ W).toAddSubgroup) :=
  {q | ∃ y ∈ Ω, ∃ u : W, QuotientAddGroup.mk u = q ∧ y - u.val ∈ Λ}

theorem latticeSmallLiftRegion_eq_sheets (Λ : Submodule ℤ E) (W : Submodule ℝ E) (Ω : Set E) :
    latticeSmallLiftRegion Λ W Ω = ⋃ z : orthogonalLatticeImage Λ Wᗮ,
      latticeSheetQuotient Λ W z '' {u | latticeSheetPoint W z.val u ∈ Ω} := by
  ext q
  constructor
  · rintro ⟨y, hy, u, hu, hyu⟩
    let z : orthogonalLatticeImage Λ Wᗮ := ⟨Wᗮ.orthogonalProjectionOnto y,
      y - u.val, hyu, by
        change Wᗮ.orthogonalProjectionOnto (y - u.val) = Wᗮ.orthogonalProjectionOnto y
        rw [map_sub, W.orthogonalProjectionOnto_orthogonal_apply_eq_zero u.property, sub_zero]⟩
    let v := W.orthogonalProjectionOnto y
    have hp : latticeSheetPoint W z.val v = y :=
      W.starProjection_add_starProjection_orthogonal y
    refine mem_iUnion.mpr ⟨z, v, ?_, ?_⟩
    · change latticeSheetPoint W z.val v ∈ Ω
      rwa [hp]
    · apply Eq.trans _ hu
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      change ((v - projectedLatticeShift Λ W z) - u).val ∈ Λ
      have hr := latticeSheetPoint_reconstruction Λ W z v
      rw [hp] at hr
      have hs : ((v - projectedLatticeShift Λ W z) - u).val =
          (y - u.val) - (projectedLatticeLift Λ W z).val := by
        rw [hr]
        simp only [Submodule.coe_sub]
        abel
      rw [hs]
      exact Λ.sub_mem hyu (projectedLatticeLift Λ W z).property
  · intro hq
    obtain ⟨z, v, hv, he⟩ := mem_iUnion.mp hq
    refine ⟨latticeSheetPoint W z.val v, hv, v - projectedLatticeShift Λ W z, he, ?_⟩
    rw [latticeSheetPoint_reconstruction]
    simpa only [add_sub_cancel_left] using (projectedLatticeLift Λ W z).property

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AnchoredCubeResidueWidths
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators
open VectorPolynomial

theorem cubeModePolynomialBudget_pos (q : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    0 < cubeModePolynomialBudget q L := by
  unfold cubeModePolynomialBudget
  positivity

theorem affineSite_intCast {K : Type*} {q : ℕ}
    (root : K → ℤ) (difference : Fin q → K → ℤ) (s : Finset (Fin q)) :
    (fun k => ((affineSite root difference s k : ℤ) : ℝ)) =
      affineSite (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) s := by
  exact (affineSite_map (Int.castRingHom ℝ) root difference s).symm

theorem exists_affine_bounded_integer_mode {K J : Type*} [Fintype K] [Fintype J] {q : ℕ}
    (W : Submodule ℝ (J → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : (K →₀ ℕ) → J → ℤ) (h : ℕ)
    (hbound : ∀ d, d.degree ≤ h → ∀ j, |(frequency d j : ℝ)| ≤ C)
    (hnonfactor : ¬ ∃ M : (Finset (Fin q) → W) →ₗ[ℝ] ℝ,
      ∀ p, Homogeneous h p →
        affineModeLift (coefficientFunctional (fun d j => (frequency d j : ℝ))) (map W.subtype p) =
          M (VectorPolynomial.siteEvaluation
            (fun s => affineSite (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) s) p)) :
    ∃ rows : Fin h → Option K → ℤ,
      (∀ i k, |(rows i k : ℝ)| ≤ cubeModePolynomialBudget q L) ∧
      (∀ s : Finset (Fin q), ∃ i, (∑ k, rows i k * affineSite root difference s k) = 0) ∧
      (∀ j, |(integerContractedRow (affineLiftFrequency frequency) (∏ i, rowPolynomial (rows i)) j : ℝ)| ≤
        C * cubeModePolynomialBudget q L ^ h) ∧
      ∃ w : W, (∑ j, (integerContractedRow (affineLiftFrequency frequency)
        (∏ i, rowPolynomial (rows i)) j : ℝ) * w.val j) ≠ 0 := by
  apply exists_vertex_bounded_integer_mode W root difference hlin hL hC hsite
    (affineLiftFrequency frequency) h (affineLiftFrequency_bound frequency hbound)
  simpa only [affineModeLift_integerFrequency] using hnonfactor

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

theorem exists_selected_affine_mode_rows {K : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i, ¬∃ M : (Finset (Fin q) → U i) →ₗ[ℝ] ℝ,
      ∀ p, Homogeneous (i.val + 1) p →
        affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ))) (map (U i).subtype p) =
          M (VectorPolynomial.siteEvaluation
            (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) p)) :
    ∃ (i : Fin m) (rows : Fin (i.val + 1) → Option K → ℤ),
      (∀ j, i < j → ∃ M : (Finset (Fin q) → U j) →ₗ[ℝ] ℝ,
        ∀ p, DegreeLE (1 : Option K → ℕ) (j.val + 1) p →
          affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))) (map (U j).subtype p) =
            M (VectorPolynomial.siteEvaluation
              (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) p)) ∧
      (∀ r k, |(rows r k : ℝ)| ≤ cubeModePolynomialBudget q L) ∧
      (∀ s : Finset (Fin q), ∃ r, (∑ k, rows r k * affineSite root difference s k) = 0) ∧
      (∀ a, |(integerContractedRow (affineLiftFrequency (frequency i))
        (∏ r, rowPolynomial (rows r)) a : ℝ)| ≤ C * cubeModePolynomialBudget q L ^ (i.val + 1)) ∧
      ∃ w : U i, (∑ a, (integerContractedRow (affineLiftFrequency (frequency i))
        (∏ r, rowPolynomial (rows r)) a : ℝ) * w.val a) ≠ 0 := by
  let site : Finset (Fin q) → K → ℝ :=
    fun s k => (root k : ℝ) + ∑ r ∈ s, (difference r k : ℝ)
  have he : (fun s (k : Option K) => k.elim 1 (site s)) =
      (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) := by
    funext s k
    cases k <;> rfl
  obtain ⟨i, hi, hh⟩ := exists_highest_affine_subspace_nonfactor U site
    (fun j => coefficientFunctional (fun d a => (frequency j d a : ℝ))) (by rwa [he])
  rw [he] at hi hh
  obtain ⟨rows, hr, hz, hb, hw⟩ := exists_affine_bounded_integer_mode (U i) root difference hlin
    hL hC hsite (frequency i) (i.val + 1) (hbound i) hi
  exact ⟨i, rows, hh, hr, hz, hb, hw⟩

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

theorem exists_affine_cube_local_removal {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i, ¬∃ M : (Finset (Fin q) → U i) →ₗ[ℝ] ℝ,
      ∀ P, Homogeneous (i.val + 1) P →
        affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ))) (map (U i).subtype P) =
          M (VectorPolynomial.siteEvaluation
            (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) P))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (N stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R : ℝ} (hζ : 0 < ζ) (hN : ∀ i : Fin m, ∀ k, multiaffineBiasBudget i.val ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((stride k : ℝ) * (N k : ℝ)))
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hrowBudget : ∀ i : Fin m,
      ((i.val + 1).factorial : ℝ) * (C * cubeModePolynomialBudget q L ^ (i.val + 1)) ≤ R)
    (hdenom : ∀ i : Fin m, (∏ j : Fin (i.val + 1) → I,
      (multiaffineBiasBudget i.val ζ * ∏ r, (stride (j r) : ℝ))) ≤ R)
    (hcoeff : ∀ i : Fin m, (Fintype.card I : ℝ) ^ (i.val + 1) *
      (A ^ (i.val + 1) * multiaffineBiasBudget i.val ζ) ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (htest : ∀ t v, ‖test t v‖ ≤ 1)
    {β : ℝ} (hβ : 0 ≤ β) (hpower : ∀ i : Fin m, ζ ≤ β ^ (2 ^ (i.val + 1))) :
    ∃ i : Fin m, ∃ rows : Fin (i.val + 1) → Option K → ℤ,
      (∀ a k, |(rows a k : ℝ)| ≤ cubeModePolynomialBudget q L) ∧
      ∀ base : Option K → I → ℝ,
        ‖𝔼 x : Fin (i.val + 1) → ∀ j, Fin (N j),
          layeredModeTestedPhase
            (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
            p Q (fun s => affineSite root difference s) test
            (rowShiftedTuple base rows
              (fun (y : ∀ j, Fin (N j)) j => (stride j : ℝ) * ((y j).val : ℝ)) x)‖ ≤ β := by
  classical
  obtain ⟨i, rows, hfactor, hrows, hzero, hcontract, hnonzero⟩ :=
    exists_selected_affine_mode_rows U root difference hlin hL hC hsite frequency hbound hbad
  have hcast : (fun s k => ((affineSite root difference s k : ℤ) : ℝ)) =
      (fun s => affineSite (fun k => (root k : ℝ)) (fun a k => (difference a k : ℝ)) s) := by
    funext s
    exact affineSite_intCast root difference s
  obtain ⟨Q', hQ', test', ht, he⟩ := exists_subspace_layered_mode_reduction i U
    (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
    p hm hp (fun s => affineSite root difference s)
    (by rw [hcast]; exact hfactor) Q (hQ.trans_lt (Nat.zero_lt_succ _)) test htest
  refine ⟨i, rows, hrows, ?_⟩
  intro base
  simp_rw [he, affineModeLift_integerFrequency]
  exact inhomogeneous_coefficient_mode_local_removal (affineLiftFrequency (frequency i)) rows
    (p i) (hp i) (U i) N stride hs hζ (hN i) H hH hA hscale (hrank i)
    hcontract (hrowBudget i) hnonzero (hdenom i) (hcoeff i)
    (fun s => affineSite root difference s) hzero Q' hQ' test' ht hβ (hpower i) base

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

theorem affine_cube_mode_residue_removal {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i, ¬∃ M : (Finset (Fin q) → U i) →ₗ[ℝ] ℝ,
      ∀ P, Homogeneous (i.val + 1) P →
        affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ))) (map (U i).subtype P) =
          M (VectorPolynomial.siteEvaluation
            (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) P))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (N stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R : ℝ} (hζ : 0 < ζ) (hN : ∀ i : Fin m, ∀ k, multiaffineBiasBudget i.val ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((stride k : ℝ) * (N k : ℝ)))
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hrowBudget : ∀ i : Fin m,
      ((i.val + 1).factorial : ℝ) * (C * cubeModePolynomialBudget q L ^ (i.val + 1)) ≤ R)
    (hdenom : ∀ i : Fin m, (∏ j : Fin (i.val + 1) → I,
      (multiaffineBiasBudget i.val ζ * ∏ r, (stride (j r) : ℝ))) ≤ R)
    (hcoeff : ∀ i : Fin m, (Fintype.card I : ℝ) ^ (i.val + 1) *
      (A ^ (i.val + 1) * multiaffineBiasBudget i.val ζ) ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (htest : ∀ t v, ‖test t v‖ ≤ 1)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V))
    (hV1 : ∀ z, 1 ≤ residueProfileWidth stride V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z, 1 / residueProfileWidth stride V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (Option K × I) *
      ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {r β : ℝ} (hr : 0 ≤ r)
    (hmove : ∀ i : Fin m, ∀ z,
      ((i.val + 1 : ℕ) : ℝ) * cubeModePolynomialBudget q L *
        ((stride z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z)
    (hβ : 0 ≤ β) (hpower : ∀ i : Fin m, ζ ≤ β ^ (2 ^ (i.val + 1))) :
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride hs V hV hZ z).toReal : ℂ) *
      layeredModeTestedPhase
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p Q (fun s => affineSite root difference s) test (fun k j => (residueLatticeArray residue stride z (k, j) : ℝ))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (Option K × I) *
        ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * r + β := by
  classical
  obtain ⟨i, rows, hrows, hlocal⟩ := exists_affine_cube_local_removal
    U root difference hlin hL hC hsite frequency hbound hbad p hp hm N stride hs hζ hN
    H hH hA hscale hrank hrowBudget hdenom hcoeff Q hQ test htest hβ hpower
  have hNp k : 0 < N k := by
    exact_mod_cast (multiaffineBiasBudget_pos i.val hζ).trans_le (hN i k)
  exact residue_smooth_row_shift_transfer N stride hNp hs rows residue V hV hZ hV1
    hδ hδ1 hmesh hsmall (cubeModePolynomialBudget_pos q hL).le hrows hr (hmove i)
    _ (layeredModeTestedPhase_norm_le _ p Q _ test htest) hlocal

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

theorem anchored_affine_cube_mode_residue_removal {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m q : ℕ}
    (anchor : Option K × I → ℤ)
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i, ¬∃ M : (Finset (Fin q) → U i) →ₗ[ℝ] ℝ,
      ∀ P, Homogeneous (i.val + 1) P →
        affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ))) (map (U i).subtype P) =
          M (VectorPolynomial.siteEvaluation
            (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) P))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (N stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R : ℝ} (hζ : 0 < ζ) (hN : ∀ i : Fin m, ∀ k, multiaffineBiasBudget i.val ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((stride k : ℝ) * (N k : ℝ)))
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hrowBudget : ∀ i : Fin m,
      ((i.val + 1).factorial : ℝ) * (C * cubeModePolynomialBudget q L ^ (i.val + 1)) ≤ R)
    (hdenom : ∀ i : Fin m, (∏ j : Fin (i.val + 1) → I,
      (multiaffineBiasBudget i.val ζ * ∏ r, (stride (j r) : ℝ))) ≤ R)
    (hcoeff : ∀ i : Fin m, (Fintype.card I : ℝ) ^ (i.val + 1) *
      (A ^ (i.val + 1) * multiaffineBiasBudget i.val ζ) ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (htest : ∀ t v, ‖test t v‖ ≤ 1)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V))
    (hV1 : ∀ z, 1 ≤ residueProfileWidth stride V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z, 1 / residueProfileWidth stride V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (Option K × I) *
      ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {r β : ℝ} (hr : 0 ≤ r)
    (hmove : ∀ i : Fin m, ∀ z,
      ((i.val + 1 : ℕ) : ℝ) * cubeModePolynomialBudget q L *
        ((stride z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z)
    (hβ : 0 ≤ β) (hpower : ∀ i : Fin m, ζ ≤ β ^ (2 ^ (i.val + 1))) :
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride hs V hV hZ z).toReal : ℂ) *
      layeredModeTestedPhase
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p Q (fun s => affineSite root difference s) test (fun k j => ((anchor + residueLatticeArray residue stride z) (k, j) : ℝ))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (Option K × I) *
        ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * r + β := by
  classical
  obtain ⟨i, rows, hrows, hlocal⟩ := exists_affine_cube_local_removal
    U root difference hlin hL hC hsite frequency hbound hbad p hp hm N stride hs hζ hN
    H hH hA hscale hrank hrowBudget hdenom hcoeff Q hQ test htest hβ hpower
  have hNp k : 0 < N k := by
    exact_mod_cast (multiaffineBiasBudget_pos i.val hζ).trans_le (hN i k)
  have h := anchored_residue_smooth_row_shift_transfer (fun k i => (anchor (k,i) : ℝ)) N stride hNp hs rows residue V hV hZ hV1
    hδ hδ1 hmesh hsmall (cubeModePolynomialBudget_pos q hL).le hrows hr (hmove i)
    _ (layeredModeTestedPhase_norm_le _ p Q _ test htest) hlocal

  simpa only [← integerArrayFrame_add] using h

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators NNReal

theorem affine_cube_mode_smooth_removal {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i, ¬∃ M : (Finset (Fin q) → U i) →ₗ[ℝ] ℝ,
      ∀ P, Homogeneous (i.val + 1) P →
        affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ))) (map (U i).subtype P) =
          M (VectorPolynomial.siteEvaluation
            (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) P))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (N stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R : ℝ} (hζ : 0 < ζ) (hN : ∀ i : Fin m, ∀ k, multiaffineBiasBudget i.val ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((stride k : ℝ) * (N k : ℝ)))
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hrowBudget : ∀ i : Fin m,
      ((i.val + 1).factorial : ℝ) * (C * cubeModePolynomialBudget q L ^ (i.val + 1)) ≤ R)
    (hdenom : ∀ i : Fin m, (∏ j : Fin (i.val + 1) → I,
      (multiaffineBiasBudget i.val ζ * ∏ r, (stride (j r) : ℝ))) ≤ R)
    (hcoeff : ∀ i : Fin m, (Fintype.card I : ℝ) ^ (i.val + 1) *
      (A ^ (i.val + 1) * multiaffineBiasBudget i.val ζ) ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (htest : ∀ t v, ‖test t v‖ ≤ 1)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z) (hV1 : ∀ z, 1 ≤ V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z, 1 / V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (Option K × I) *
      ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {r β : ℝ} (hr : 0 ≤ r)
    (hmove : ∀ i : Fin m, ∀ z,
      ((i.val + 1 : ℕ) : ℝ) * cubeModePolynomialBudget q L *
        ((stride z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z)
    (hβ : 0 ≤ β) (hpower : ∀ i : Fin m, ζ ≤ β ^ (2 ^ (i.val + 1))) :
    ‖∑' z : Option K × I → ℤ, ((smoothProductPMF V hV z).toReal : ℂ) *
      layeredModeTestedPhase
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p Q (fun s => affineSite root difference s) test (fun k j => (z (k, j) : ℝ))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (Option K × I) *
        ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * r + β := by
  classical
  obtain ⟨i, rows, hfactor, hrows, hzero, hcontract, hnonzero⟩ :=
    exists_selected_affine_mode_rows U root difference hlin hL hC hsite frequency hbound hbad
  have hcast : (fun s k => ((affineSite root difference s k : ℤ) : ℝ)) =
      (fun s => affineSite (fun k => (root k : ℝ)) (fun a k => (difference a k : ℝ)) s) := by
    funext s
    exact affineSite_intCast root difference s
  apply subspace_layered_mode_smooth_removal i (affineLiftFrequency (frequency i)) rows
    (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
    (affineModeLift_integerFrequency (frequency i)) p hp U hm N stride hs hζ (hN i)
    H hH hA hscale (hrank i) hcontract (hrowBudget i) hnonzero (hdenom i) (hcoeff i)
    (fun s => affineSite root difference s) _ hzero Q (hQ.trans_lt (Nat.zero_lt_succ _))
    test htest V hV hV1 hδ hδ1 hmesh hsmall (cubeModePolynomialBudget_pos q hL).le hrows
    hr (hmove i) hβ (hpower i)
  rw [hcast]
  exact hfactor

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators NNReal

theorem affine_cube_residue_removal_of_widths {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i, ¬∃ M : (Finset (Fin q) → U i) →ₗ[ℝ] ℝ,
      ∀ P, Homogeneous (i.val + 1) P →
        affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ))) (map (U i).subtype P) =
          M (VectorPolynomial.siteEvaluation
            (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) P))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R T S : ℝ} (hζ : 0 < ζ) (hT : 0 < T) (hS : 0 ≤ S)
    (hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (hH : ∀ k, 0 < H k)
    (hsize : ∀ k, (stride k : ℝ) * T * (finiteLayerBiasBudget m ζ + 1) ≤ H k)
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hR : layerRemovalRankBudget m (Fintype.card I) C (cubeModePolynomialBudget q L)
      (finiteLayerBiasBudget m ζ) (2 * T) S ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (htest : ∀ t v, ‖test t v‖ ≤ 1)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V))
    (hV1 : ∀ z, 1 ≤ residueProfileWidth stride V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z, 1 / residueProfileWidth stride V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (Option K × I) *
      ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {ρ r β : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r)
    (hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (hmove : (m : ℝ) * cubeModePolynomialBudget q L ≤ r * ρ * T)
    (hβ : 0 ≤ β) (hpower : ∀ i : Fin m, ζ ≤ β ^ (2 ^ (i.val + 1))) :
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride hs V hV hZ z).toReal : ℂ) *
      layeredModeTestedPhase
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p Q (fun s => affineSite root difference s) test (fun k j => (residueLatticeArray residue stride z (k, j) : ℝ))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (Option K × I) *
        ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * r + β := by
  classical
  let B := finiteLayerBiasBudget m ζ
  let D := cubeModePolynomialBudget q L
  have hB : 1 ≤ B := finiteLayerBiasBudget_one_le m hζ
  have hD : 0 ≤ D := (cubeModePolynomialBudget_pos q hL).le
  have hA : 0 ≤ 2 * T := by positivity
  have hb (i : Fin m) : multiaffineBiasBudget i.val ζ ≤ B :=
    multiaffineBiasBudget_le_finite i hζ
  obtain ⟨N, hN, hscale, hshift⟩ := exists_mode_shift_lengths m hT hB hρ hr hmove H stride hs hsize V hwidth
  have hbud (i : Fin m) := layerRemovalRankBudget_bounds i (Fintype.card I) hC hD
    (zero_le_one.trans hB) hA hS
  apply affine_cube_mode_residue_removal U root difference hlin hL hC hsite frequency hbound hbad
    p hp hm N stride hs hζ (fun i k => (hb i).trans (hN k)) H hH hA hscale hrank
    (fun i => (hbud i).1.trans hR) _ _ Q hQ test htest residue V hV hZ hV1 hδ hδ1 hmesh hsmall hr _ hβ hpower
  · intro i
    have hi := tensorDenominatorBound_le (H := Fin (i.val + 1))
      (multiaffineBiasBudget_pos i.val hζ).le (fun k => (stride k : ℝ))
      (fun k => Nat.cast_nonneg _) hstride
    have hi' : (∏ j : Fin (i.val + 1) → I,
        (multiaffineBiasBudget i.val ζ * ∏ r, (stride (j r) : ℝ))) ≤
        (multiaffineBiasBudget i.val ζ * S ^ (i.val + 1)) ^ (Fintype.card I ^ (i.val + 1)) := by
      simpa only [Fintype.card_fin] using hi
    apply hi'.trans
    apply le_trans _ ((hbud i).2.1.trans hR)
    exact pow_le_pow_left₀
      (mul_nonneg (multiaffineBiasBudget_pos i.val hζ).le (pow_nonneg hS _))
      (mul_le_mul_of_nonneg_right (hb i) (pow_nonneg hS _)) _
  · intro i
    apply le_trans _ ((hbud i).2.2.trans hR)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb i) (pow_nonneg hA _))
      (pow_nonneg (Nat.cast_nonneg _) _)
  · intro i z
    have hi : ((i.val + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    apply le_trans _ (hshift z)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi hD)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators NNReal

theorem anchored_affine_cube_residue_removal_of_widths {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m q : ℕ}
    (anchor : Option K × I → ℤ)
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i, ¬∃ M : (Finset (Fin q) → U i) →ₗ[ℝ] ℝ,
      ∀ P, Homogeneous (i.val + 1) P →
        affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ))) (map (U i).subtype P) =
          M (VectorPolynomial.siteEvaluation
            (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) P))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R T S : ℝ} (hζ : 0 < ζ) (hT : 0 < T) (hS : 0 ≤ S)
    (hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (hH : ∀ k, 0 < H k)
    (hsize : ∀ k, (stride k : ℝ) * T * (finiteLayerBiasBudget m ζ + 1) ≤ H k)
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hR : layerRemovalRankBudget m (Fintype.card I) C (cubeModePolynomialBudget q L)
      (finiteLayerBiasBudget m ζ) (2 * T) S ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (htest : ∀ t v, ‖test t v‖ ≤ 1)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V))
    (hV1 : ∀ z, 1 ≤ residueProfileWidth stride V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z, 1 / residueProfileWidth stride V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (Option K × I) *
      ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {ρ r β : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r)
    (hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (hmove : (m : ℝ) * cubeModePolynomialBudget q L ≤ r * ρ * T)
    (hβ : 0 ≤ β) (hpower : ∀ i : Fin m, ζ ≤ β ^ (2 ^ (i.val + 1))) :
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride hs V hV hZ z).toReal : ℂ) *
      layeredModeTestedPhase
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p Q (fun s => affineSite root difference s) test (fun k j => ((anchor + residueLatticeArray residue stride z) (k, j) : ℝ))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (Option K × I) *
        ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * r + β := by
  classical
  let B := finiteLayerBiasBudget m ζ
  let D := cubeModePolynomialBudget q L
  have hB : 1 ≤ B := finiteLayerBiasBudget_one_le m hζ
  have hD : 0 ≤ D := (cubeModePolynomialBudget_pos q hL).le
  have hA : 0 ≤ 2 * T := by positivity
  have hb (i : Fin m) : multiaffineBiasBudget i.val ζ ≤ B :=
    multiaffineBiasBudget_le_finite i hζ
  obtain ⟨N, hN, hscale, hshift⟩ := exists_mode_shift_lengths m hT hB hρ hr hmove H stride hs hsize V hwidth
  have hbud (i : Fin m) := layerRemovalRankBudget_bounds i (Fintype.card I) hC hD
    (zero_le_one.trans hB) hA hS
  apply anchored_affine_cube_mode_residue_removal anchor U root difference hlin hL hC hsite frequency hbound hbad
    p hp hm N stride hs hζ (fun i k => (hb i).trans (hN k)) H hH hA hscale hrank
    (fun i => (hbud i).1.trans hR) _ _ Q hQ test htest residue V hV hZ hV1 hδ hδ1 hmesh hsmall hr _ hβ hpower
  · intro i
    have hi := tensorDenominatorBound_le (H := Fin (i.val + 1))
      (multiaffineBiasBudget_pos i.val hζ).le (fun k => (stride k : ℝ))
      (fun k => Nat.cast_nonneg _) hstride
    have hi' : (∏ j : Fin (i.val + 1) → I,
        (multiaffineBiasBudget i.val ζ * ∏ r, (stride (j r) : ℝ))) ≤
        (multiaffineBiasBudget i.val ζ * S ^ (i.val + 1)) ^ (Fintype.card I ^ (i.val + 1)) := by
      simpa only [Fintype.card_fin] using hi
    apply hi'.trans
    apply le_trans _ ((hbud i).2.1.trans hR)
    exact pow_le_pow_left₀
      (mul_nonneg (multiaffineBiasBudget_pos i.val hζ).le (pow_nonneg hS _))
      (mul_le_mul_of_nonneg_right (hb i) (pow_nonneg hS _)) _
  · intro i
    apply le_trans _ ((hbud i).2.2.trans hR)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb i) (pow_nonneg hA _))
      (pow_nonneg (Nat.cast_nonneg _) _)
  · intro i z
    have hi : ((i.val + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    apply le_trans _ (hshift z)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi hD)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CubeModeUniformBudget
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open Polynomial

noncomputable def cubeInputLogPolynomial (q : ℕ) : Polynomial ℕ :=
  X + C q.factorial + C (2 + q * (q + 1)) + C (q + 2) * (X + 4)

theorem cubeInputLogPolynomial_ge (q : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    P ≤ (cubeInputLogPolynomial q).eval₂ (Nat.castRingHom ℝ) P := by
  have hrest := natPolynomial_eval_nonneg
    (C q.factorial + C (2 + q * (q + 1)) + C (q + 2) * (X + 4)) hP
  simpa [cubeInputLogPolynomial, add_assoc] using le_add_of_nonneg_right hrest (a := P)

theorem cubeModePolynomialBudget_le_exp_input (q : ℕ) {P L : ℝ}
    (hP : 0 ≤ P) (hL : 0 ≤ L) (hLP : L ≤ Real.exp P) :
    cubeModePolynomialBudget q L ≤ Real.exp ((cubeInputLogPolynomial q).eval₂ (Nat.castRingHom ℝ) P) := by
  have h3 : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have h3L : 3 * L ≤ Real.exp (P + 3) := by
    calc
      _ ≤ Real.exp 3 * Real.exp P := by gcongr
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hbase : 1 + 3 * L ≤ Real.exp (P + 4) := by
    convert one_add_le_exp_succ (by positivity) h3L using 1
    congr 1
    ring
  have hf : (q.factorial : ℝ) ≤ Real.exp (q.factorial : ℝ) := by
    linarith [Real.add_one_le_exp (q.factorial : ℝ)]
  have ha : 2 + (q : ℝ) * (q + 1) ≤ Real.exp (2 + (q : ℝ) * (q + 1)) := by
    linarith [Real.add_one_le_exp (2 + (q : ℝ) * (q + 1))]
  unfold cubeModePolynomialBudget
  calc
    _ ≤ Real.exp (q.factorial : ℝ) * Real.exp (2 + (q : ℝ) * (q + 1)) *
        (Real.exp (P + 4)) ^ (q + 2) := by gcongr
    _ = Real.exp ((q.factorial : ℝ) + (2 + (q : ℝ) * (q + 1)) + (q + 2 : ℕ) * (P + 4)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simp [cubeInputLogPolynomial]
      linarith

theorem exists_cube_mode_threshold_exp_budget (m q : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ (n d : ℕ) (P F L S ρ ε : ℝ),
      0 ≤ P → (n : ℝ) ≤ P → (d : ℝ) ≤ P →
      0 ≤ F → F ≤ Real.exp P → 0 ≤ L → L ≤ Real.exp P →
      0 ≤ S → S ≤ Real.exp P → 0 < ρ → 1 / ρ ≤ Real.exp P →
      0 < ε → 1 / ε ≤ Real.exp P →
      modeRemovalSideThreshold m d (cubeModePolynomialBudget q L) S ρ ε ≤ Real.exp ((P + K) ^ K) ∧
      modeRemovalRankThreshold m n d F (cubeModePolynomialBudget q L) S ρ ε ≤ Real.exp ((P + K) ^ K) := by
  obtain ⟨K₀, _, hthreshold⟩ := exists_mode_threshold_exp_budget m
  obtain ⟨K, hK, hpoly⟩ := exists_natPolynomial_eval_budget ((cubeInputLogPolynomial q + C K₀) ^ K₀)
  refine ⟨K, hK, ?_⟩
  intro n d P F L S ρ ε hP hn hd hF hFP hL hLP hS hSP hρ hρP hε hεP
  let P' := (cubeInputLogPolynomial q).eval₂ (Nat.castRingHom ℝ) P
  have hPP : P ≤ P' := cubeInputLogPolynomial_ge q hP
  have hEP : Real.exp P ≤ Real.exp P' := Real.exp_le_exp.mpr hPP
  obtain ⟨hs, hr⟩ := hthreshold n d P' F (cubeModePolynomialBudget q L) S ρ ε
    (hP.trans hPP) (hn.trans hPP) (hd.trans hPP) hF (hFP.trans hEP)
    (cubeModePolynomialBudget_pos q hL).le (cubeModePolynomialBudget_le_exp_input q hP hL hLP)
    hS (hSP.trans hEP) hρ (hρP.trans hEP) hε (hεP.trans hEP)
  have hb : (P' + K₀) ^ K₀ ≤ (P + K) ^ K := by
    simpa [P', Polynomial.eval₂_pow] using hpoly P hP
  exact ⟨hs.trans (Real.exp_le_exp.mpr hb), hr.trans (Real.exp_le_exp.mpr hb)⟩

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProjectedPointwiseCoefficient
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

noncomputable def gradedPolynomialSymbol :
    VectorPolynomial σ ℚ F.AssociatedGraded →ₗ[ℚ] F.PolynomialSymbol w :=
  (F.polynomialSymbolBasis b ω hlayers w).repr.symm.toLinearMap.comp
    (supportedCoordinates (F.associatedGradedBasis b ω hlayers)
      {z : (σ →₀ ℕ) × ι | Finsupp.weight w z.1 = ω z.2})

theorem gradedPolynomialSymbol_coordinate
    (p : VectorPolynomial σ ℚ F.AssociatedGraded) (z : SymbolBasisIndex w ω) :
    (F.polynomialSymbolBasis b ω hlayers w).repr (F.gradedPolynomialSymbol b ω hlayers w p) z =
      (F.associatedGradedBasis b ω hlayers).repr (coefficients p z.val.1) z.val.2 := by
  change ((F.polynomialSymbolBasis b ω hlayers w).repr
    ((F.polynomialSymbolBasis b ω hlayers w).repr.symm _)) z = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

@[simp] theorem gradedPolynomialSymbol_gradedSymbolPolynomial (x : F.PolynomialSymbol w) :
    F.gradedPolynomialSymbol b ω hlayers w (F.gradedSymbolPolynomial b ω hlayers w x) = x := by
  apply (F.polynomialSymbolBasis b ω hlayers w).repr.injective
  ext z
  rw [F.gradedPolynomialSymbol_coordinate, F.gradedSymbolPolynomial_coefficient]

noncomputable def homogeneousSymbolLift (α : σ →₀ ℕ) :
    F.AssociatedGraded →ₗ[ℚ] F.PolynomialSymbol w :=
  (F.gradedPolynomialSymbol b ω hlayers w).comp
    (coefficients.symm.toLinearMap.comp (Finsupp.lsingle α))

@[simp] theorem homogeneousSymbolLift_apply (α : σ →₀ ℕ) (v : F.AssociatedGraded) :
    F.homogeneousSymbolLift b ω hlayers w α v =
      F.gradedPolynomialSymbol b ω hlayers w (monomial α v) := by
  simp only [homogeneousSymbolLift, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Finsupp.lsingle_apply, coefficients_symm_single]

theorem homogeneousSymbolLift_coordinate [DecidableEq σ] (α : σ →₀ ℕ)
    (v : F.AssociatedGraded) (z : SymbolBasisIndex w ω) :
    (F.polynomialSymbolBasis b ω hlayers w).repr (F.homogeneousSymbolLift b ω hlayers w α v) z =
      if α = z.val.1 then (F.associatedGradedBasis b ω hlayers).repr v z.val.2 else 0 := by
  rw [F.homogeneousSymbolLift_apply, F.gradedPolynomialSymbol_coordinate, coefficients_monomial]
  by_cases h : α = z.val.1 <;> simp [h]

theorem gradedSymbolPolynomial_homogeneousSymbolLift (α : σ →₀ ℕ) (v : F.AssociatedGraded) :
    F.gradedSymbolPolynomial b ω hlayers w (F.homogeneousSymbolLift b ω hlayers w α v) =
      monomial α (basisGradeProjection (F.associatedGradedBasis b ω hlayers) ω (Finsupp.weight w α) v) := by
  classical
  apply coefficients.injective
  ext β
  apply (F.associatedGradedBasis b ω hlayers).repr.injective
  ext i
  rw [coefficients_monomial]
  by_cases hα : α = β
  · subst β
    rw [Finsupp.single_eq_same, basisGradeProjection_repr]
    by_cases hd : Finsupp.weight w α = ω i
    · rw [F.gradedSymbolPolynomial_coefficient b ω hlayers w _ ⟨(α, i), hd⟩,
        F.homogeneousSymbolLift_coordinate]
      simp only [hd, ite_true]
    · rw [F.gradedSymbolPolynomial_coefficient_of_ne b ω hlayers w _ α i hd]
      exact (ite_eq_right (Ne.symm hd)).symm
  · rw [Finsupp.single_eq_of_ne (Ne.symm hα), map_zero, Finsupp.zero_apply]
    by_cases hd : Finsupp.weight w β = ω i
    · rw [F.gradedSymbolPolynomial_coefficient b ω hlayers w _ ⟨(β, i), hd⟩,
        F.homogeneousSymbolLift_coordinate]
      exact ite_eq_right hα
    · exact F.gradedSymbolPolynomial_coefficient_of_ne b ω hlayers w _ β i hd

theorem homogeneousSymbolLift_coefficient (α : σ →₀ ℕ) (x : F.PolynomialSymbol w) :
    F.homogeneousSymbolLift b ω hlayers w α (coefficients (F.gradedSymbolPolynomial b ω hlayers w x) α) =
      basisCoordinateProjection (F.polynomialSymbolBasis b ω hlayers w) {z | z.val.1 = α} x := by
  classical
  apply (F.polynomialSymbolBasis b ω hlayers w).repr.injective
  ext z
  rw [F.homogeneousSymbolLift_coordinate, basisCoordinateProjection_repr]
  simp only [Set.mem_ofPred_eq]
  by_cases h : z.val.1 = α
  · rw [ite_eq_left h, ite_eq_left h.symm, ← h]
    exact F.gradedSymbolPolynomial_coefficient b ω hlayers w x z
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

section Coefficients

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem gradedSymbolPolynomial_coefficient_symbol (p : F.adaptedLieSubalgebra w) (α : σ →₀ ℕ) :
    coefficients (F.gradedSymbolPolynomial e ω hF w (F.polynomialSymbolMap w p)) α =
      F.associatedGradedPieceMap (Finsupp.weight w α) ⟨coefficients p.val α, p.property α⟩ := by
  apply (F.associatedGradedBasis e ω hF).repr.injective
  ext i
  rw [F.associatedGradedPieceMap_coordinate]
  by_cases hi : Finsupp.weight w α = ω i
  · rw [ite_eq_left hi]
    exact (F.gradedSymbolPolynomial_coefficient e ω hF w _ ⟨(α, i), hi⟩).trans
      (F.polynomialSymbolBasis_repr_map e ω hF w p ⟨(α, i), hi⟩)
  · rw [ite_eq_right hi]
    exact F.gradedSymbolPolynomial_coefficient_of_ne e ω hF w _ α i hi

end Coefficients

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (f : Basis κ ℚ M) (ν : κ → ℕ)
  (hG : ∀ j, G.layer j = Submodule.span ℚ (f '' {i | j ≤ ν i}))
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j) (w : σ → ℕ)

theorem gradedSymbolPolynomial_filteredMap_coefficient (x : F.PolynomialSymbol w) (α : σ →₀ ℕ) :
    coefficients (G.gradedSymbolPolynomial f ν hG w (F.filteredPolynomialSymbolMap G φ hφ w x)) α =
      F.associatedGradedMap G φ hφ (coefficients (F.gradedSymbolPolynomial e ω hF w x) α) := by
  obtain ⟨p, rfl⟩ := F.polynomialSymbolMap_surjective w x
  rw [F.filteredPolynomialSymbolMap_symbol, G.gradedSymbolPolynomial_coefficient_symbol,
    F.gradedSymbolPolynomial_coefficient_symbol, F.associatedGradedMap_piece]
  congr 1
  apply Subtype.ext
  exact F.filteredPolynomialMap_coefficient G φ hφ w p α

theorem gradedSymbolPolynomial_filteredMap (x : F.PolynomialSymbol w) :
    G.gradedSymbolPolynomial f ν hG w (F.filteredPolynomialSymbolMap G φ hφ w x) =
      VectorPolynomial.map (F.associatedGradedMap G φ hφ).toLinearMap
        (F.gradedSymbolPolynomial e ω hF w x) := by
  apply coefficients.injective
  ext α
  rw [coefficients_map]
  exact F.gradedSymbolPolynomial_filteredMap_coefficient G e ω hF f ν hG φ hφ w x α

theorem associatedGradedMap_basis_repr (i : ι) (j : κ) :
    (G.associatedGradedBasis f ν hG).repr
      (F.associatedGradedMap G φ hφ (F.associatedGradedBasis e ω hF i)) j =
      if ω i = ν j then f.repr (φ (e i)) j else 0 := by
  rw [G.associatedGradedBasis_repr, F.associatedGradedBasis_apply]
  change (G.polynomialSymbolBasis f ν hG (fun _ : Unit => 1)).repr
    (F.filteredPolynomialSymbolMap G φ hφ (fun _ : Unit => 1)
      (F.polynomialSymbolBasis e ω hF (fun _ : Unit => 1) _)) _ = _
  rw [F.filteredPolynomialSymbolMap_basis_repr G e ω hF f ν hG φ hφ]
  simp only [unitMonomial_injective.eq_iff]

theorem associatedGradedMap_gradeProjection (j : ℕ) (x : F.AssociatedGraded) :
    F.associatedGradedMap G φ hφ (basisGradeProjection (F.associatedGradedBasis e ω hF) ω j x) =
      basisGradeProjection (G.associatedGradedBasis f ν hG) ν j (F.associatedGradedMap G φ hφ x) := by
  apply basisBlockMap_commutes (F.associatedGradedBasis e ω hF) (G.associatedGradedBasis f ν hG)
    ω ν (F.associatedGradedMap G φ hφ).toLinearMap
  intro i k hik
  change (G.associatedGradedBasis f ν hG).repr
    (F.associatedGradedMap G φ hφ (F.associatedGradedBasis e ω hF i)) k = 0
  rw [F.associatedGradedMap_basis_repr G e ω hF f ν hG φ hφ, ite_eq_right (Ne.symm hik)]

theorem homogeneousSymbolLift_filteredMap (α : σ →₀ ℕ) (x : F.AssociatedGraded) :
    F.filteredPolynomialSymbolMap G φ hφ w (F.homogeneousSymbolLift e ω hF w α x) =
      G.homogeneousSymbolLift f ν hG w α (F.associatedGradedMap G φ hφ x) := by
  apply G.gradedSymbolPolynomial_injective f ν hG w
  rw [F.gradedSymbolPolynomial_filteredMap G e ω hF f ν hG φ hφ w,
    F.gradedSymbolPolynomial_homogeneousSymbolLift, G.gradedSymbolPolynomial_homogeneousSymbolLift,
    VectorPolynomial.map_monomial]
  apply congrArg (monomial α)
  exact F.associatedGradedMap_gradeProjection G e ω hF f ν hG φ hφ (Finsupp.weight w α) x

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

namespace NilpotentLieFiltration

variable {σ ι M : Type*} [LieRing M] [LieAlgebra ℚ M] {t : ℕ}
  (F : NilpotentLieFiltration M t)

theorem symbol_mem_pointwise_iff_refiltered_coefficients (b : Basis ι ℚ M) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (U : LieSubalgebra ℚ F.AssociatedGraded) (p : F.adaptedLieSubalgebra w) :
    F.polynomialSymbolMap w p ∈ F.symbolPointwiseSubalgebra b ω hF w U ↔
      ∀ α, coefficients p.val α ∈ F.gradedRefiltrationLayer U (Finsupp.weight w α) := by
  rw [F.mem_symbolPointwiseSubalgebra_iff]
  apply forall_congr'
  intro α
  rw [F.gradedSymbolPolynomial_coefficient_symbol]
  exact (F.mem_gradedRefiltrationLayer_iff U (Finsupp.weight w α)
    ⟨coefficients p.val α, p.property α⟩).symm

end NilpotentLieFiltration

namespace DegreeRankLieFiltration

variable {σ ι L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t r : ℕ} (G : DegreeRankLieFiltration L s r) (F : NilpotentLieFiltration M t)
  (φ : M →ₗ⁅ℚ⁆ (Fin 4 → L))
  (hφ : ∀ d x, x ∈ F.layer d → ∀ k, φ x k ∈ G.layer d 1)

theorem projectedHorizontalSymbolCoefficient_mem (b : Basis ι ℚ M) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (U : LieSubalgebra ℚ F.AssociatedGraded)
    (x : F.PolynomialSymbol w) (hx : x ∈ F.symbolPointwiseSubalgebra b ω hF w U)
    (α : σ →₀ ℕ) :
    G.projectedHorizontalSymbolCoefficient F φ hφ w α x ∈
      G.layerHorizontalImage (F.gradedRefiltrationLayer U) φ
        (fun d x hx => hφ d x (F.gradedRefiltrationLayer_le U d hx)) (Finsupp.weight w α) := by
  obtain ⟨p, rfl⟩ := F.polynomialSymbolMap_surjective w x
  have hcoef := (F.symbol_mem_pointwise_iff_refiltered_coefficients b ω hF w U p).mp hx α
  apply (G.mem_layerHorizontalImage _ _ _ _ _).mpr
  refine ⟨⟨coefficients p.val α, hcoef⟩, ?_⟩
  rw [G.projectedHorizontalSymbolCoefficient_symbol]
  rfl

theorem real_projectedHorizontalSymbolCoefficient_mem (b : Basis ι ℚ M) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (U : LieSubalgebra ℚ F.AssociatedGraded)
    (x : ℝ ⊗[ℚ] F.PolynomialSymbol w)
    (hx : x ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U))
    (α : σ →₀ ℕ) :
    (G.projectedHorizontalSymbolCoefficient F φ hφ w α).baseChange ℝ x ∈
      (G.layerHorizontalImage (F.gradedRefiltrationLayer U) φ
        (fun d x hx => hφ d x (F.gradedRefiltrationLayer_le U d hx))
          (Finsupp.weight w α)).baseChange ℝ := by
  let K := (F.symbolPointwiseSubalgebra b ω hF w U).toSubmodule
  let V := G.layerHorizontalImage (F.gradedRefiltrationLayer U) φ
    (fun d x hx => hφ d x (F.gradedRefiltrationLayer_le U d hx)) (Finsupp.weight w α)
  let f := G.projectedHorizontalSymbolCoefficient F φ hφ w α
  have hmap : K.map f ≤ V := by
    rintro y ⟨z, hz, rfl⟩
    exact G.projectedHorizontalSymbolCoefficient_mem F φ hφ b ω hF w U z hz α
  apply Submodule.baseChange_mono ℝ hmap
  rw [realification_map]
  exact ⟨x, hx, rfl⟩

end DegreeRankLieFiltration

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.RestrictedGradePathMembership
noncomputable section
namespace OAI

section

namespace Erdos3

theorem reset_splitting_in_quotient {G Q : Type*} [Group G] [Group Q]
    (φ : G →* Q) (H : Subgroup G) (E P R E₀ R₀ A D : G)
    (hP : P ∈ H) (hA : A ∈ H) (hD : D ∈ H)
    (hAq : φ A = φ (E₀⁻¹ * E)) (hDq : φ D = φ (R * R₀⁻¹)) :
    (E * A⁻¹) * (A * P * D) * (D⁻¹ * R) = E * P * R ∧
      A * P * D ∈ H ∧ φ (E * A⁻¹) = φ E₀ ∧ φ (D⁻¹ * R) = φ R₀ := by
  refine ⟨?_, H.mul_mem (H.mul_mem hA hP) hD, ?_, ?_⟩
  · group
  · rw [map_mul, map_inv, hAq, map_mul, map_inv]
    group
  · rw [map_mul, map_inv, hDq, map_mul, map_inv]
    group

namespace NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

theorem reset_real_splitting (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
    (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L))
    (hU : BasisGradedSubmodule (b.baseChange ℝ) w U.toSubmodule)
    (j : ℕ) (E P R E₀ R₀ : F.realification.Group)
    (hP : P.coord ∈ U)
    (hleft : NilpotentLieBCHGroup.quotientHom (hnil := F.realification.lowerCentralSeries_eq_bot) (F.realification.layerIdeal j) (E₀⁻¹ * E) ∈
      (NilpotentLieBCHGroup.realLieSubgroup (hnil := F.realification.lowerCentralSeries_eq_bot) U).map
        (NilpotentLieBCHGroup.quotientHom (hnil := F.realification.lowerCentralSeries_eq_bot) (F.realification.layerIdeal j)))
    (hright : NilpotentLieBCHGroup.quotientHom (hnil := F.realification.lowerCentralSeries_eq_bot) (F.realification.layerIdeal j) (R * R₀⁻¹) ∈
      (NilpotentLieBCHGroup.realLieSubgroup (hnil := F.realification.lowerCentralSeries_eq_bot) U).map
        (NilpotentLieBCHGroup.quotientHom (hnil := F.realification.lowerCentralSeries_eq_bot) (F.realification.layerIdeal j))) :
    let A := F.truncateRealGrades b w j (E₀⁻¹ * E)
    let D := F.truncateRealGrades b w j (R * R₀⁻¹)
    (E * A⁻¹) * (A * P * D) * (D⁻¹ * R) = E * P * R ∧
      (A * P * D).coord ∈ U ∧
      NilpotentLieBCHGroup.quotientHom (hnil := F.realification.lowerCentralSeries_eq_bot) (F.realification.layerIdeal j) (E * A⁻¹) =
        NilpotentLieBCHGroup.quotientHom (hnil := F.realification.lowerCentralSeries_eq_bot) (F.realification.layerIdeal j) E₀ ∧
      NilpotentLieBCHGroup.quotientHom (hnil := F.realification.lowerCentralSeries_eq_bot) (F.realification.layerIdeal j) (D⁻¹ * R) =
        NilpotentLieBCHGroup.quotientHom (hnil := F.realification.lowerCentralSeries_eq_bot) (F.realification.layerIdeal j) R₀ := by
  exact reset_splitting_in_quotient
    (NilpotentLieBCHGroup.quotientHom (hnil := F.realification.lowerCentralSeries_eq_bot) (F.realification.layerIdeal j))
    (NilpotentLieBCHGroup.realLieSubgroup (hnil := F.realification.lowerCentralSeries_eq_bot) U) E P R E₀ R₀
    (F.truncateRealGrades b w j (E₀⁻¹ * E)) (F.truncateRealGrades b w j (R * R₀⁻¹)) hP
    (F.truncateRealGrades_mem_of_quotient_mem b w hlayers U hU j _ hleft)
    (F.truncateRealGrades_mem_of_quotient_mem b w hlayers U hU j _ hright)
    (F.truncateRealGrades_quotient b w hlayers j _) (F.truncateRealGrades_quotient b w hlayers j _)

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_symbol_reset_bounds (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ T : σ → ℝ, (∀ i, 0 < T i) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ E E₀ R R₀ : F.RealPolynomialSymbolGroup w,
          F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) E →
          F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) E₀ →
          F.SymbolRationalGrid b ω hlayers w l R → F.SymbolRationalGrid b ω hlayers w l R₀ →
        ∀ j : ℕ,
          let A := F.truncateRealSymbol b ω hlayers w j (E₀⁻¹ * E)
          let D := F.truncateRealSymbol b ω hlayers w j (R * R₀⁻¹)
          F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + C) ^ C)) (E * A⁻¹) ∧
            F.SymbolRationalGrid b ω hlayers w m (D⁻¹ * R) := by
  obtain ⟨c₁, _, hslow₁⟩ := exists_symbol_slow_product_bound s a 2
  obtain ⟨c₂, _, hslow₂⟩ := exists_symbol_slow_product_bound s 1 2
  obtain ⟨cr, _, hrat⟩ := exists_symbol_rational_product_bound s 2
  let Q : Polynomial ℕ := (Polynomial.X + 2) ^ a + (Polynomial.X + Polynomial.C c₁) ^ c₁ +
    (Polynomial.X + Polynomial.C cr) ^ cr + Polynomial.X + 2
  let B : Polynomial ℕ := (Q + Polynomial.C c₂) ^ c₂ + (Q + Polynomial.C cr) ^ cr
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget B
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hlayers w hw H l p hH hl hp hι hσ hHp hlp hb T hT
  let q : ℝ := (p + 2) ^ a + (p + c₁) ^ c₁ + (p + cr) ^ cr + p + 2
  have ha0 : 0 ≤ (p + 2) ^ a := by positivity
  have hs0 : 0 ≤ (p + c₁) ^ c₁ := by positivity
  have hr0 : 0 ≤ (p + cr) ^ cr := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have haq : (p + 2) ^ a ≤ q + 2 := by dsimp [q]; linarith
  have hsq : (p + c₁) ^ c₁ ≤ q + 2 := by dsimp [q]; linarith
  have hrq : (p + cr) ^ cr ≤ q := by dsimp [q]; linarith
  have hboth : (q + c₂) ^ c₂ + (q + cr) ^ cr ≤ (p + C) ^ C := by
    simpa [B, Q, q, Polynomial.eval₂_pow] using hbound p hp
  have hsfinal : (q + c₂) ^ c₂ ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity)).trans hboth
  have hrfinal : (q + cr) ^ cr ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (by positivity)).trans hboth
  obtain ⟨m₁, hm₁, hm₁p, hlm₁, hproducts₁⟩ := hrat F b ω hlayers w hw H p hH hp hι hσ hHp hb l hl hlp
  obtain ⟨m₂, hm₂, hm₂p, hm₁m₂, hproducts₂⟩ := hrat F b ω hlayers w hw H q hH hq
    (hι.trans hpq) (hσ.trans hpq) (hHp.trans (Real.exp_le_exp.mpr hpq)) hb m₁ hm₁
    (hm₁p.trans (Real.exp_le_exp.mpr hrq))
  refine ⟨m₂, hm₂, hm₂p.trans (Real.exp_le_exp.mpr hrfinal), hlm₁.trans hm₁m₂, ?_⟩
  intro E E₀ R R₀ hE hE₀ hR hR₀
  have hA : F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + c₁) ^ c₁)) (E₀⁻¹ * E) := by
    have hi : ∀ g ∈ [E₀⁻¹, E], F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) g := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact (F.symbolSlowBound_inv_iff b ω hlayers w T _ E₀).mpr hE₀
      · exact hE
    simpa only [List.prod_cons, List.prod_nil, mul_one] using
      hslow₁ F b ω hlayers w hw H p hH hp hι hσ hHp hb T hT [E₀⁻¹, E] (by simp) hi
  have hD : F.SymbolRationalGrid b ω hlayers w m₁ (R * R₀⁻¹) := by
    have hi : ∀ g ∈ [R, R₀⁻¹], F.SymbolRationalGrid b ω hlayers w l g := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact hR
      · exact F.symbolRationalGrid_inv b ω hlayers w l hR₀
    simpa only [List.prod_cons, List.prod_nil, mul_one] using hproducts₁ [R, R₀⁻¹] (by simp) hi
  intro j
  dsimp only
  constructor
  · have hi : ∀ g ∈ [E, (F.truncateRealSymbol b ω hlayers w j (E₀⁻¹ * E))⁻¹],
        F.SymbolSlowBound b ω hlayers w T (Real.exp ((q + 2) ^ 1)) g := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact F.symbolSlowBound_mono b ω hlayers w T hT (Real.exp_le_exp.mpr (by simpa using haq)) _ hE
      · apply (F.symbolSlowBound_inv_iff b ω hlayers w T _ _).mpr
        exact F.symbolSlowBound_mono b ω hlayers w T hT (Real.exp_le_exp.mpr (by simpa using hsq)) _
          (F.truncateRealSymbol_slow b ω hlayers w j _ T _ hA)
    have hnew := hslow₂ F b ω hlayers w hw H q hH hq (hι.trans hpq) (hσ.trans hpq)
      (hHp.trans (Real.exp_le_exp.mpr hpq)) hb T hT
      [E, (F.truncateRealSymbol b ω hlayers w j (E₀⁻¹ * E))⁻¹] (by simp) hi
    simp only [List.prod_cons, List.prod_nil, mul_one] at hnew
    exact F.symbolSlowBound_mono b ω hlayers w T hT (Real.exp_le_exp.mpr hsfinal) _ hnew
  · have hi : ∀ g ∈ [(F.truncateRealSymbol b ω hlayers w j (R * R₀⁻¹))⁻¹, R],
        F.SymbolRationalGrid b ω hlayers w m₁ g := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact F.symbolRationalGrid_inv b ω hlayers w m₁
          (F.truncateRealSymbol_rational b ω hlayers w j _ m₁ hD)
      · exact F.symbolRationalGrid_mono b ω hlayers w hl hlm₁ _ hR
    simpa only [List.prod_cons, List.prod_nil, mul_one] using
      hproducts₂ [(F.truncateRealSymbol b ω hlayers w j (R * R₀⁻¹))⁻¹, R] (by simp) hi

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

abbrev RealSymbolGradeQuotientGroup (j : ℕ) :=
  NilpotentLieBCHGroup
    (F.RealPolynomialSymbol w ⧸ (F.polynomialSymbolFiltration w).realification.layerIdeal j) s
    (lie_quotient_lowerCentralSeries_eq_bot
      (realification_lowerCentralSeries_eq_bot (F.polynomialSymbol_lowerCentralSeries_eq_bot w))
      ((F.polynomialSymbolFiltration w).realification.layerIdeal j))

noncomputable def realSymbolGradeQuotientHom (j : ℕ) :
    F.RealPolynomialSymbolGroup w →* F.RealSymbolGradeQuotientGroup w j :=
  NilpotentLieBCHGroup.quotientHom ((F.polynomialSymbolFiltration w).realification.layerIdeal j)

theorem reset_real_symbol_splitting (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (U : LieSubalgebra ℚ (F.PolynomialSymbol w))
    (hU : BasisGradedSubmodule (F.polynomialSymbolBasis b ω hlayers w)
      (fun z => ω z.val.2) U.toSubmodule)
    (j : ℕ) (E P R E₀ R₀ : F.RealPolynomialSymbolGroup w)
    (hP : P.coord ∈ realificationLieSubalgebra U)
    (hleft : F.realSymbolGradeQuotientHom w j (E₀⁻¹ * E) ∈
      (NilpotentLieBCHGroup.realificationSubgroup
        (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) U).map (F.realSymbolGradeQuotientHom w j))
    (hright : F.realSymbolGradeQuotientHom w j (R * R₀⁻¹) ∈
      (NilpotentLieBCHGroup.realificationSubgroup
        (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) U).map (F.realSymbolGradeQuotientHom w j)) :
    let A := F.truncateRealSymbol b ω hlayers w j (E₀⁻¹ * E)
    let D := F.truncateRealSymbol b ω hlayers w j (R * R₀⁻¹)
    (E * A⁻¹) * (A * P * D) * (D⁻¹ * R) = E * P * R ∧
      (A * P * D).coord ∈ realificationLieSubalgebra U ∧
      F.realSymbolGradeQuotientHom w j (E * A⁻¹) = F.realSymbolGradeQuotientHom w j E₀ ∧
      F.realSymbolGradeQuotientHom w j (D⁻¹ * R) = F.realSymbolGradeQuotientHom w j R₀ := by
  have hUreal : BasisGradedSubmodule ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ)
      (fun z => ω z.val.2) (realificationLieSubalgebra U).toSubmodule :=
    hU.baseChange (F.polynomialSymbolBasis b ω hlayers w) (fun z => ω z.val.2) U.toSubmodule
  exact (F.polynomialSymbolFiltration w).reset_real_splitting
    (F.polynomialSymbolBasis b ω hlayers w) (fun z => ω z.val.2)
    (F.polynomialSymbolFiltration_layer b ω hlayers w) (realificationLieSubalgebra U) hUreal
    j E P R E₀ R₀ hP hleft hright

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_controlled_symbol_reset (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ T : σ → ℝ, (∀ i, 0 < T i) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ U : LieSubalgebra ℚ (F.PolynomialSymbol w),
        BasisGradedSubmodule (F.polynomialSymbolBasis b ω hlayers w) (fun z => ω z.val.2) U.toSubmodule →
        ∀ (j : ℕ) (E P R E₀ R₀ : F.RealPolynomialSymbolGroup w),
        P.coord ∈ realificationLieSubalgebra U →
        F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) E →
        F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) E₀ →
        F.SymbolRationalGrid b ω hlayers w l R → F.SymbolRationalGrid b ω hlayers w l R₀ →
        F.realSymbolGradeQuotientHom w j (E₀⁻¹ * E) ∈
          (NilpotentLieBCHGroup.realificationSubgroup
            (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) U).map (F.realSymbolGradeQuotientHom w j) →
        F.realSymbolGradeQuotientHom w j (R * R₀⁻¹) ∈
          (NilpotentLieBCHGroup.realificationSubgroup
            (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) U).map (F.realSymbolGradeQuotientHom w j) →
        let A := F.truncateRealSymbol b ω hlayers w j (E₀⁻¹ * E)
        let D := F.truncateRealSymbol b ω hlayers w j (R * R₀⁻¹)
        (E * A⁻¹) * (A * P * D) * (D⁻¹ * R) = E * P * R ∧
          (A * P * D).coord ∈ realificationLieSubalgebra U ∧
          F.realSymbolGradeQuotientHom w j (E * A⁻¹) = F.realSymbolGradeQuotientHom w j E₀ ∧
          F.realSymbolGradeQuotientHom w j (D⁻¹ * R) = F.realSymbolGradeQuotientHom w j R₀ ∧
          F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + C) ^ C)) (E * A⁻¹) ∧
          F.SymbolRationalGrid b ω hlayers w m (D⁻¹ * R) := by
  obtain ⟨C, hC, hbound⟩ := exists_symbol_reset_bounds s a
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hlayers w hw H l p hH hl hp hι hσ hHp hlp hb T hT
  obtain ⟨m, hm, hmp, hlm, hreset⟩ := hbound F b ω hlayers w hw H l p hH hl hp hι hσ hHp hlp hb T hT
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro U hU j E P R E₀ R₀ hP hE hE₀ hR hR₀ hleft hright
  obtain ⟨hprod, hmid, hEeq, hReq⟩ := F.reset_real_symbol_splitting w b ω hlayers U hU j E P R E₀ R₀ hP hleft hright
  obtain ⟨hslow, hgrid⟩ := hreset E E₀ R R₀ hE hE₀ hR hR₀ j
  exact ⟨hprod, hmid, hEeq, hReq, hslow, hgrid⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3
open Module VectorPolynomial
open scoped TensorProduct BigOperators

namespace VectorPolynomial

theorem coefficients_realChartSubstitute_mem_of_range
    {σ τ V : Type*} [AddCommGroup V] [Module ℚ V] [Module ℝ V]
    [IsScalarTower ℚ ℝ V] (U : Submodule ℝ V)
    (K : Set (σ → ℝ)) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ u : τ → ℝ, (fun i => MvPolynomial.eval u (β i)) ∈ K)
    (p : VectorPolynomial σ ℚ V) (hp : ∀ t ∈ K, eval₂ t p ∈ U) :
    ∀ α, coefficients (realChartSubstitute β p) α ∈ U := by
  apply (eval₂_mem_iff_coefficients U _).mp
  intro u
  rw [eval₂_realChartSubstitute]
  exact hp _ (hβ u)

end VectorPolynomial

namespace NilpotentLieFiltration
variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem restricted_grade_path_coefficients
    (w : σ → ℕ) (U : Submodule ℚ F.AssociatedGraded)
    (K : Set (σ → ℝ)) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ u : τ → ℝ, (fun i => MvPolynomial.eval u (β i)) ∈ K)
    (x : F.RealPolynomialSymbol w) (k : ℕ)
    (hx : ∀ t ∈ K, ∀ j < k, F.realSymbolGradeEvaluation b ω hF w j t x ∈ U.baseChange ℝ) :
    ∀ j < k, ∀ α, coefficients (realChartSubstitute β
      (F.realGradedSymbolPolynomial b ω hF w
        (basisGradeProjection ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ)
          (fun z => ω z.val.2) j x))) α ∈ U.baseChange ℝ := by
  intro j hj
  apply coefficients_realChartSubstitute_mem_of_range (U.baseChange ℝ) K β hβ
  intro t ht
  exact hx t ht j hj

theorem truncateRealSymbol_mem_of_grade_values
    (w : σ → ℕ) (U : LieSubalgebra ℚ F.AssociatedGraded)
    (x : F.RealPolynomialSymbolGroup w) (k : ℕ)
    (hx : ∀ t : σ → ℝ, ∀ j < k,
      F.realSymbolGradeEvaluation b ω hF w j t x.coord ∈ realificationLieSubalgebra U) :
    (F.truncateRealSymbol b ω hF w k x).coord ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U) := by
  apply (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF w U _).mpr
  intro t
  rw [F.truncateRealSymbol_coord, basisBelowProjection_eq_sum_grades]
  simp only [map_sum]
  apply (realificationLieSubalgebra U).toSubmodule.sum_mem
  intro j hj
  exact hx t j (Finset.mem_range.mp hj)

theorem realSymbolGradeQuotient_mem_of_grade_values
    (w : σ → ℕ) (U : LieSubalgebra ℚ F.AssociatedGraded)
    (x : F.RealPolynomialSymbolGroup w) (k : ℕ)
    (hx : ∀ t : σ → ℝ, ∀ j < k,
      F.realSymbolGradeEvaluation b ω hF w j t x.coord ∈ realificationLieSubalgebra U) :
    F.realSymbolGradeQuotientHom w k x ∈
      (NilpotentLieBCHGroup.realificationSubgroup
        (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w)
        (F.symbolPointwiseSubalgebra b ω hF w U)).map (F.realSymbolGradeQuotientHom w k) := by
  apply Subgroup.mem_map.mpr
  refine ⟨F.truncateRealSymbol b ω hF w k x,
    F.truncateRealSymbol_mem_of_grade_values b ω hF w U x k hx, ?_⟩
  exact F.truncateRealSymbol_quotient b ω hF w k x

theorem realSymbolGradeQuotient_mem_of_restricted_path
    (w : σ → ℕ) (v : τ → ℕ) (U : LieSubalgebra ℚ F.AssociatedGraded)
    (K : Set (σ → ℝ)) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ u : τ → ℝ, (fun i => MvPolynomial.eval u (β i)) ∈ K)
    (x : F.RealPolynomialSymbol w) (y : F.RealPolynomialSymbolGroup v) (k : ℕ)
    (hx : ∀ t ∈ K, ∀ j < k,
      F.realSymbolGradeEvaluation b ω hF w j t x ∈ realificationLieSubalgebra U)
    (hy : ∀ u : τ → ℝ, ∀ j < k,
      F.realSymbolGradeEvaluation b ω hF v j u y.coord =
        F.realSymbolGradeEvaluation b ω hF w j
          (fun i => MvPolynomial.eval u (β i)) x) :
    F.realSymbolGradeQuotientHom v k y ∈
      (NilpotentLieBCHGroup.realificationSubgroup
        (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot v)
        (F.symbolPointwiseSubalgebra b ω hF v U)).map (F.realSymbolGradeQuotientHom v k) := by
  apply F.realSymbolGradeQuotient_mem_of_grade_values b ω hF v U y k
  intro u j hj
  rw [hy u j hj]
  exact hx _ (hβ u) j hj

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FastCoefficientBlocks
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {K V ι δ ε : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem basisCoordinateProjection_coarser_block (b : Basis ι K V) (c : ι → δ)
    (f : δ → ε) (d : δ) (e : ε) [Decidable (f d = e)] (x : V) :
    basisCoordinateProjection b {i | f (c i) = e}
      (basisCoordinateProjection b {i | c i = d} x) =
      if f d = e then basisCoordinateProjection b {i | c i = d} x else 0 := by
  classical
  apply b.repr.injective
  ext i
  by_cases hi : c i = d <;> by_cases hd : f d = e <;>
    simp_all [basisCoordinateProjection_repr]

theorem BasisBlockInvariant.coarser [Fintype ι]
    (b : Basis ι K V) (c : ι → δ) (U : Submodule K V)
    (hU : BasisBlockInvariant b c U) (f : δ → ε) :
    BasisBlockInvariant b (fun i => f (c i)) U := by
  classical
  intro e x hx
  rw [← sum_basisBlockProjection b c x, map_sum]
  apply U.sum_mem
  intro d _
  rw [basisCoordinateProjection_coarser_block]
  split_ifs
  · exact hU d x hx
  · exact U.zero_mem

theorem BasisBlockInvariant.graded [Fintype ι]
    (b : Basis ι K V) (c : ι → δ) (U : Submodule K V)
    (hU : BasisBlockInvariant b c U) (f : δ → ℕ) :
    BasisGradedSubmodule b (fun i => f (c i)) U :=
  hU.coarser b c U f

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem reducedSquareSnd_kernel_monomial_blocks :
    BasisBlockInvariant (F.reducedSquareSymbolBasis e ω hF w) (fun z => z.val.1)
      (F.reducedSquareSndSymbolMap w).ker.toSubmodule :=
  basisBlockInvariant_ker (F.reducedSquareSymbolBasis e ω hF w)
    (F.quotientTopSymbolBasis e ω hF w) (fun z => z.val.1) (fun z => z.val.1)
    (F.reducedSquareSndSymbolMap w).toLinearMap (F.reducedSquareSndSymbolMap_monomial_blocks e ω hF w)

theorem firstCoefficientFastSubmodule_monomial_blocks (hw : ∀ i, 0 < w i)
    (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (hU : BasisBlockInvariant (F.reducedSquareSymbolBasis e ω hF w) (fun z => z.val.1) U) :
    BasisBlockInvariant (F.firstCoefficientBasis e ω hF w) (fun z => z.val.1)
      (F.firstCoefficientFastSubmodule w hw U) := by
  rw [F.firstCoefficientFastSubmodule_eq_image]
  apply BasisBlockInvariant.map (F.reducedSquareSymbolBasis e ω hF w)
    (F.firstCoefficientBasis e ω hF w) (fun z => z.val.1) (fun z => z.val.1)
    (F.reducedSquareCoefficientMap w) (F.reducedSquareCoefficientMap_monomial_blocks e ω hF w)
  exact hU.inf _ _ _ _ (F.reducedSquareSnd_kernel_monomial_blocks e ω hF w)

theorem firstCoefficientFastSubmodule_graded [Fintype (FirstCoefficientIndex w ω)]
    (hw : ∀ i, 0 < w i) (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (hU : BasisBlockInvariant (F.reducedSquareSymbolBasis e ω hF w) (fun z => z.val.1) U) :
    BasisGradedSubmodule (F.firstCoefficientBasis e ω hF w) (fun z => ω z.val.2)
      (F.firstCoefficientFastSubmodule w hw U) := by
  have h := (F.firstCoefficientFastSubmodule_monomial_blocks e ω hF w hw U hU).graded
    (F.firstCoefficientBasis e ω hF w) (fun z => z.val.1) _ (fun α => Finsupp.weight w α + 1)
  have he : (fun z : FirstCoefficientIndex w ω => Finsupp.weight w z.val.1 + 1) =
      (fun z => ω z.val.2) := funext (fun z => z.property)
  rwa [he] at h

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.HomogeneousGradedProjectionBounds
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration
open Module
variable {ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (hc : BasisHomogeneousBrackets c ν)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

noncomputable def homogeneousGradedProjection : F.AssociatedGraded →ₗ⁅ℚ⁆ M :=
  (G.homogeneousAssociatedGradedEquiv c ν hG hc).toLieHom.comp
    (F.associatedGradedMap G φ hφ)

@[simp] theorem homogeneousGradedProjection_repr (x : F.AssociatedGraded) (j : κ) :
    c.repr (F.homogeneousGradedProjection G c ν hG hc φ hφ x) j =
      (G.associatedGradedBasis c ν hG).repr (F.associatedGradedMap G φ hφ x) j :=
  G.homogeneousAssociatedGradedEquiv_repr c ν hG hc _ j

variable (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem homogeneousGradedProjection_basis_repr (i : ι) (j : κ) :
    c.repr (F.homogeneousGradedProjection G c ν hG hc φ hφ
      (F.associatedGradedBasis b ω hF i)) j =
      if ω i = ν j then c.repr (φ (b i)) j else 0 := by
  rw [F.homogeneousGradedProjection_repr,
    F.associatedGradedMap_basis_repr G b ω hF c ν hG φ hφ]

theorem homogeneousGradedProjection_gradeProjection (r : ℕ) (x : F.AssociatedGraded) :
    F.homogeneousGradedProjection G c ν hG hc φ hφ
      (basisGradeProjection (F.associatedGradedBasis b ω hF) ω r x) =
      basisGradeProjection c ν r (F.homogeneousGradedProjection G c ν hG hc φ hφ x) := by
  apply basisBlockMap_commutes (F.associatedGradedBasis b ω hF) c ω ν
    (F.homogeneousGradedProjection G c ν hG hc φ hφ).toLinearMap
  intro i j hij
  change c.repr (F.homogeneousGradedProjection G c ν hG hc φ hφ
    (F.associatedGradedBasis b ω hF i)) j = 0
  rw [F.homogeneousGradedProjection_basis_repr G c ν hG hc φ hφ b ω hF]
  exact ite_eq_right (Ne.symm hij)

theorem homogeneousGradedProjection_image_graded
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule) :
    BasisGradedSubmodule c ν
      (W.map (F.homogeneousGradedProjection G c ν hG hc φ hφ)).toSubmodule := by
  rintro r y ⟨x, hx, rfl⟩
  exact ⟨basisGradeProjection (F.associatedGradedBasis b ω hF) ω r x, hW r x hx,
    F.homogeneousGradedProjection_gradeProjection G c ν hG hc φ hφ b ω hF r x⟩

 theorem homogeneousGradedProjection_span {J : Type*}
    (W : LieSubalgebra ℚ F.AssociatedGraded) (v : J → F.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule) :
    Submodule.span ℚ (Set.range (fun j => F.homogeneousGradedProjection G c ν hG hc φ hφ (v j))) =
      (W.map (F.homogeneousGradedProjection G c ν hG hc φ hφ)).toSubmodule := by
  change _ = W.toSubmodule.map (F.homogeneousGradedProjection G c ν hG hc φ hφ).toLinearMap
  rw [← hv, Submodule.map_span]
  congr 1
  exact Set.range_comp _ _

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped BigOperators

variable {ι κ L M : Type*} [Fintype ι]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (hc : BasisHomogeneousBrackets c ν)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem homogeneousGradedProjection_repr_sum (x : F.AssociatedGraded) (j : κ) :
    c.repr (F.homogeneousGradedProjection G c ν hG hc φ hφ x) j =
      ∑ i, (F.associatedGradedBasis b ω hF).repr x i *
        (if ω i = ν j then c.repr (φ (b i)) j else 0) := by
  classical
  conv_lhs => rw [← (F.associatedGradedBasis b ω hF).sum_repr x]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, F.homogeneousGradedProjection_basis_repr G c ν hG hc φ hφ b ω hF]

theorem homogeneousGradedProjection_coordinate_height {H K : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ i j, RationalHeightLE (c.repr (φ (b i)) j) H)
    (x : F.AssociatedGraded)
    (hx : ∀ i, RationalHeightLE ((F.associatedGradedBasis b ω hF).repr x i) K) (j : κ) :
    RationalHeightLE (c.repr (F.homogeneousGradedProjection G c ν hG hc φ hφ x) j)
      ((Fintype.card ι + 1) * (K * H) ^ Fintype.card ι) := by
  apply linearMap_coordinate_height (F.associatedGradedBasis b ω hF) c
    (F.homogeneousGradedProjection G c ν hG hc φ hφ).toLinearMap _ x hx j
  intro i k
  change RationalHeightLE (c.repr
    (F.homogeneousGradedProjection G c ν hG hc φ hφ (F.associatedGradedBasis b ω hF i)) k) H
  rw [F.homogeneousGradedProjection_basis_repr G c ν hG hc φ hφ b ω hF]
  split_ifs
  · exact hentries i k
  · exact ⟨by simp, by simpa using hH⟩

theorem homogeneousGradedProjection_coordinate_logHeight {p : ℝ}
    (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hentries : ∀ i j, rationalLogHeight (c.repr (φ (b i)) j) ≤ p)
    (x : F.AssociatedGraded)
    (hx : ∀ i, rationalLogHeight ((F.associatedGradedBasis b ω hF).repr x i) ≤ p) (j : κ) :
    rationalLogHeight (c.repr (F.homogeneousGradedProjection G c ν hG hc φ hφ x) j) ≤
      (p + 2) ^ 4 := by
  apply rational_functional_value_logHeight (F.associatedGradedBasis b ω hF)
    ((c.coord j).comp (F.homogeneousGradedProjection G c ν hG hc φ hφ).toLinearMap)
    hp hι _ x hx
  intro i
  change rationalLogHeight (c.repr
    (F.homogeneousGradedProjection G c ν hG hc φ hφ (F.associatedGradedBasis b ω hF i)) j) ≤ p
  rw [F.homogeneousGradedProjection_basis_repr G c ν hG hc φ hφ b ω hF]
  split_ifs
  · exact hentries i j
  · simpa [rationalLogHeight] using hp

theorem homogeneousGradedProjection_coordinate_ceil_height {p : ℝ}
    (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hentries : ∀ i j, rationalLogHeight (c.repr (φ (b i)) j) ≤ p)
    (x : F.AssociatedGraded)
    (hx : ∀ i, rationalLogHeight ((F.associatedGradedBasis b ω hF).repr x i) ≤ p) (j : κ) :
    RationalHeightLE (c.repr (F.homogeneousGradedProjection G c ν hG hc φ hφ x) j)
      ⌈Real.exp ((p + 2) ^ 4)⌉₊ :=
  rationalHeightLE_ceil_exp
    (F.homogeneousGradedProjection_coordinate_logHeight G c ν hG hc φ hφ b ω hF
      hp hι hentries x hx j)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedRealifiedSquareOrbit
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

namespace NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

def squareLayerConstraint (j : ℕ) : F.squareLieSubalgebra →ₗ[ℚ]
    ((L ⧸ F.layer j) × (L ⧸ F.layer (j + 1))) :=
  ((F.layer j).mkQ.comp F.squareSnd.toLinearMap).prod
    ((F.layer (j + 1)).mkQ.comp (F.squareFst.toLinearMap - F.squareSnd.toLinearMap))

theorem squareLayer_eq_ker_constraint (j : ℕ) :
    F.squareFiltration.layer j = LinearMap.ker (F.squareLayerConstraint j) := by
  ext x
  rw [F.mem_squareFiltration_layer, F.mem_squareLayer_iff_second_and_difference]
  change (x.val.2 ∈ F.layer j ∧ x.val.1 - x.val.2 ∈ F.layer (j + 1)) ↔
    ((F.layer j).mkQ x.val.2, (F.layer (j + 1)).mkQ (x.val.1 - x.val.2)) = 0
  simp only [Prod.mk_eq_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem realifiedSquareEquiv_mem_layer (j : ℕ) (x : ℝ ⊗[ℚ] F.squareLieSubalgebra) :
    x ∈ F.squareFiltration.realification.layer j ↔
      F.realifiedSquareEquiv x ∈ F.realification.squareFiltration.layer j := by
  change x ∈ (F.squareFiltration.layer j).baseChange ℝ ↔ _
  rw [F.squareLayer_eq_ker_constraint, realification_ker, LinearMap.mem_ker,
    F.realification.mem_squareFiltration_layer,
    F.realification.mem_squareLayer_iff_second_and_difference]
  change (F.squareLayerConstraint j).baseChange ℝ x = 0 ↔
    F.realification.squareSnd (F.realifiedSquareEquiv x) ∈ F.realification.layer j ∧
      F.realification.squareFst (F.realifiedSquareEquiv x) -
        F.realification.squareSnd (F.realifiedSquareEquiv x) ∈ F.realification.layer (j + 1)
  rw [F.realifiedSquareEquiv_snd, F.realifiedSquareEquiv_fst]
  simp only [squareLayerConstraint, realification_prod_eq_zero_iff,
    LinearMap.baseChange_comp, LinearMap.comp_apply, realification_mkQ_eq_zero_iff,
    LinearMap.baseChange_sub, LinearMap.sub_apply]
  rfl

theorem realifiedSquareEquiv_symm_mem_layer (j : ℕ) (x : F.realification.squareLieSubalgebra) :
    F.realifiedSquareEquiv.symm x ∈ F.squareFiltration.realification.layer j ↔
      x ∈ F.realification.squareFiltration.layer j := by
  rw [F.realifiedSquareEquiv_mem_layer, LinearEquiv.apply_symm_apply]

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup VectorPolynomial
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def realifiedSquareGroupEquiv :
    F.squareFiltration.realification.Group ≃* F.realification.squareFiltration.Group where
  toFun g := ⟨F.realifiedSquareEquiv g.coord⟩
  invFun g := ⟨F.realifiedSquareEquiv.symm g.coord⟩
  left_inv g := NilpotentLieBCHGroup.ext (F.realifiedSquareEquiv.symm_apply_apply g.coord)
  right_inv g := NilpotentLieBCHGroup.ext (F.realifiedSquareEquiv.apply_symm_apply g.coord)
  map_mul' g h := NilpotentLieBCHGroup.ext
    (map_lieBCH_of_nilpotent_steps F.realifiedSquareLieEquiv.toLieHom
      F.squareFiltration.realification.lowerCentralSeries_eq_bot
      F.realification.squareFiltration.lowerCentralSeries_eq_bot g.coord h.coord)

noncomputable def realSquareFstHom : F.squareFiltration.realification.Group →* F.realification.Group :=
  realificationMap (hnil := F.squareFiltration.lowerCentralSeries_eq_bot)
    (hM := F.lowerCentralSeries_eq_bot) F.squareFst

noncomputable def realSquareSndHom : F.squareFiltration.realification.Group →* F.realification.Group :=
  realificationMap (hnil := F.squareFiltration.lowerCentralSeries_eq_bot)
    (hM := F.lowerCentralSeries_eq_bot) F.squareSnd

theorem realifiedSquareGroupEquiv_fst (g : F.squareFiltration.realification.Group) :
    F.realification.squareFstHom (F.realifiedSquareGroupEquiv g) = F.realSquareFstHom g := by
  apply NilpotentLieBCHGroup.ext
  exact F.realifiedSquareEquiv_fst g.coord

theorem realifiedSquareGroupEquiv_snd (g : F.squareFiltration.realification.Group) :
    F.realification.squareSndHom (F.realifiedSquareGroupEquiv g) = F.realSquareSndHom g := by
  apply NilpotentLieBCHGroup.ext
  exact F.realifiedSquareEquiv_snd g.coord

noncomputable def realifiedSquareOrbit {σ : Type*} {w : σ → ℕ}
    (q : F.realification.squareFiltration.PolynomialOrbit w) :
    F.squareFiltration.realification.PolynomialOrbit w :=
  polynomialOrbitOfLog (VectorPolynomial.map F.realifiedSquareEquiv.symm.toLinearMap q.log)
    (F.realification.squareFiltration.adapted_map F.squareFiltration.realification
      F.realifiedSquareEquiv.symm.toLinearMap
      (fun j x hx => (F.realifiedSquareEquiv_symm_mem_layer j x).mpr hx) w q.adapted)

theorem realifiedSquareOrbit_eval {σ : Type*} {w : σ → ℕ}
    (q : F.realification.squareFiltration.PolynomialOrbit w) (x : σ → ℤ) :
    F.realifiedSquareGroupEquiv
      (F.squareFiltration.realification.polynomialOrbitEval w x (F.realifiedSquareOrbit q)) =
        F.realification.squareFiltration.polynomialOrbitEval w x q := by
  apply NilpotentLieBCHGroup.ext
  change F.realifiedSquareEquiv (eval (fun i => (x i : ℚ))
    (VectorPolynomial.map F.realifiedSquareEquiv.symm.toLinearMap q.log)) = _
  rw [eval_map]
  exact F.realifiedSquareEquiv.apply_symm_apply _

theorem realifiedSquareOrbit_fst {σ : Type*} {w : σ → ℕ}
    (q : F.realification.squareFiltration.PolynomialOrbit w) (x : σ → ℤ) :
    F.realSquareFstHom (F.squareFiltration.realification.polynomialOrbitEval w x
      (F.realifiedSquareOrbit q)) =
        F.realification.squareFstHom (F.realification.squareFiltration.polynomialOrbitEval w x q) := by
  rw [← F.realifiedSquareGroupEquiv_fst, F.realifiedSquareOrbit_eval]

theorem realifiedSquareOrbit_snd {σ : Type*} {w : σ → ℕ}
    (q : F.realification.squareFiltration.PolynomialOrbit w) (x : σ → ℤ) :
    F.realSquareSndHom (F.squareFiltration.realification.polynomialOrbitEval w x
      (F.realifiedSquareOrbit q)) =
        F.realification.squareSndHom (F.realification.squareFiltration.polynomialOrbitEval w x q) := by
  rw [← F.realifiedSquareGroupEquiv_snd, F.realifiedSquareOrbit_eval]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (Γ : Subgroup F.Group)

theorem realSquareLattice_le_fst :
    (F.squareLattice Γ).map realificationHom ≤
      (Γ.map realificationHom).comap F.realSquareFstHom := by
  apply realificationMap_subgroup F.squareFst
  exact F.squareLattice_le_fst Γ

theorem realSquareLattice_le_snd :
    (F.squareLattice Γ).map realificationHom ≤
      (Γ.map realificationHom).comap F.realSquareSndHom := by
  apply realificationMap_subgroup F.squareSnd
  exact F.squareLattice_le_snd Γ

noncomputable def realSquareObservable (ε : F.realification.Group)
    (u : F.realification.Group ⧸ Γ.map realificationHom → ℂ)
    (x : F.squareFiltration.realification.Group ⧸ (F.squareLattice Γ).map realificationHom) : ℂ :=
  u (ε • cosetMap _ _ F.realSquareFstHom (F.realSquareLattice_le_fst Γ) x) *
    star (u (cosetMap _ _ F.realSquareSndHom (F.realSquareLattice_le_snd Γ) x))

theorem realSquareObservable_mk (ε : F.realification.Group)
    (u : F.realification.Group ⧸ Γ.map realificationHom → ℂ)
    (g : F.squareFiltration.realification.Group) :
    F.realSquareObservable Γ ε u (QuotientGroup.mk g) =
      F.realification.squareObservable (Γ.map realificationHom) ε u
        (QuotientGroup.mk (F.realifiedSquareGroupEquiv g)) := by
  rw [F.realification.squareObservable_mk, F.realifiedSquareGroupEquiv_fst,
    F.realifiedSquareGroupEquiv_snd]
  rfl

theorem realSquareObservable_norm_le (ε : F.realification.Group)
    (u : F.realification.Group ⧸ Γ.map realificationHom → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hu : ∀ x, ‖u x‖ ≤ B)
    (x : F.squareFiltration.realification.Group ⧸ (F.squareLattice Γ).map realificationHom) :
    ‖F.realSquareObservable Γ ε u x‖ ≤ B ^ 2 := by
  rw [realSquareObservable, norm_mul, norm_star, pow_two]
  exact mul_le_mul (hu _) (hu _) (norm_nonneg _) hB

theorem realSquareObservable_top_invariant (ε : F.realification.Group)
    (u : F.realification.Group ⧸ Γ.map realificationHom → ℂ)
    (χ : F.realification.Group → CircleFourier.Circle)
    (hu : ∀ z ∈ F.realification.subgroup s, ∀ x, u (z • x) = character (χ z) * u x)
    (k : F.squareFiltration.realification.Group) (hk : k ∈ F.squareFiltration.realification.subgroup s)
    (x : F.squareFiltration.realification.Group ⧸ (F.squareLattice Γ).map realificationHom) :
    F.realSquareObservable Γ ε u (k • x) = F.realSquareObservable Γ ε u x := by
  induction x using Quotient.inductionOn with
  | h g =>
    change F.realSquareObservable Γ ε u (QuotientGroup.mk (k * g)) = _
    rw [F.realSquareObservable_mk, F.realSquareObservable_mk, map_mul]
    exact F.realification.squareObservable_top_invariant _ ε u χ hu
      (F.realifiedSquareGroupEquiv k) ((F.realifiedSquareEquiv_mem_layer s k.coord).mp hk)
      (QuotientGroup.mk (F.realifiedSquareGroupEquiv g))

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (Γ : Subgroup F.Group)

theorem exists_realSquare_observable_descent (ε : F.realification.Group)
    (u : F.realification.Group ⧸ Γ.map realificationHom → ℂ)
    (χ : F.realification.Group → CircleFourier.Circle)
    (hu : ∀ z ∈ F.realification.subgroup (s + 1), ∀ x, u (z • x) = character (χ z) * u x) :
    let I := F.squareFiltration.layerIdeal (s + 1)
    let π := F.squareFiltration.realQuotientStepHom I (t := s) le_rfl
    let Λ := ((F.squareLattice Γ).map (F.squareFiltration.quotientStepHom I (t := s) le_rfl)).map
      realificationHom
    ∃! v : F.squareFiltration.quotientTop.realification.Group ⧸ Λ → ℂ,
      ∀ g : F.squareFiltration.realification.Group,
        v (QuotientGroup.mk (π g)) = F.realSquareObservable Γ ε u (QuotientGroup.mk g) := by
  dsimp only
  apply exists_unique_observable_reconstruction _
    (F.squareFiltration.realQuotientStepHom_surjective _ le_rfl)
    ((F.squareLattice Γ).map realificationHom) _
    (F.squareFiltration.realQuotientStepHom_lattice _ le_rfl (F.squareLattice Γ)).le
    (F.realSquareObservable Γ ε u)
  intro k hk x
  exact F.realSquareObservable_top_invariant Γ ε u χ hu k
    ((F.squareFiltration.mem_realQuotientStepHom_ker _ le_rfl k).mp hk)
    (QuotientGroup.mk x)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  [TopologicalSpace (ℝ ⊗[ℚ] F.squareLieSubalgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] F.squareLieSubalgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] F.squareLieSubalgebra)]
  [T2Space (ℝ ⊗[ℚ] F.squareLieSubalgebra)]
  [TopologicalSpace (ℝ ⊗[ℚ] (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)))]
  [T2Space (ℝ ⊗[ℚ] (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)))]

theorem exists_lipschitz_realSquare_descent
    (b : Basis ι ℚ F.squareLieSubalgebra)
    (c : Basis κ ℚ (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)))
    (l m H : ℕ) (hl : 0 < l) (hm : 0 < m) (hH : 1 ≤ H)
    (hin : bchSubgroupCoordinates b (F.squareLattice Γ) ⊆ denominatorGrid l)
    (hout : bchSubgroupCoordinates c ((F.squareLattice Γ).map
      (F.squareFiltration.quotientStepHom (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl)) ⊆
        denominatorGrid m)
    (he : ∀ i j, RationalHeightLE
      (c.repr (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1)) (b j)) i) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants c i j k) H)
    (ε : F.realification.Group) (u : F.realification.Group ⧸ Γ.map realificationHom → ℂ)
    (χ : F.realification.Group → CircleFourier.Circle)
    (hu : ∀ z ∈ F.realification.subgroup (s + 1), ∀ x, u (z • x) = character (χ z) * u x)
    (A B : ℝ≥0)
    (hLip : letI := realificationQuotientMetricSpace b (F.squareLattice Γ) l hl hin
      LipschitzWith A (F.realSquareObservable Γ ε u))
    (hb : ∀ x, ‖u x‖ ≤ B) :
    let I := F.squareFiltration.layerIdeal (s + 1)
    let Δ := (F.squareLattice Γ).map (F.squareFiltration.quotientStepHom I (t := s) le_rfl)
    letI := realificationQuotientMetricSpace c Δ m hm hout
    ∃ v : F.squareFiltration.quotientTop.realification.Group ⧸ Δ.map realificationHom → ℂ,
      (∀ g, v (QuotientGroup.mk (F.squareFiltration.realQuotientStepHom I (t := s) le_rfl g)) =
        F.realSquareObservable Γ ε u (QuotientGroup.mk g)) ∧
      LipschitzWith (rationalReconstructionLipschitzBound s (Fintype.card ι) (Fintype.card κ) H A (B ^ 2)) v ∧
      ∀ x, ‖v x‖ ≤ (B : ℝ) ^ 2 := by
  dsimp only
  refine exists_lipschitz_realification_reconstruction b c
    (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1))) (lieQuotientMap_surjective _)
    (F.squareLattice Γ) _ le_rfl l m H hl hm hH hin hout he hc
    (F.realSquareObservable Γ ε u) ?_ A (B ^ 2) hLip ?_
  · intro k hk x
    exact F.realSquareObservable_top_invariant Γ ε u χ hu k
      ((F.squareFiltration.mem_realQuotientStepHom_ker _ le_rfl k).mp hk)
      (QuotientGroup.mk x)
  · simpa only [NNReal.coe_pow] using F.realSquareObservable_norm_le Γ ε u B.coe_nonneg hb

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

theorem exists_bounded_normalized_square_orbit (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → ∀ (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (h : σ → ℤ) (f : D.filtration.realification.PolynomialOrbit w),
      ∃ ε γ : D.RealGroup, γ ∈ D.realLattice ∧
        (∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp ((p + 1 + C) ^ C)) ∧
        ∃ q : D.filtration.realification.squareFiltration.PolynomialOrbit w,
          ∀ x : σ → ℤ,
            D.filtration.realification.squareFstHom
              (D.filtration.realification.squareFiltration.polynomialOrbitEval w x q) =
                ε⁻¹ * D.filtration.realification.polynomialOrbitEval w (fun i => x i + h i) f * γ⁻¹ ∧
            D.filtration.realification.squareSndHom
              (D.filtration.realification.squareFiltration.polynomialOrbitEval w x q) =
                D.filtration.realification.polynomialOrbitEval w x f := by
  obtain ⟨C, hC, hnorm⟩ := exists_bounded_normalized_square s
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ d _ _ _ D p hp hD w hw h f
  obtain ⟨ε, γ, hγ, hε, r, hr, hfst, hsnd⟩ :=
    hnorm D p hp hD w hw (fun i => (h i : ℚ)) f
  let q := NilpotentLieFiltration.polynomialOrbitOfLog r hr
  refine ⟨ε, γ, hγ, hε, q, ?_⟩
  intro x
  constructor
  · rw [mul_assoc]
    apply NilpotentLieBCHGroup.ext
    have hh := congrArg (eval (fun i => (x i : ℚ))) hfst
    rw [eval_map, eval_normalizedShiftLog] at hh
    change (eval (fun i => (x i : ℚ)) r).val.1 = _ at hh
    change (eval (fun i => (x i : ℚ)) r).val.1 =
      lieBCH s (-ε.coord) (lieBCH s (eval (fun i => ((x i + h i : ℤ) : ℚ)) f.log) (-γ.coord))
    simpa only [Int.cast_add] using hh
  · apply NilpotentLieBCHGroup.ext
    have hh := congrArg (eval (fun i => (x i : ℚ))) hsnd
    rw [eval_map] at hh
    exact hh

end Erdos3

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (Γ : Subgroup F.Group)

theorem squareObservable_recovers_product (ε γ a b : F.Group) (hγ : γ ∈ Γ)
    (u : F.Group ⧸ Γ → ℂ) (q : F.squareFiltration.Group)
    (hfst : F.squareFstHom q = ε⁻¹ * a * γ⁻¹) (hsnd : F.squareSndHom q = b) :
    F.squareObservable Γ ε u (QuotientGroup.mk q) =
      u (QuotientGroup.mk a) * star (u (QuotientGroup.mk b)) := by
  rw [F.squareObservable_mk, hfst, hsnd]
  have heq : (QuotientGroup.mk (ε * (ε⁻¹ * a * γ⁻¹)) : F.Group ⧸ Γ) = QuotientGroup.mk a := by
    apply QuotientGroup.eq.mpr
    simpa only [mul_inv_rev, inv_inv, inv_mul_cancel_left, mul_inv_cancel_left,
      mul_assoc, inv_mul_cancel, mul_one] using hγ
  rw [heq]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem exists_bounded_realified_square_orbit (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → ∀ (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (h : σ → ℤ) (f : D.filtration.realification.PolynomialOrbit w),
      ∃ ε γ : D.RealGroup, γ ∈ D.realLattice ∧
        (∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp ((p + 1 + C) ^ C)) ∧
        ∃ q : D.filtration.squareFiltration.realification.PolynomialOrbit w,
          ∀ x : σ → ℤ,
            D.filtration.realSquareFstHom
              (D.filtration.squareFiltration.realification.polynomialOrbitEval w x q) =
                ε⁻¹ * D.filtration.realification.polynomialOrbitEval w (fun i => x i + h i) f * γ⁻¹ ∧
            D.filtration.realSquareSndHom
              (D.filtration.squareFiltration.realification.polynomialOrbitEval w x q) =
                D.filtration.realification.polynomialOrbitEval w x f := by
  obtain ⟨C, hC, hnorm⟩ := exists_bounded_normalized_square_orbit s
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ d _ _ _ D p hp hD w hw h f
  obtain ⟨ε, γ, hγ, hε, q, hq⟩ := hnorm D p hp hD w hw h f
  refine ⟨ε, γ, hγ, hε, D.filtration.realifiedSquareOrbit q, ?_⟩
  intro x
  rw [D.filtration.realifiedSquareOrbit_fst, D.filtration.realifiedSquareOrbit_snd]
  exact hq x

end Erdos3

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (Γ : Subgroup F.Group)

theorem realSquareObservable_recovers_product (ε γ a b : F.realification.Group)
    (hγ : γ ∈ Γ.map realificationHom)
    (u : F.realification.Group ⧸ Γ.map realificationHom → ℂ)
    (q : F.squareFiltration.realification.Group)
    (hfst : F.realSquareFstHom q = ε⁻¹ * a * γ⁻¹) (hsnd : F.realSquareSndHom q = b) :
    F.realSquareObservable Γ ε u (QuotientGroup.mk q) =
      u (QuotientGroup.mk a) * star (u (QuotientGroup.mk b)) := by
  rw [F.realSquareObservable_mk]
  exact F.realification.squareObservable_recovers_product (Γ.map realificationHom)
    ε γ a b hγ u (F.realifiedSquareGroupEquiv q)
    ((F.realifiedSquareGroupEquiv_fst q).trans hfst)
    ((F.realifiedSquareGroupEquiv_snd q).trans hsnd)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SymbolCommonCorrections
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem bracket_mem_subalgebra_sup_layer_succ (U : LieSubalgebra ℚ L)
    {j : ℕ} (hj : 1 ≤ j) {a b : L}
    (ha : a ∈ U.toSubmodule ⊔ F.layer j) (hb : b ∈ U.toSubmodule ⊔ F.layer j) :
    ⁅a, b⁆ ∈ U.toSubmodule ⊔ F.layer (j + 1) := by
  obtain ⟨u, hu, x, hx, rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨v, hv, y, hy, rfl⟩ := Submodule.mem_sup.mp hb
  have hu1 : u ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
  have hv1 : v ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
  have huv : ⁅u, v⁆ ∈ U.toSubmodule ⊔ F.layer (j + 1) :=
    (le_sup_left : U.toSubmodule ≤ U.toSubmodule ⊔ F.layer (j + 1)) (U.lie_mem hu hv)
  have huy : ⁅u, y⁆ ∈ U.toSubmodule ⊔ F.layer (j + 1) := by
    apply (le_sup_right : F.layer (j + 1) ≤ U.toSubmodule ⊔ F.layer (j + 1))
    simpa only [Nat.add_comm 1 j] using F.lie_mem hu1 hy
  have hxv : ⁅x, v⁆ ∈ U.toSubmodule ⊔ F.layer (j + 1) :=
    (le_sup_right : F.layer (j + 1) ≤ U.toSubmodule ⊔ F.layer (j + 1)) (F.lie_mem hx hv1)
  have hxy : ⁅x, y⁆ ∈ U.toSubmodule ⊔ F.layer (j + 1) :=
    (le_sup_right : F.layer (j + 1) ≤ U.toSubmodule ⊔ F.layer (j + 1))
      (F.antitone (by omega : j + 1 ≤ j + j) (F.lie_mem hx hy))
  rw [add_lie, lie_add, lie_add]
  exact Submodule.add_mem _ (Submodule.add_mem _ huv huy) (Submodule.add_mem _ hxv hxy)

theorem bch_triple_remainder_mem_subalgebra_sup_layer (hs : 1 ≤ s)
    (U : LieSubalgebra ℚ L) {j : ℕ} (hj : 1 ≤ j) (a b c : L)
    (ha : a ∈ U.toSubmodule ⊔ F.layer j)
    (hb : b ∈ U.toSubmodule ⊔ F.layer j)
    (hc : c ∈ U.toSubmodule ⊔ F.layer j) :
    lieBCH s (lieBCH s a b) c - (a + b + c) ∈ U.toSubmodule ⊔ F.layer (j + 1) :=
  lieBCH_triple_sub_sum_mem_submodule hs _ _
    (sup_le_sup_left (F.antitone (Nat.le_succ j)) _)
    (fun _ hx _ hy => F.bracket_mem_subalgebra_sup_layer_succ U hj hx hy) a b c ha hb hc

theorem outer_sum_mem_subalgebra_sup_layer (hs : 1 ≤ s)
    (U : LieSubalgebra ℚ L) {j : ℕ} (hj : 1 ≤ j) (a d p p' : L)
    (ha : a ∈ U.toSubmodule ⊔ F.layer j)
    (hd : d ∈ U.toSubmodule ⊔ F.layer j)
    (hp : p ∈ U) (hp' : p' ∈ U)
    (heq : p = lieBCH s (lieBCH s a p') d) :
    a + d ∈ U.toSubmodule ⊔ F.layer (j + 1) := by
  have hrem := F.bch_triple_remainder_mem_subalgebra_sup_layer hs U hj a p' d ha
    ((le_sup_left : U.toSubmodule ≤ U.toSubmodule ⊔ F.layer j) hp') hd
  rw [← heq] at hrem
  have hpW : p ∈ U.toSubmodule ⊔ F.layer (j + 1) :=
    (le_sup_left : U.toSubmodule ≤ U.toSubmodule ⊔ F.layer (j + 1)) hp
  have hp'W : p' ∈ U.toSubmodule ⊔ F.layer (j + 1) :=
    (le_sup_left : U.toSubmodule ≤ U.toSubmodule ⊔ F.layer (j + 1)) hp'
  convert Submodule.sub_mem _ (Submodule.sub_mem _ hpW hp'W) hrem using 1
  abel

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem outer_factors_mem_of_separation (U : LieSubalgebra ℚ L)
    (A D P P' : F.Group) (hP : P.coord ∈ U) (hP' : P'.coord ∈ U)
    (hidentity : P = A * P' * D)
    (hseparate : ∀ j : ℕ, 1 ≤ j → j ≤ s →
      A.coord + D.coord ∈ U.toSubmodule ⊔ F.layer (j + 1) →
      A.coord ∈ U.toSubmodule ⊔ F.layer (j + 1) ∧
        D.coord ∈ U.toSubmodule ⊔ F.layer (j + 1)) :
    A.coord ∈ U ∧ D.coord ∈ U := by
  have hind : ∀ n : ℕ, n ≤ s →
      A.coord ∈ U.toSubmodule ⊔ F.layer (n + 1) ∧
        D.coord ∈ U.toSubmodule ⊔ F.layer (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.zero_add, F.one_eq_top, sup_top_eq]
      exact ⟨Submodule.mem_top, Submodule.mem_top⟩
    | succ n ih =>
      intro hn
      obtain ⟨ha, hd⟩ := ih (by omega)
      apply hseparate (n + 1) (by omega) hn
      apply F.outer_sum_mem_subalgebra_sup_layer (by omega) U (by omega)
        A.coord D.coord P.coord P'.coord ha hd hP hP'
      exact congrArg NilpotentLieBCHGroup.coord hidentity
  change A.coord ∈ U.toSubmodule ∧ D.coord ∈ U.toSubmodule
  simpa only [F.terminal, sup_bot_eq] using hind s le_rfl

theorem comparison_middle_identity (E P R E' P' R' : F.Group)
    (h : E * P * R = E' * P' * R') :
    P = (E⁻¹ * E') * P' * (R' * R⁻¹) := by
  have heq := congrArg (fun x : F.Group => E⁻¹ * x * R⁻¹) h
  simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using heq

theorem compatible_factors_mem_of_separation (U : LieSubalgebra ℚ L)
    (E P R E' P' R' : F.Group) (hP : P.coord ∈ U) (hP' : P'.coord ∈ U)
    (h : E * P * R = E' * P' * R')
    (hseparate : ∀ j : ℕ, 1 ≤ j → j ≤ s →
      (E⁻¹ * E').coord + (R' * R⁻¹).coord ∈ U.toSubmodule ⊔ F.layer (j + 1) →
      (E⁻¹ * E').coord ∈ U.toSubmodule ⊔ F.layer (j + 1) ∧
        (R' * R⁻¹).coord ∈ U.toSubmodule ⊔ F.layer (j + 1)) :
    (E⁻¹ * E').coord ∈ U ∧ (R' * R⁻¹).coord ∈ U :=
  F.outer_factors_mem_of_separation U (E⁻¹ * E') (R' * R⁻¹) P P' hP hP'
    (F.comparison_middle_identity E P R E' P' R' h) hseparate

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem outer_sum_mem_of_identity_mod_layer (hs : 1 ≤ s)
    (U : LieSubalgebra ℚ L) {j k : ℕ} (hj : 1 ≤ j) (hjk : j + 1 ≤ k)
    (a d p p' : L) (ha : a ∈ U.toSubmodule ⊔ F.layer j) (hd : d ∈ U.toSubmodule ⊔ F.layer j)
    (hp : p ∈ U.toSubmodule ⊔ F.layer k) (hp' : p' ∈ U.toSubmodule ⊔ F.layer k)
    (heq : p - lieBCH s (lieBCH s a p') d ∈ F.layer k) :
    a + d ∈ U.toSubmodule ⊔ F.layer (j + 1) := by
  have hkw : U.toSubmodule ⊔ F.layer k ≤ U.toSubmodule ⊔ F.layer (j + 1) :=
    sup_le_sup_left (F.antitone hjk) _
  have hwj : U.toSubmodule ⊔ F.layer (j + 1) ≤ U.toSubmodule ⊔ F.layer j :=
    sup_le_sup_left (F.antitone (Nat.le_succ j)) _
  have hrem := F.bch_triple_remainder_mem_subalgebra_sup_layer hs U hj a p' d ha (hwj (hkw hp')) hd
  have herr : p - lieBCH s (lieBCH s a p') d ∈ U.toSubmodule ⊔ F.layer (j + 1) :=
    Submodule.mem_sup_right (F.antitone hjk heq)
  convert Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (hkw hp) (hkw hp')) herr) hrem using 1
  abel

theorem outer_factors_mem_mod_layer_of_separation (U : LieSubalgebra ℚ L)
    (k : ℕ) (hk : k ≤ s + 1) (A D P P' : F.Group)
    (hP : P.coord ∈ U.toSubmodule ⊔ F.layer k) (hP' : P'.coord ∈ U.toSubmodule ⊔ F.layer k)
    (hidentity : NilpotentLieBCHGroup.quotientHom (F.layerIdeal k) P =
      NilpotentLieBCHGroup.quotientHom (F.layerIdeal k) (A * P' * D))
    (hseparate : ∀ j : ℕ, 1 ≤ j → j < k →
      A.coord + D.coord ∈ U.toSubmodule ⊔ F.layer (j + 1) →
      A.coord ∈ U.toSubmodule ⊔ F.layer (j + 1) ∧ D.coord ∈ U.toSubmodule ⊔ F.layer (j + 1)) :
    A.coord ∈ U.toSubmodule ⊔ F.layer k ∧ D.coord ∈ U.toSubmodule ⊔ F.layer k := by
  cases k with
  | zero =>
    have hall (x : L) : x ∈ F.layer 0 := F.antitone (Nat.zero_le 1) (by rw [F.one_eq_top]; trivial)
    exact ⟨Submodule.mem_sup_right (hall _), Submodule.mem_sup_right (hall _)⟩
  | succ k =>
    have herr : P.coord - lieBCH s (lieBCH s A.coord P'.coord) D.coord ∈ F.layer (k + 1) := by
      apply (lieQuotientMap_eq_zero (F.layerIdeal (k + 1)) _).mp
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg NilpotentLieBCHGroup.coord hidentity)
    have hind : ∀ n : ℕ, n ≤ k →
        A.coord ∈ U.toSubmodule ⊔ F.layer (n + 1) ∧ D.coord ∈ U.toSubmodule ⊔ F.layer (n + 1) := by
      intro n
      induction n with
      | zero =>
        intro _
        rw [Nat.zero_add, F.one_eq_top, sup_top_eq]
        exact ⟨Submodule.mem_top, Submodule.mem_top⟩
      | succ n ih =>
        intro hn
        obtain ⟨ha, hd⟩ := ih (by omega)
        apply hseparate (n + 1) (by omega) (by omega)
        exact F.outer_sum_mem_of_identity_mod_layer (by omega) U (by omega) (by omega)
          A.coord D.coord P.coord P'.coord ha hd hP hP' herr
    exact hind k le_rfl

theorem compatible_factors_mem_mod_layer_of_separation (U : LieSubalgebra ℚ L)
    (k : ℕ) (hk : k ≤ s + 1) (E P R E' P' R' : F.Group)
    (hP : P.coord ∈ U.toSubmodule ⊔ F.layer k) (hP' : P'.coord ∈ U.toSubmodule ⊔ F.layer k)
    (hidentity : NilpotentLieBCHGroup.quotientHom (F.layerIdeal k) (E * P * R) =
      NilpotentLieBCHGroup.quotientHom (F.layerIdeal k) (E' * P' * R'))
    (hseparate : ∀ j : ℕ, 1 ≤ j → j < k →
      (E⁻¹ * E').coord + (R' * R⁻¹).coord ∈ U.toSubmodule ⊔ F.layer (j + 1) →
      (E⁻¹ * E').coord ∈ U.toSubmodule ⊔ F.layer (j + 1) ∧
        (R' * R⁻¹).coord ∈ U.toSubmodule ⊔ F.layer (j + 1)) :
    (E⁻¹ * E').coord ∈ U.toSubmodule ⊔ F.layer k ∧ (R' * R⁻¹).coord ∈ U.toSubmodule ⊔ F.layer k := by
  let q := NilpotentLieBCHGroup.quotientHom (hnil := F.lowerCentralSeries_eq_bot) (F.layerIdeal k)
  change q (E * P * R) = q (E' * P' * R') at hidentity
  have hmiddle : q P = q ((E⁻¹ * E') * P' * (R' * R⁻¹)) := by
    have h := congrArg (fun x => (q E)⁻¹ * x * (q R)⁻¹) hidentity
    simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using h
  exact F.outer_factors_mem_mod_layer_of_separation U k hk (E⁻¹ * E') (R' * R⁻¹) P P' hP hP' hmiddle hseparate

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

theorem controlled_outer_factors_mem (F : NilpotentLieFiltration L s)
    (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (U : LieSubalgebra ℚ L) (v : κ → L)
    (hspan : Submodule.span ℚ (Set.range v) = U.toSubmodule)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hv : ∀ z i, RationalHeightLE (e.repr (v z) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : (l : ℝ) ≤ Real.exp p)
    (A D P P' : F.realification.Group)
    (hP : P.coord ∈ realificationLieSubalgebra U)
    (hP' : P'.coord ∈ realificationLieSubalgebra U)
    (hidentity : P = A * P' * D)
    (ha : ‖(e.baseChange ℝ).equivFun A.coord‖ ≤ Real.exp (2 * p) / Real.exp (separationBudget (2 * p)))
    (hd : (e.baseChange ℝ).equivFun D.coord ∈ realDenominatorGrid l) :
    A.coord ∈ realificationLieSubalgebra U ∧ D.coord ∈ realificationLieSubalgebra U := by
  let W := realLieSubalgebraOverRat (realificationLieSubalgebra U)
  change A.coord ∈ W ∧ D.coord ∈ W
  apply F.realification.outer_factors_mem_of_separation W A D P P' hP hP' hidentity
  intro j _ _ hsum
  let M : Matrix ι (κ ⊕ ι) ℚ := fun i z => e.repr (subalgebraLayerFamily e v ω (j + 1) z) i
  have hM : ∀ i z, RationalHeightLE (M i z) H :=
    fun i z => subalgebraLayerFamily_height e v ω (j + 1) hH hv z i
  have hcols : (Fintype.card (κ ⊕ ι) : ℝ) ≤ 2 * p := by
    simp only [Fintype.card_sum, Nat.cast_add]
    linarith
  have hsum' : (e.baseChange ℝ).equivFun A.coord + (e.baseChange ℝ).equivFun D.coord ∈
      Submodule.span ℝ (Set.range (fun z i => (M i z : ℝ))) := by
    rw [← map_add]
    exact (F.real_subalgebra_layer_mem_iff_coordinates e ω hlayers U v hspan (j + 1) _).mp hsum
  obtain ⟨ha', hd'⟩ := controlled_small_vector_separation M hH hl hM (by linarith)
    (hι.trans (by linarith)) hcols
    (hHp.trans (Real.exp_le_exp.mpr (by linarith)))
    (hlp.trans (Real.exp_le_exp.mpr (by linarith))) _ _ ha hd hsum'
  exact ⟨(F.real_subalgebra_layer_mem_iff_coordinates e ω hlayers U v hspan (j + 1) _).mpr ha',
    (F.real_subalgebra_layer_mem_iff_coordinates e ω hlayers U v hspan (j + 1) _).mpr hd'⟩

theorem controlled_compatible_factors_mem (F : NilpotentLieFiltration L s)
    (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (U : LieSubalgebra ℚ L) (v : κ → L)
    (hspan : Submodule.span ℚ (Set.range v) = U.toSubmodule)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hv : ∀ z i, RationalHeightLE (e.repr (v z) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : (l : ℝ) ≤ Real.exp p)
    (E P R E' P' R' : F.realification.Group)
    (hP : P.coord ∈ realificationLieSubalgebra U)
    (hP' : P'.coord ∈ realificationLieSubalgebra U)
    (hidentity : E * P * R = E' * P' * R')
    (ha : ‖(e.baseChange ℝ).equivFun (E⁻¹ * E').coord‖ ≤
      Real.exp (2 * p) / Real.exp (separationBudget (2 * p)))
    (hd : (e.baseChange ℝ).equivFun (R' * R⁻¹).coord ∈ realDenominatorGrid l) :
    (E⁻¹ * E').coord ∈ realificationLieSubalgebra U ∧
      (R' * R⁻¹).coord ∈ realificationLieSubalgebra U :=
  F.controlled_outer_factors_mem e ω hlayers U v hspan hH hl hv hp hι hκ hHp hlp
    (E⁻¹ * E') (R' * R⁻¹) P P' hP hP'
    (F.realification.comparison_middle_identity E P R E' P' R' hidentity) ha hd

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

theorem controlled_separation_at_layer (F : NilpotentLieFiltration L s)
    (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (U : LieSubalgebra ℚ L) (v : κ → L)
    (hspan : Submodule.span ℚ (Set.range v) = U.toSubmodule)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hv : ∀ z i, RationalHeightLE (e.repr (v z) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : (l : ℝ) ≤ Real.exp p) (j : ℕ) (x y : ℝ ⊗[ℚ] L)
    (hx : ‖(e.baseChange ℝ).equivFun x‖ ≤ Real.exp (2 * p) / Real.exp (separationBudget (2 * p)))
    (hy : (e.baseChange ℝ).equivFun y ∈ realDenominatorGrid l)
    (hsum : x + y ∈ (realLieSubalgebraOverRat (realificationLieSubalgebra U)).toSubmodule ⊔ F.realification.layer j) :
    x ∈ (realLieSubalgebraOverRat (realificationLieSubalgebra U)).toSubmodule ⊔ F.realification.layer j ∧
      y ∈ (realLieSubalgebraOverRat (realificationLieSubalgebra U)).toSubmodule ⊔ F.realification.layer j := by
  let M : Matrix ι (κ ⊕ ι) ℚ := fun i z => e.repr (subalgebraLayerFamily e v ω j z) i
  have hM : ∀ i z, RationalHeightLE (M i z) H :=
    fun i z => subalgebraLayerFamily_height e v ω j hH hv z i
  have hcols : (Fintype.card (κ ⊕ ι) : ℝ) ≤ 2 * p := by
    simp only [Fintype.card_sum, Nat.cast_add]
    linarith
  have hsum' : (e.baseChange ℝ).equivFun x + (e.baseChange ℝ).equivFun y ∈
      Submodule.span ℝ (Set.range (fun z i => (M i z : ℝ))) := by
    rw [← map_add]
    exact (F.real_subalgebra_layer_mem_iff_coordinates e ω hlayers U v hspan j _).mp hsum
  obtain ⟨hx', hy'⟩ := controlled_small_vector_separation M hH hl hM (by linarith)
    (hι.trans (by linarith)) hcols (hHp.trans (Real.exp_le_exp.mpr (by linarith)))
    (hlp.trans (Real.exp_le_exp.mpr (by linarith))) _ _ hx hy hsum'
  exact ⟨(F.real_subalgebra_layer_mem_iff_coordinates e ω hlayers U v hspan j _).mpr hx',
    (F.real_subalgebra_layer_mem_iff_coordinates e ω hlayers U v hspan j _).mpr hy'⟩

theorem controlled_compatible_factors_mod_layer (F : NilpotentLieFiltration L s)
    (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (U : LieSubalgebra ℚ L) (v : κ → L)
    (hspan : Submodule.span ℚ (Set.range v) = U.toSubmodule)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hv : ∀ z i, RationalHeightLE (e.repr (v z) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : (l : ℝ) ≤ Real.exp p) (k : ℕ) (hk : k ≤ s + 1)
    (E P R E' P' R' : F.realification.Group)
    (hP : P.coord ∈ (realLieSubalgebraOverRat (realificationLieSubalgebra U)).toSubmodule ⊔ F.realification.layer k)
    (hP' : P'.coord ∈ (realLieSubalgebraOverRat (realificationLieSubalgebra U)).toSubmodule ⊔ F.realification.layer k)
    (hidentity : NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) (E * P * R) =
      NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) (E' * P' * R'))
    (ha : ‖(e.baseChange ℝ).equivFun (E⁻¹ * E').coord‖ ≤
      Real.exp (2 * p) / Real.exp (separationBudget (2 * p)))
    (hd : (e.baseChange ℝ).equivFun (R' * R⁻¹).coord ∈ realDenominatorGrid l) :
    (E⁻¹ * E').coord ∈ (realLieSubalgebraOverRat (realificationLieSubalgebra U)).toSubmodule ⊔ F.realification.layer k ∧
      (R' * R⁻¹).coord ∈ (realLieSubalgebraOverRat (realificationLieSubalgebra U)).toSubmodule ⊔ F.realification.layer k := by
  apply F.realification.compatible_factors_mem_mod_layer_of_separation
    (realLieSubalgebraOverRat (realificationLieSubalgebra U)) k hk E P R E' P' R' hP hP' hidentity
  intro j _ _ hsum
  exact F.controlled_separation_at_layer e ω hlayers U v hspan hH hl hv hp hι hκ hHp hlp (j + 1)
    (E⁻¹ * E').coord (R' * R⁻¹).coord ha hd hsum

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_controlled_symbol_comparison (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (U : LieSubalgebra ℚ (F.PolynomialSymbol w)) (v : κ → F.PolynomialSymbol w),
      Submodule.span ℚ (Set.range v) = U.toSubmodule →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      (∀ i z, RationalHeightLE ((F.polynomialSymbolBasis b ω hlayers w).repr (v i) z) H) →
      ∀ T : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ T i) →
      ∀ E P R E' P' R' : F.RealPolynomialSymbolGroup w,
      P.coord ∈ realificationLieSubalgebra U → P'.coord ∈ realificationLieSubalgebra U →
      E * P * R = E' * P' * R' →
      F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) E →
      F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) E' →
      F.SymbolRationalGrid b ω hlayers w l R → F.SymbolRationalGrid b ω hlayers w l R' →
      (E⁻¹ * E').coord ∈ realificationLieSubalgebra U ∧
        (R' * R⁻¹).coord ∈ realificationLieSubalgebra U := by
  obtain ⟨cs, _, hslow⟩ := exists_symbol_slow_product_bound s a 2
  obtain ⟨cr, _, hrat⟩ := exists_symbol_rational_product_bound s 2
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2) +
    (Polynomial.X + Polynomial.C cs) ^ cs + (Polynomial.X + Polynomial.C cr) ^ cr + Polynomial.X + 2
  let B : Polynomial ℕ := (2 * Q + 2) ^ 48 + (2 * Q + 2) ^ 24 + 2 * Q + 1
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget B
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F b ω hlayers w hw U v hspan H l p hH hl hp hι hσ hκ hHp hlp hb hv
    T hT E P R E' P' R' hP hP' heq hE hE' hR hR'
  let : Fintype (SymbolBasisIndex w ω) :=
    symbolBasisIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hlayers)
  let q : ℝ := (p + (s + 2)) ^ (s + 2) + (p + cs) ^ cs + (p + cr) ^ cr + p + 2
  have hd0 : 0 ≤ (p + (s + 2)) ^ (s + 2) := by positivity
  have hs0 : 0 ≤ (p + cs) ^ cs := by positivity
  have hr0 : 0 ≤ (p + cr) ^ cr := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hsq : (p + cs) ^ cs ≤ q := by dsimp [q]; linarith
  have hrq : (p + cr) ^ cr ≤ q := by dsimp [q]; linarith
  have hdim : (Fintype.card (SymbolBasisIndex w ω) : ℝ) ≤ q :=
    ((Nat.cast_le.mpr (symbolBasisIndex_card_le w ω s hw
      (F.adaptedBasis_weight_le_step b ω hlayers))).trans
        (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ)).trans
          (by dsimp [q]; linarith)
  have hcutoff : separationBudget (2 * q) ≤ (p + C) ^ C := by
    simpa [B, Q, q, separationBudget, Polynomial.eval₂_pow] using hbound p hp
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hAslow : F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + cs) ^ cs)) (E⁻¹ * E') := by
    have hinputs : ∀ g ∈ [E⁻¹, E'], F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) g := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact (F.symbolSlowBound_inv_iff b ω hlayers w T _ E).mpr hE
      · exact hE'
    simpa only [List.prod_cons, List.prod_nil, mul_one] using
      hslow F b ω hlayers w hw H p hH hp hι hσ hHp hb T hTpos [E⁻¹, E'] (by simp) hinputs
  obtain ⟨m, hm, hmp, _, hproducts⟩ := hrat F b ω hlayers w hw H p hH hp hι hσ hHp hb l hl hlp
  have hDgrid : F.SymbolRationalGrid b ω hlayers w m (R' * R⁻¹) := by
    have hinputs : ∀ g ∈ [R', R⁻¹], F.SymbolRationalGrid b ω hlayers w l g := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact hR'
      · exact F.symbolRationalGrid_inv b ω hlayers w l hR
    simpa only [List.prod_cons, List.prod_nil, mul_one] using hproducts [R', R⁻¹] (by simp) hinputs
  have hAnorm : ‖((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).equivFun (E⁻¹ * E').coord‖ ≤
      Real.exp (2 * q) / Real.exp (separationBudget (2 * q)) := by
    have hnorm := F.symbolSlowBound_log_norm b ω hlayers w T
      (Real.one_le_exp (separationBudget_nonneg (by positivity : 0 ≤ 2 * q)))
      (fun i => (Real.exp_le_exp.mpr hcutoff).trans (hT i)) (Real.exp_nonneg _) (E⁻¹ * E') hAslow
    exact hnorm.trans (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (hsq.trans (by linarith))) (Real.exp_nonneg _))
  exact (F.polynomialSymbolFiltration w).controlled_compatible_factors_mem
    (F.polynomialSymbolBasis b ω hlayers w) (fun z => ω z.val.2)
    (F.polynomialSymbolFiltration_layer b ω hlayers w) U v hspan hH hm hv hq hdim (hκ.trans hpq)
    (hHp.trans (Real.exp_le_exp.mpr hpq)) (hmp.trans (Real.exp_le_exp.mpr hrq))
    E P R E' P' R' hP hP' heq hAnorm hDgrid

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem realSymbolGradeQuotient_mem_iff {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (w : σ → ℕ)
    (U : LieSubalgebra ℚ (F.PolynomialSymbol w)) (k : ℕ) (g : F.RealPolynomialSymbolGroup w) :
    F.realSymbolGradeQuotientHom w k g ∈
        (NilpotentLieBCHGroup.realificationSubgroup
          (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) U).map (F.realSymbolGradeQuotientHom w k) ↔
      g.coord ∈ (realLieSubalgebraOverRat (realificationLieSubalgebra U)).toSubmodule ⊔
        (F.polynomialSymbolFiltration w).realification.layer k :=
  NilpotentLieBCHGroup.quotient_mem_map_subgroup_iff
    ((F.polynomialSymbolFiltration w).realification.layerIdeal k)
    (realLieSubalgebraOverRat (realificationLieSubalgebra U)) g

theorem exists_controlled_symbol_comparison_mod_layer (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (U : LieSubalgebra ℚ (F.PolynomialSymbol w)) (v : κ → F.PolynomialSymbol w),
      Submodule.span ℚ (Set.range v) = U.toSubmodule →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      (∀ i z, RationalHeightLE ((F.polynomialSymbolBasis b ω hlayers w).repr (v i) z) H) →
      ∀ T : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ T i) →
      ∀ k : ℕ, k ≤ s + 1 → ∀ E P R E' P' R' : F.RealPolynomialSymbolGroup w,
      F.realSymbolGradeQuotientHom w k P ∈
        (NilpotentLieBCHGroup.realificationSubgroup (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) U).map
          (F.realSymbolGradeQuotientHom w k) →
      F.realSymbolGradeQuotientHom w k P' ∈
        (NilpotentLieBCHGroup.realificationSubgroup (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) U).map
          (F.realSymbolGradeQuotientHom w k) →
      F.realSymbolGradeQuotientHom w k (E * P * R) = F.realSymbolGradeQuotientHom w k (E' * P' * R') →
      F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) E →
      F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) E' →
      F.SymbolRationalGrid b ω hlayers w l R → F.SymbolRationalGrid b ω hlayers w l R' →
      F.realSymbolGradeQuotientHom w k (E⁻¹ * E') ∈
        (NilpotentLieBCHGroup.realificationSubgroup (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) U).map
          (F.realSymbolGradeQuotientHom w k) ∧
      F.realSymbolGradeQuotientHom w k (R' * R⁻¹) ∈
        (NilpotentLieBCHGroup.realificationSubgroup (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) U).map
          (F.realSymbolGradeQuotientHom w k) := by
  obtain ⟨cs, _, hslow⟩ := exists_symbol_slow_product_bound s a 2
  obtain ⟨cr, _, hrat⟩ := exists_symbol_rational_product_bound s 2
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2) +
    (Polynomial.X + Polynomial.C cs) ^ cs + (Polynomial.X + Polynomial.C cr) ^ cr + Polynomial.X + 2
  let B : Polynomial ℕ := (2 * Q + 2) ^ 48 + (2 * Q + 2) ^ 24 + 2 * Q + 1
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget B
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F b ω hlayers w hw U v hspan H l p hH hl hp hι hσ hκ hHp hlp hb hv
    T hT k hk E P R E' P' R' hP hP' heq hE hE' hR hR'
  let : Fintype (SymbolBasisIndex w ω) :=
    symbolBasisIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hlayers)
  let q : ℝ := (p + (s + 2)) ^ (s + 2) + (p + cs) ^ cs + (p + cr) ^ cr + p + 2
  have hd0 : 0 ≤ (p + (s + 2)) ^ (s + 2) := by positivity
  have hs0 : 0 ≤ (p + cs) ^ cs := by positivity
  have hr0 : 0 ≤ (p + cr) ^ cr := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hsq : (p + cs) ^ cs ≤ q := by dsimp [q]; linarith
  have hrq : (p + cr) ^ cr ≤ q := by dsimp [q]; linarith
  have hdim : (Fintype.card (SymbolBasisIndex w ω) : ℝ) ≤ q :=
    ((Nat.cast_le.mpr (symbolBasisIndex_card_le w ω s hw
      (F.adaptedBasis_weight_le_step b ω hlayers))).trans
        (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ)).trans
          (by dsimp [q]; linarith)
  have hcutoff : separationBudget (2 * q) ≤ (p + C) ^ C := by
    simpa [B, Q, q, separationBudget, Polynomial.eval₂_pow] using hbound p hp
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hAslow : F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + cs) ^ cs)) (E⁻¹ * E') := by
    have hinputs : ∀ g ∈ [E⁻¹, E'], F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) g := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact (F.symbolSlowBound_inv_iff b ω hlayers w T _ E).mpr hE
      · exact hE'
    simpa only [List.prod_cons, List.prod_nil, mul_one] using
      hslow F b ω hlayers w hw H p hH hp hι hσ hHp hb T hTpos [E⁻¹, E'] (by simp) hinputs
  obtain ⟨m, hm, hmp, _, hproducts⟩ := hrat F b ω hlayers w hw H p hH hp hι hσ hHp hb l hl hlp
  have hDgrid : F.SymbolRationalGrid b ω hlayers w m (R' * R⁻¹) := by
    have hinputs : ∀ g ∈ [R', R⁻¹], F.SymbolRationalGrid b ω hlayers w l g := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact hR'
      · exact F.symbolRationalGrid_inv b ω hlayers w l hR
    simpa only [List.prod_cons, List.prod_nil, mul_one] using hproducts [R', R⁻¹] (by simp) hinputs
  have hAnorm : ‖((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).equivFun (E⁻¹ * E').coord‖ ≤
      Real.exp (2 * q) / Real.exp (separationBudget (2 * q)) := by
    have hnorm := F.symbolSlowBound_log_norm b ω hlayers w T
      (Real.one_le_exp (separationBudget_nonneg (by positivity : 0 ≤ 2 * q)))
      (fun i => (Real.exp_le_exp.mpr hcutoff).trans (hT i)) (Real.exp_nonneg _) (E⁻¹ * E') hAslow
    exact hnorm.trans (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (hsq.trans (by linarith))) (Real.exp_nonneg _))
  have hresult := (F.polynomialSymbolFiltration w).controlled_compatible_factors_mod_layer
    (F.polynomialSymbolBasis b ω hlayers w) (fun z => ω z.val.2)
    (F.polynomialSymbolFiltration_layer b ω hlayers w) U v hspan hH hm hv hq hdim (hκ.trans hpq)
    (hHp.trans (Real.exp_le_exp.mpr hpq)) (hmp.trans (Real.exp_le_exp.mpr hrq)) k hk
    E P R E' P' R' ((F.realSymbolGradeQuotient_mem_iff w U k P).mp hP)
      ((F.realSymbolGradeQuotient_mem_iff w U k P').mp hP') heq hAnorm hDgrid
  exact ⟨(F.realSymbolGradeQuotient_mem_iff w U k _).mpr hresult.1,
    (F.realSymbolGradeQuotient_mem_iff w U k _).mpr hresult.2⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_bounded_symbol_comparison (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (U : LieSubalgebra ℚ (F.PolynomialSymbol w)) (v : κ → F.PolynomialSymbol w),
      Submodule.span ℚ (Set.range v) = U.toSubmodule →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      (∀ i z, RationalHeightLE ((F.polynomialSymbolBasis b ω hF w).repr (v i) z) H) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ T : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ T i) →
        ∀ E₀ P₀ R₀ E P R : F.RealPolynomialSymbolGroup w,
          P₀.coord ∈ realificationLieSubalgebra U → P.coord ∈ realificationLieSubalgebra U →
          E₀ * P₀ * R₀ = E * P * R →
          F.SymbolSlowBound b ω hF w T (Real.exp ((p + 2) ^ a)) E₀ →
          F.SymbolSlowBound b ω hF w T (Real.exp ((p + 2) ^ a)) E →
          F.SymbolRationalGrid b ω hF w l R₀ → F.SymbolRationalGrid b ω hF w l R →
          (E₀⁻¹ * E).coord ∈ realificationLieSubalgebra U ∧
          (R * R₀⁻¹).coord ∈ realificationLieSubalgebra U ∧
          F.SymbolSlowBound b ω hF w T (Real.exp ((p + C) ^ C)) (E₀⁻¹ * E) ∧
          F.SymbolRationalGrid b ω hF w m (R * R₀⁻¹) := by
  have hcompExists := exists_controlled_symbol_comparison s a
  obtain ⟨cc, _, hcomp⟩ := hcompExists
  have hslowExists := exists_symbol_slow_product_bound s a 2
  obtain ⟨cs, _, hslow⟩ := hslowExists
  have hratExists := exists_symbol_rational_product_bound s 2
  obtain ⟨cr, _, hrat⟩ := hratExists
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C cc) ^ cc +
    (Polynomial.X + Polynomial.C cs) ^ cs + (Polynomial.X + Polynomial.C cr) ^ cr
  have hboundExists := exists_natPolynomial_eval_budget B
  obtain ⟨C, hC, hbound⟩ := hboundExists
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F b ω hF w hw U v hspan H l p hH hl hp hι hσ hκ hHp hlp hb hv
  have hsum : (p + cc) ^ cc + (p + cs) ^ cs + (p + cr) ^ cr ≤ (p + C) ^ C := by
    simpa [B, Polynomial.eval₂_pow] using hbound p hp
  have hc0 : 0 ≤ (p + cc) ^ cc := by positivity
  have hs0 : 0 ≤ (p + cs) ^ cs := by positivity
  have hr0 : 0 ≤ (p + cr) ^ cr := by positivity
  have hcb : (p + cc) ^ cc ≤ (p + C) ^ C := by linarith
  have hsb : (p + cs) ^ cs ≤ (p + C) ^ C := by linarith
  have hrb : (p + cr) ^ cr ≤ (p + C) ^ C := by linarith
  have hproductsExists := hrat F b ω hF w hw H p hH hp hι hσ hHp hb l hl hlp
  obtain ⟨m, hm, hmp, hlm, hproducts⟩ := hproductsExists
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hrb), hlm, ?_⟩
  intro T hT E₀ P₀ R₀ E P R hP₀ hP heq hE₀ hE hR₀ hR
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hmem := hcomp F b ω hF w hw U v hspan H l p hH hl hp hι hσ hκ hHp hlp hb hv
    T (fun i => (Real.exp_le_exp.mpr hcb).trans (hT i)) E₀ P₀ R₀ E P R
    hP₀ hP heq hE₀ hE hR₀ hR
  refine ⟨hmem.1, hmem.2, ?_, ?_⟩
  · have hinputs : ∀ x ∈ [E₀⁻¹, E], F.SymbolSlowBound b ω hF w T (Real.exp ((p + 2) ^ a)) x := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (F.symbolSlowBound_inv_iff b ω hF w T _ E₀).mpr hE₀
      · exact hE
    have hpair : F.SymbolSlowBound b ω hF w T (Real.exp ((p + cs) ^ cs)) (E₀⁻¹ * E) := by
      simpa only [List.prod_cons, List.prod_nil, mul_one] using
        hslow F b ω hF w hw H p hH hp hι hσ hHp hb T hTpos [E₀⁻¹, E] (by simp) hinputs
    exact F.symbolSlowBound_mono b ω hF w T hTpos (Real.exp_le_exp.mpr hsb) _ hpair
  · have hinputs : ∀ x ∈ [R, R₀⁻¹], F.SymbolRationalGrid b ω hF w l x := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hR
      · exact F.symbolRationalGrid_inv b ω hF w l hR₀
    simpa only [List.prod_cons, List.prod_nil, mul_one] using
      hproducts [R, R₀⁻¹] (by simp) hinputs

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem symbol_current_grade_residual_mem
    {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (U : LieSubalgebra ℚ (F.PolynomialSymbol w))
    (hU : BasisGradedSubmodule (F.polynomialSymbolBasis b ω hlayers w)
      (fun z => ω z.val.2) U.toSubmodule)
    (k : ℕ) (E P R E₀ R₀ : F.RealPolynomialSymbolGroup w)
    (hP : P.coord ∈ realificationLieSubalgebra U)
    (hE : F.realSymbolGradeQuotientHom w k E₀ = F.realSymbolGradeQuotientHom w k E)
    (hR : F.realSymbolGradeQuotientHom w k R = F.realSymbolGradeQuotientHom w k R₀) :
    let π := basisGradeProjection ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ)
      (fun z => ω z.val.2) k
    π (E₀⁻¹ * (E * P * R) * R₀⁻¹).coord - π (E₀⁻¹ * E).coord - π (R * R₀⁻¹).coord ∈
      realificationLieSubalgebra U := by
  exact (F.polynomialSymbolFiltration w).realGradeProjection_normalized_residual_mem
    (F.polynomialSymbolBasis b ω hlayers w) (fun z => ω z.val.2)
    (F.polynomialSymbolFiltration_layer b ω hlayers w)
    (realificationLieSubalgebra U).toSubmodule
    (hU.baseChange (F.polynomialSymbolBasis b ω hlayers w) (fun z => ω z.val.2) U.toSubmodule)
    k E P R E₀ R₀ hP hE hR

theorem exists_controlled_symbol_grade_step (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ T : σ → ℝ, (∀ i, 0 < T i) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ {η : Type*} (U : η → LieSubalgebra ℚ (F.PolynomialSymbol w)),
        (∀ i, BasisGradedSubmodule (F.polynomialSymbolBasis b ω hlayers w)
          (fun z => ω z.val.2) (U i).toSubmodule) →
        ∀ (k : ℕ) (X E R A D : F.RealPolynomialSymbolGroup w),
        (∀ i, F.realSymbolGradeQuotientHom w k (E⁻¹ * X * R⁻¹) ∈
          (NilpotentLieBCHGroup.realificationSubgroup
            (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) (U i)).map
            (F.realSymbolGradeQuotientHom w k)) →
        A.coord ∈ (F.polynomialSymbolFiltration w).realification.layer k →
        D.coord ∈ (F.polynomialSymbolFiltration w).realification.layer k →
        (let π := basisGradeProjection ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ)
          (fun z => ω z.val.2) k
         ∀ i, π (E⁻¹ * X * R⁻¹).coord - π A.coord - π D.coord ∈ realificationLieSubalgebra (U i)) →
        F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) E →
        F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) A →
        F.SymbolRationalGrid b ω hlayers w l R → F.SymbolRationalGrid b ω hlayers w l D →
        (E * A) * (A⁻¹ * (E⁻¹ * X * R⁻¹) * D⁻¹) * (D * R) = X ∧
          F.realSymbolGradeQuotientHom w k (E * A) = F.realSymbolGradeQuotientHom w k E ∧
          F.realSymbolGradeQuotientHom w k (D * R) = F.realSymbolGradeQuotientHom w k R ∧
          (∀ i, F.realSymbolGradeQuotientHom w (k + 1) (A⁻¹ * (E⁻¹ * X * R⁻¹) * D⁻¹) ∈
            (NilpotentLieBCHGroup.realificationSubgroup
              (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) (U i)).map
              (F.realSymbolGradeQuotientHom w (k + 1))) ∧
          F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + C) ^ C)) (E * A) ∧
          F.SymbolRationalGrid b ω hlayers w m (D * R) := by
  obtain ⟨cs, hcs, hslow⟩ := exists_symbol_slow_product_bound s a 2
  obtain ⟨cr, hcr, hrat⟩ := exists_symbol_rational_product_bound s 2
  refine ⟨max cs cr, hcs.trans (le_max_left _ _), ?_⟩
  intro σ ι L _ _ _ _ F b ω hlayers w hw H l p hH hl hp hι hσ hHp hlp hb T hT
  have hs : (p + cs) ^ cs ≤ (p + (max cs cr : ℕ)) ^ max cs cr :=
    shifted_power_self_mono hp (by omega) (le_max_left _ _)
  have hr : (p + cr) ^ cr ≤ (p + (max cs cr : ℕ)) ^ max cs cr :=
    shifted_power_self_mono hp (by omega) (le_max_right _ _)
  obtain ⟨m, hm, hmp, hlm, hproducts⟩ := hrat F b ω hlayers w hw H p hH hp hι hσ hHp hb l hl hlp
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hr), hlm, ?_⟩
  intro η U hU k X E R A D hY hA hD hgrade hEslow hAslow hRgrid hDgrid
  let G := F.polynomialSymbolFiltration w
  let B := F.polynomialSymbolBasis b ω hlayers w
  have hUr : ∀ i, BasisGradedSubmodule (B.baseChange ℝ) (fun z => ω z.val.2)
      (realificationLieSubalgebra (U i)).toSubmodule :=
    fun i => (hU i).baseChange B (fun z => ω z.val.2) (U i).toSubmodule
  have hYr : ∀ i, (E⁻¹ * X * R⁻¹).coord ∈
      (realificationLieSubalgebra (U i)).toSubmodule ⊔ (G.realLayer k).toSubmodule :=
    fun i => (G.real_quotient_mem_subgroup_iff (realificationLieSubalgebra (U i)) k _).mp (hY i)
  obtain ⟨hprod, hEq, hRq, hnext⟩ := G.simultaneous_real_grade_correction B (fun z => ω z.val.2)
    (F.polynomialSymbolFiltration_layer b ω hlayers w) (fun i => realificationLieSubalgebra (U i))
    hUr k X E R A D hYr hA hD hgrade
  refine ⟨hprod, hEq, hRq, ?_, ?_, ?_⟩
  · intro i
    exact (G.real_quotient_mem_subgroup_iff (realificationLieSubalgebra (U i)) (k + 1) _).mpr (hnext i)
  · have hi : ∀ g ∈ [E, A], F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) g := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact hEslow
      · exact hAslow
    have h := hslow F b ω hlayers w hw H p hH hp hι hσ hHp hb T hT [E, A] (by simp) hi
    simp only [List.prod_cons, List.prod_nil, mul_one] at h
    exact F.symbolSlowBound_mono b ω hlayers w T hT (Real.exp_le_exp.mpr hs) _ h
  · have hi : ∀ g ∈ [D, R], F.SymbolRationalGrid b ω hlayers w l g := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact hDgrid
      · exact hRgrid
    simpa only [List.prod_cons, List.prod_nil, mul_one] using hproducts [D, R] (by simp) hi

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_common_symbol_grade_corrections (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ η L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype η]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (U : η → LieSubalgebra ℚ (F.PolynomialSymbol w)) (v : η → κ → F.PolynomialSymbol w),
      (∀ j, Submodule.span ℚ (Set.range (v j)) = (U j).toSubmodule) →
      (∀ j, BasisBlockInvariant (F.polynomialSymbolBasis b ω hlayers w)
        (fun z => z.val.1) (U j).toSubmodule) →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card κ : ℝ) ≤ p → (Fintype.card η : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ j i z, RationalHeightLE ((F.polynomialSymbolBasis b ω hlayers w).repr (v j i) z) H) →
      ∀ T : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ T i) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ (k : ℕ) (x : F.RealPolynomialSymbol w) (E R : η → F.RealPolynomialSymbolGroup w),
        let π := basisGradeProjection ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ)
          (fun z => ω z.val.2) k
        (∀ j, F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) (E j)) →
        (∀ j, F.SymbolRationalGrid b ω hlayers w l (R j)) →
        (∀ j, π x - π (E j).coord - π (R j).coord ∈ realificationLieSubalgebra (U j)) →
        ∃ A D : F.RealPolynomialSymbolGroup w,
          A.coord ∈ (F.polynomialSymbolFiltration w).realification.layer k ∧
          D.coord ∈ (F.polynomialSymbolFiltration w).realification.layer k ∧
          F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + C) ^ C)) A ∧
          F.SymbolRationalGrid b ω hlayers w m D ∧
          ∀ j, π x - π A.coord - π D.coord ∈ realificationLieSubalgebra (U j) := by
  obtain ⟨C, hC, hbound⟩ := exists_common_correction_budget s a
  refine ⟨C, hC, ?_⟩
  intro σ ι κ η L _ _ _ _ _ _ F b ω hlayers w hw U v hspan hblock H l p hH hl hp
    hι hσ hκ hη hHp hlp hv T hT
  let : Fintype (SymbolBasisIndex w ω) :=
    symbolBasisIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hlayers)
  let N : ℝ := (p + (s + 2)) ^ (s + 2)
  let q : ℝ := N * (p + 1) + (p + 2) ^ a + p + 2
  let t : ℝ := ((q + 2) ^ 10 + 2) ^ 4
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have ha : 0 ≤ (p + 2) ^ a := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hNp : 0 ≤ N * (p + 1) := mul_nonneg hN (by positivity)
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hNterm : N ≤ N * (p + 1) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ p + 1 by linarith) hN
  have hNq : N ≤ q := hNterm.trans (by dsimp [q]; linarith)
  have hNpq : N * p ≤ q :=
    (mul_le_mul_of_nonneg_left (show p ≤ p + 1 by linarith) hN).trans (by dsimp [q]; linarith)
  have haq : (p + 2) ^ a ≤ q := by dsimp [q]; linarith
  have hdim : (Fintype.card (SymbolBasisIndex w ω) : ℝ) ≤ N :=
    (Nat.cast_le.mpr (symbolBasisIndex_card_le w ω s hw
      (F.adaptedBasis_weight_le_step b ω hlayers))).trans
      (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ)
  have hcols : ((Fintype.card (SymbolBasisIndex w ω) * Fintype.card κ : ℕ) : ℝ) ≤ q := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hdim hκ (Nat.cast_nonneg _) hN).trans hNpq
  have hrows : (Fintype.card (Σ _ : η, SymbolBasisIndex w ω) : ℝ) ≤ q := by
    simp only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.cast_mul]
    exact (mul_le_mul hη hdim (Nat.cast_nonneg _) hp).trans (by simpa only [mul_comm] using hNpq)
  have hall : separationBudget t + (t + 2) ^ 36 + ((t + 2) ^ 18 + t) ≤ (p + C) ^ C := by
    exact hbound p hp
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hs : 0 ≤ separationBudget t := separationBudget_nonneg ht
  have hden0 : 0 ≤ (t + 2) ^ 36 := by positivity
  have hslow0 : 0 ≤ (t + 2) ^ 18 + t := by positivity
  have hcut : separationBudget t ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right hden0).trans ((le_add_of_nonneg_right hslow0).trans hall)
  have hden : (t + 2) ^ 36 ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left hs).trans ((le_add_of_nonneg_right hslow0).trans hall)
  have hslow : (t + 2) ^ 18 + t ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (add_nonneg hs hden0)).trans hall
  let e := F.polynomialSymbolBasis b ω hlayers w
  obtain ⟨m, hm, hmp, hlm, hsolve⟩ := exists_block_subspace_corrections e (fun z => z.val.1)
    (fun j => (U j).toSubmodule) v hspan hblock hH hl hv hq (hdim.trans hNq) hcols hrows
    (hHp.trans (Real.exp_le_exp.mpr hpq)) (hlp.trans (Real.exp_le_exp.mpr hpq))
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hden), hlm, ?_⟩
  intro k x E R
  dsimp only
  intro hE hR hres
  let π := basisGradeProjection (e.baseChange ℝ) (fun z => ω z.val.2) k
  have hπ (z : F.RealPolynomialSymbol w) : π (π z) = π z :=
    basisCoordinateProjection_idempotent (e.baseChange ℝ) {z | ω z.val.2 = k} z
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hW : ∀ α, 0 < monomialScale T α := monomialScale_pos T hTpos
  have hWmin : ∀ z : SymbolBasisIndex w ω, Real.exp (separationBudget t) ≤ monomialScale T z.val.1 :=
    fun z => le_monomialScale_of_ne_zero T (Real.one_le_exp hs)
      (fun i => (Real.exp_le_exp.mpr hcut).trans (hT i))
      (F.symbolBasisIndex_monomial_ne_zero b ω hlayers w z)
  have he : ∀ j z, |(e.baseChange ℝ).equivFun (π (E j).coord) z| ≤ Real.exp q / monomialScale T z.val.1 := by
    intro j z
    exact ((basisCoordinateProjection_abs_repr_le (e.baseChange ℝ) {z | ω z.val.2 = k} (E j).coord z).trans
      (hE j z)).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr haq) (hW _).le)
  have hr : ∀ j, (e.baseChange ℝ).equivFun (π (R j).coord) ∈ realDenominatorGrid l :=
    fun j => basisCoordinateProjection_real_grid (e.baseChange ℝ) {z | ω z.val.2 = k} l (R j).coord (hR j)
  obtain ⟨u, d, hu, hd, hcommon⟩ := hsolve (monomialScale T) hW hWmin
    (fun j => π (E j).coord) (fun j => π (R j).coord) (π x) he hr hres
  refine ⟨⟨π u⟩, ⟨π d⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact (F.polynomialSymbolFiltration w).realGradeProjection_mem_layer e (fun z => ω z.val.2)
      (F.polynomialSymbolFiltration_layer b ω hlayers w) k u
  · exact (F.polynomialSymbolFiltration w).realGradeProjection_mem_layer e (fun z => ω z.val.2)
      (F.polynomialSymbolFiltration_layer b ω hlayers w) k d
  · intro z
    exact ((basisCoordinateProjection_abs_repr_le (e.baseChange ℝ) {z | ω z.val.2 = k} u z).trans
      (hu z)).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hslow) (hW _).le)
  · exact basisCoordinateProjection_real_grid (e.baseChange ℝ) {z | ω z.val.2 = k} m d hd
  · intro j
    have hgraded : BasisGradedSubmodule e (fun z => ω z.val.2) (U j).toSubmodule := by
      have heq : (fun z : SymbolBasisIndex w ω => ω z.val.2) = (fun z => Finsupp.weight w z.val.1) :=
        funext (fun z => z.property.symm)
      rw [heq]
      exact (hblock j).graded e (fun z => z.val.1) (U j).toSubmodule (Finsupp.weight w)
    have h := hgraded.baseChange e (fun z => ω z.val.2) (U j).toSubmodule k
      (π x - u - d) (hcommon j)
    change π (π x - u - d) ∈ (U j).toSubmodule.baseChange ℝ at h
    change π x - π (π u) - π (π d) ∈ (U j).toSubmodule.baseChange ℝ
    simpa only [map_sub, hπ] using h

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.HomogeneousGradedProjectionFrequency
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {K V W ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

theorem graded_image_frequency_zero
    (b : Basis ι K V) (ω : ι → ℕ) (c : Basis κ K W) (ν : κ → ℕ)
    (T : V →ₗ[K] W) (s : ℕ)
    (hT : ∀ x, T (basisGradeProjection b ω s x) = basisGradeProjection c ν s (T x))
    (U : Submodule K V) (hU : BasisGradedSubmodule b ω U) (η : W →ₗ[K] K)
    (hsource : ∀ x ∈ U, basisGradeProjection b ω s x = x → η (T x) = 0)
    {y : W} (hy : y ∈ U.map T) (hgrade : basisGradeProjection c ν s y = y) :
    η y = 0 := by
  obtain ⟨x, hx, rfl⟩ := hy
  have h := hsource (basisGradeProjection b ω s x) (hU s x hx)
    (basisCoordinateProjection_idempotent b {i | ω i = s} x)
  rwa [hT, hgrade] at h

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

noncomputable def gradedFrequency (η : L →ₗ[ℚ] ℚ) : F.AssociatedGraded →ₗ[ℚ] ℚ :=
  η.comp (b.repr.symm.toLinearMap.comp (F.associatedGradedBasis b ω hF).repr.toLinearMap)

theorem gradedFrequency_projection (η : L →ₗ[ℚ] ℚ) (j : ℕ) (x : L) :
    F.gradedFrequency b ω hF η (F.gradedPieceProjection b ω hF j x) =
      η (basisGradeProjection b ω j x) := by
  change η (b.repr.symm ((F.associatedGradedBasis b ω hF).repr
    ((F.associatedGradedBasis b ω hF).repr.symm (b.repr (basisGradeProjection b ω j x))))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

include hF in
theorem basisGradeProjection_top (x : F.layer s) : basisGradeProjection b ω s (x : L) = x := by
  have he : {i | ω i = s} = {i | s ≤ ω i} := by
    ext i
    exact ⟨fun h => h.ge, fun h => le_antisymm (F.adaptedBasis_weight_le_step b ω hF i) h⟩
  change basisCoordinateProjection b {i | ω i = s} (x : L) = x
  rw [he]
  exact basisCoordinateProjection_eq_self b _ _ ((hF s) ▸ x.property)

theorem gradedFrequency_top_piece (η : L →ₗ[ℚ] ℚ) (x : F.layer s) :
    F.gradedFrequency b ω hF η (F.associatedGradedPieceMap s x) = η x := by
  rw [← F.gradedPieceProjection_eq_pieceMap b ω hF, F.gradedFrequency_projection,
    F.basisGradeProjection_top b ω hF x]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
  (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (f : Basis κ ℚ M) (ν : κ → ℕ)
  (hG : ∀ j, G.layer j = Submodule.span ℚ (f '' {i | j ≤ ν i}))
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

theorem gradedFrequency_top_natural (η : M →ₗ[ℚ] ℚ) (x : F.AssociatedGraded)
    (hx : basisGradeProjection (F.associatedGradedBasis e ω hF) ω s x = x) :
    F.gradedFrequency e ω hF (η.comp φ.toLinearMap) x =
      G.gradedFrequency f ν hG η (F.associatedGradedMap G φ hφ x) := by
  obtain ⟨v, rfl⟩ := F.exists_associatedGradedPieceMap_of_pure e ω hF s x hx
  rw [F.associatedGradedMap_piece, F.gradedFrequency_top_piece,
    G.gradedFrequency_top_piece]
  rfl

theorem gradedFrequency_comap_top_zero (η : M →ₗ[ℚ] ℚ)
    (U : LieSubalgebra ℚ G.AssociatedGraded)
    (hzero : ∀ y ∈ U, basisGradeProjection (G.associatedGradedBasis f ν hG) ν s y = y →
      G.gradedFrequency f ν hG η y = 0) :
    ∀ x ∈ U.comap (F.associatedGradedMap G φ hφ),
      basisGradeProjection (F.associatedGradedBasis e ω hF) ω s x = x →
        F.gradedFrequency e ω hF (η.comp φ.toLinearMap) x = 0 := by
  intro x hx hpure
  rw [F.gradedFrequency_top_natural G e ω hF f ν hG φ hφ η x hpure]
  apply hzero _ hx
  exact (F.associatedGradedMap_gradeProjection G e ω hF f ν hG φ hφ s x).symm.trans
    (congrArg (F.associatedGradedMap G φ hφ) hpure)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s : ℕ}

theorem homogeneousAssociatedGradedEquiv_pieceMap
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (hb : BasisHomogeneousBrackets b ω) (j : ℕ) (x : F.layer j) :
    F.homogeneousAssociatedGradedEquiv b ω hF hb (F.associatedGradedPieceMap j x) =
      basisGradeProjection b ω j x.val :=
  F.associatedGradedPieceMap_repr_symm b ω hF j x

theorem homogeneousAssociatedGradedEquiv_top_piece
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (hb : BasisHomogeneousBrackets b ω) (x : F.layer s) :
    F.homogeneousAssociatedGradedEquiv b ω hF hb (F.associatedGradedPieceMap s x) = x.val := by
  rw [F.homogeneousAssociatedGradedEquiv_pieceMap b ω hF hb,
    F.basisGradeProjection_top b ω hF x]

variable (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (hc : BasisHomogeneousBrackets c ν)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem homogeneousGradedProjection_top_frequency (η : M →ₗ[ℚ] ℚ)
    (x : F.AssociatedGraded)
    (hx : basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x) :
    η (F.homogeneousGradedProjection G c ν hG hc φ hφ x) =
      F.gradedFrequency b ω hF (η.comp φ.toLinearMap) x := by
  obtain ⟨v, hv⟩ := F.exists_associatedGradedPieceMap_of_pure b ω hF s x hx
  rw [← hv, F.gradedFrequency_top_piece]
  change η (G.homogeneousAssociatedGradedEquiv c ν hG hc
    (F.associatedGradedMap G φ hφ (F.associatedGradedPieceMap s v))) = η (φ v.val)
  rw [F.associatedGradedMap_piece G φ hφ,
    G.homogeneousAssociatedGradedEquiv_top_piece c ν hG hc]

theorem homogeneousGradedProjection_top_frequency_zero
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule)
    (η : M →ₗ[ℚ] ℚ)
    (hη : ∀ x ∈ W, basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x →
      F.gradedFrequency b ω hF (η.comp φ.toLinearMap) x = 0)
    {y : M} (hy : y ∈ W.map (F.homogeneousGradedProjection G c ν hG hc φ hφ))
    (htop : y ∈ G.layer s) : η y = 0 := by
  apply graded_image_frequency_zero (F.associatedGradedBasis b ω hF) ω c ν
    (F.homogeneousGradedProjection G c ν hG hc φ hφ).toLinearMap s
    (F.homogeneousGradedProjection_gradeProjection G c ν hG hc φ hφ b ω hF s)
    W.toSubmodule hW η ?_ hy (G.basisGradeProjection_top c ν hG ⟨y, htop⟩)
  intro x hx hpure
  exact (F.homogeneousGradedProjection_top_frequency G c ν hG hc φ hφ b ω hF η x hpure).trans
    (hη x hx hpure)

theorem homogeneousGradedProjection_top_le_frequency_ker
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule)
    (η : M →ₗ[ℚ] ℚ)
    (hη : ∀ x ∈ W, basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x →
      F.gradedFrequency b ω hF (η.comp φ.toLinearMap) x = 0) :
    (W.map (F.homogeneousGradedProjection G c ν hG hc φ hφ)).toSubmodule ⊓ G.layer s ≤
      LinearMap.ker η := by
  intro y hy
  exact F.homogeneousGradedProjection_top_frequency_zero G c ν hG hc φ hφ b ω hF W hW η hη
    hy.1 hy.2

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.VerticalFrequencyIdentification
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped TensorProduct

variable {L X ι : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  [MulAction (NilpotentLieBCHGroup L s hnil) X]

theorem central_span_character (u : ι → L) (hu : ∀ i (w : L), ⁅u i, w⁆ = 0)
    (η : L →ₗ[ℝ] ℝ) (f : X → ℂ)
    (hf : ∀ i (r : ℝ) x, f (realBCHLine (hnil := hnil) (u i) r • x) =
      CircleFourier.character ((r * η (u i) : ℝ) : CircleFourier.Circle) * f x)
    {v : L} (hv : v ∈ Submodule.span ℝ (Set.range u)) (x : X) :
    f ((⟨v⟩ : NilpotentLieBCHGroup L s hnil) • x) =
      CircleFourier.character ((η v : ℝ) : CircleFourier.Circle) * f x := by
  have h : (∀ w : L, ⁅v, w⁆ = 0) ∧ ∀ (r : ℝ) x,
      f (realBCHLine (hnil := hnil) v r • x) =
        CircleFourier.character ((r * η v : ℝ) : CircleFourier.Circle) * f x := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      exact ⟨hu i, hf i⟩
    | zero =>
      refine ⟨fun w => zero_lie w, ?_⟩
      intro r x
      have he : realBCHLine (hnil := hnil) (0 : L) r = 1 := by
        apply ext
        exact smul_zero r
      simp [he]
    | @add v w hv hw ihv ihw =>
      refine ⟨fun z => by rw [add_lie, ihv.1, ihw.1, add_zero], ?_⟩
      intro r x
      have he : realBCHLine (hnil := hnil) (v + w) r =
          realBCHLine v r * realBCHLine w r := by
        apply ext
        change r • (v + w) = lieBCH s (r • v) (r • w)
        rw [lieBCH_eq_add_of_lie_eq_zero hnil (by rw [smul_lie, ihv.1, smul_zero]), smul_add]
      rw [he, mul_smul, ihv.2, ihw.2, map_add, mul_add,
        AddCircle.coe_add, CircleFourier.character_add, mul_assoc]
    | @smul a v hv ih =>
      refine ⟨fun w => by rw [smul_lie, ih.1, smul_zero], ?_⟩
      intro r x
      have he : realBCHLine (hnil := hnil) (a • v) r = realBCHLine v (r * a) := by
        apply ext
        exact (mul_smul r a v).symm
      rw [he, ih.2, map_smul, smul_eq_mul, mul_assoc]
  simpa only [realBCHLine_one, one_mul] using h.2 1 x

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (Γ : Subgroup F.Group)

theorem realSquareObservable_relative_character (ε : F.realification.Group)
    (u : F.realification.Group ⧸ Γ.map realificationHom → ℂ)
    (χ : F.realification.Group → CircleFourier.Circle)
    (hu : ∀ z ∈ F.realification.subgroup s, ∀ x, u (z • x) = character (χ z) * u x)
    (k : F.squareFiltration.realification.Group)
    (hk : F.realSquareFstHom k ∈ F.realification.subgroup s)
    (hs : F.realSquareSndHom k = 1)
    (x : F.squareFiltration.realification.Group ⧸ (F.squareLattice Γ).map realificationHom) :
    F.realSquareObservable Γ ε u (k • x) =
      character (χ (F.realSquareFstHom k)) * F.realSquareObservable Γ ε u x := by
  have hcomm (y : F.realification.Group ⧸ Γ.map realificationHom) :
      ε • (F.realSquareFstHom k • y) = F.realSquareFstHom k • (ε • y) := by
    rw [← mul_smul, ← mul_smul, (F.realification.top_commutes _ hk ε).eq]
  simp only [realSquareObservable, cosetMap_smul, hs, one_smul]
  rw [hcomm, hu _ hk]
  exact mul_assoc _ _ _

variable (F : NilpotentLieFiltration L (s + 1)) (Γ : Subgroup F.Group)

theorem realSquare_descent_relative_character (ε : F.realification.Group)
    (u : F.realification.Group ⧸ Γ.map realificationHom → ℂ)
    (χ : F.realification.Group → CircleFourier.Circle)
    (hu : ∀ z ∈ F.realification.subgroup (s + 1), ∀ x, u (z • x) = character (χ z) * u x)
    (v : F.squareFiltration.quotientTop.realification.Group ⧸
      ((F.squareLattice Γ).map (F.squareFiltration.quotientStepHom
        (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl)).map realificationHom → ℂ)
    (hv : ∀ g, v (QuotientGroup.mk (F.squareFiltration.realQuotientStepHom
        (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl g)) =
      F.realSquareObservable Γ ε u (QuotientGroup.mk g))
    (k : F.squareFiltration.realification.Group)
    (hk : F.realSquareFstHom k ∈ F.realification.subgroup (s + 1))
    (hs : F.realSquareSndHom k = 1)
    (x : F.squareFiltration.quotientTop.realification.Group ⧸
      ((F.squareLattice Γ).map (F.squareFiltration.quotientStepHom
        (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl)).map realificationHom) :
    v (F.squareFiltration.realQuotientStepHom
        (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl k • x) =
      character (χ (F.realSquareFstHom k)) * v x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := F.squareFiltration.realQuotientStepHom_surjective
    (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl g
  change v (QuotientGroup.mk
    (F.squareFiltration.realQuotientStepHom _ (t := s) le_rfl k *
      F.squareFiltration.realQuotientStepHom _ (t := s) le_rfl y)) = _
  rw [← map_mul, hv, hv]
  exact F.realSquareObservable_relative_character Γ ε u χ hu k hk hs (QuotientGroup.mk y)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)
  (Γ : Subgroup F.realification.Group)

theorem vertical_frequency_integral_on_lattice (η : L →ₗ[ℚ] ℚ)
    (f : F.realification.Group ⧸ Γ → ℂ)
    (hf : ∀ z : F.realification.Group, z ∈ F.realification.subgroup s → ∀ x,
      f (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * f x)
    (hne : ∃ x, f x ≠ 0) (z : F.realification.Group)
    (hz : z ∈ F.realification.subgroup s) (hΓ : z ∈ Γ) :
    ∃ n : ℤ, realifyFunctional η z.coord = n := by
  obtain ⟨x, hx⟩ := hne
  have hc : ∀ a : F.realification.Group, Commute z a := by
    intro a
    exact commute_of_lie_eq_zero z a (F.realification.top_layer_central hz a.coord)
  have he : character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) = 1 := by
    apply mul_right_cancel₀ hx
    calc
      _ = f (z • x) := (hf z hz x).symm
      _ = f x := by rw [central_smul_eq_self_of_mem Γ hΓ hc x]
      _ = 1 * f x := (one_mul _).symm
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp ((character_eq_one_iff _).mp he)
  exact ⟨n, by simpa only [zsmul_eq_mul, mul_one] using hn.symm⟩

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped TensorProduct

theorem real_frequency_eq_of_character_multiples (a b : ℝ)
    (h : ∀ t : ℝ, character ((t * a : ℝ) : CircleFourier.Circle) =
      character ((t * b : ℝ) : CircleFourier.Circle)) : a = b := by
  have hinj : Function.Injective character := by
    intro x y hxy
    apply AddCircle.injective_toCircle one_ne_zero
    exact Subtype.ext hxy
  have hzero (t : ℝ) : ((t * (a - b) : ℝ) : CircleFourier.Circle) = 0 := by
    rw [mul_sub, AddCircle.coe_sub]
    exact sub_eq_zero.mpr (hinj (h t))
  by_contra hne
  have hab : a - b ≠ 0 := sub_ne_zero.mpr hne
  have ht : (1 / (2 * (a - b))) * (a - b) = (1 : ℝ) / 2 := by
    field_simp
  have hhalf := hzero (1 / (2 * (a - b)))
  rw [ht] at hhalf
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hhalf
  have hn' : (n : ℝ) = 1 / 2 := by simpa only [zsmul_eq_mul, mul_one] using hn
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hn1 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  omega

theorem vertical_frequency_on_real_direction
    {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (Γ : Subgroup F.realification.Group)
    (ξ : L →ₗ[ℚ] ℚ) (f : F.realification.Group ⧸ Γ → ℂ)
    (hvert : ∀ z ∈ F.realification.subgroup s, ∀ x,
      f (z • x) = character ((realifyFunctional ξ z.coord : ℝ) : CircleFourier.Circle) * f x)
    (hne : ∃ x, f x ≠ 0) (y : L) (hy : y ∈ F.layer s) (a : ℝ)
    (hcharacter : ∀ t : ℝ, ∀ x,
      f ((⟨t ⊗ₜ[ℚ] y⟩ : F.realification.Group) • x) =
        character ((t * a : ℝ) : CircleFourier.Circle) * f x) :
    (ξ y : ℝ) = a := by
  obtain ⟨x, hx⟩ := hne
  apply real_frequency_eq_of_character_multiples
  intro t
  apply mul_right_cancel₀ hx
  have hz : (⟨t ⊗ₜ[ℚ] y⟩ : F.realification.Group) ∈ F.realification.subgroup s :=
    Submodule.tmul_mem_baseChange_of_mem t hy
  have heq := (hvert _ hz x).symm.trans (hcharacter t x)
  simpa only [realifyFunctional_tmul] using heq

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1))

theorem square_mode_relative_frequency (hs : 1 ≤ s)
    (Γ : Subgroup F.squareFiltration.quotientTop.realification.Group)
    (η : L →ₗ[ℚ] ℚ)
    (ξ : (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)) →ₗ[ℚ] ℚ)
    (f : F.squareFiltration.quotientTop.realification.Group ⧸ Γ → ℂ)
    (hvert : ∀ z ∈ F.squareFiltration.quotientTop.realification.subgroup s, ∀ y,
      f (z • y) = character ((realifyFunctional ξ z.coord : ℝ) : CircleFourier.Circle) * f y)
    (hne : ∃ y, f y ≠ 0)
    (hrelative : ∀ k : F.squareFiltration.realification.Group,
      F.realSquareFstHom k ∈ F.realification.subgroup (s + 1) →
      F.realSquareSndHom k = 1 → ∀ y,
      f (F.squareFiltration.realQuotientStepHom
          (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl k • y) =
        character ((realifyFunctional η (F.realSquareFstHom k).coord : ℝ) : CircleFourier.Circle) * f y)
    (x : F.layer (s + 1)) :
    ξ (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1))
      (F.squareRelativeLayer s hs x).val) = η x := by
  let z : F.squareLieSubalgebra := (F.squareRelativeLayer s hs x).val
  let q := lieQuotientMap (F.squareFiltration.layerIdeal (s + 1)) z
  have hq : q ∈ F.squareFiltration.quotientTop.layer s :=
    F.squareFiltration.quotientLie_mem _ le_rfl (F.squareRelativeLayer s hs x).property
  have h := vertical_frequency_on_real_direction F.squareFiltration.quotientTop Γ ξ f
    hvert hne q hq (η x : ℝ) (by
      intro t y
      let k : F.squareFiltration.realification.Group := ⟨t ⊗ₜ[ℚ] z⟩
      have hf : F.realSquareFstHom k = (⟨t ⊗ₜ[ℚ] (x : L)⟩ : F.realification.Group) :=
        NilpotentLieBCHGroup.ext rfl
      have hk : F.realSquareFstHom k ∈ F.realification.subgroup (s + 1) := by
        rw [hf]
        exact Submodule.tmul_mem_baseChange_of_mem t x.property
      have hkzero : F.realSquareSndHom k = 1 := by
        apply NilpotentLieBCHGroup.ext
        change t ⊗ₜ[ℚ] (0 : L) = 0
        simp only [TensorProduct.tmul_zero]
      have hπ : F.squareFiltration.realQuotientStepHom
          (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl k =
          (⟨t ⊗ₜ[ℚ] q⟩ : F.squareFiltration.quotientTop.realification.Group) :=
        NilpotentLieBCHGroup.ext rfl
      have he := hrelative k hk hkzero y
      rw [hπ, hf] at he
      simpa only [realifyFunctional_tmul] using he)
  exact_mod_cast h

theorem descended_square_mode_frequency_restriction (hs : 1 ≤ s)
    (Γ : Subgroup F.Group) (ε : F.realification.Group)
    (η : L →ₗ[ℚ] ℚ) (u : F.realification.Group ⧸ Γ.map realificationHom → ℂ)
    (hu : ∀ z ∈ F.realification.subgroup (s + 1), ∀ y,
      u (z • y) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * u y)
    (v f : F.squareFiltration.quotientTop.realification.Group ⧸
      ((F.squareLattice Γ).map (F.squareFiltration.quotientStepHom
        (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl)).map realificationHom → ℂ)
    (hv : ∀ g, v (QuotientGroup.mk (F.squareFiltration.realQuotientStepHom
        (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl g)) =
      F.realSquareObservable Γ ε u (QuotientGroup.mk g))
    (ξ : (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)) →ₗ[ℚ] ℚ)
    (hvert : ∀ z ∈ F.squareFiltration.quotientTop.realification.subgroup s, ∀ y,
      f (z • y) = character ((realifyFunctional ξ z.coord : ℝ) : CircleFourier.Circle) * f y)
    (hne : ∃ y, f y ≠ 0)
    (hpres : ∀ (z : F.squareFiltration.quotientTop.realification.Group) (c : ℂ),
      (∀ y, v (z • y) = c * v y) → ∀ y, f (z • y) = c * f y)
    (x : F.layer (s + 1)) :
    ξ (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1))
      (F.squareRelativeLayer s hs x).val) = η x := by
  apply F.square_mode_relative_frequency hs _ η ξ f hvert hne
  intro k hk hkzero y
  exact hpres _ _
    (fun z => F.realSquare_descent_relative_character Γ ε u
      (fun a => ((realifyFunctional η a.coord : ℝ) : CircleFourier.Circle))
      hu v hv k hk hkzero z) y

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open CircleFourier
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

theorem vertical_frequency_eq_of_real_line
    (F : NilpotentLieFiltration L s) (Γ : Subgroup F.realification.Group)
    (η : L →ₗ[ℚ] ℚ) (f : F.realification.Group ⧸ Γ → ℂ)
    (hvert : ∀ z ∈ F.realification.subgroup s, ∀ x,
      f (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * f x)
    (hne : ∃ x, f x ≠ 0) (c : L) (hc : c ∈ F.layer s) (a : ℚ)
    (hline : ∀ t : ℝ, ∀ x,
      f ((⟨t ⊗ₜ[ℚ] c⟩ : F.realification.Group) • x) =
        character ((t * a : ℝ) : CircleFourier.Circle) * f x) :
    η c = a := by
  exact_mod_cast vertical_frequency_on_real_direction F Γ η f hvert hne c hc (a : ℝ) hline

theorem vertical_frequency_eq_one_of_real_line
    (F : NilpotentLieFiltration L s) (Γ : Subgroup F.realification.Group)
    (η : L →ₗ[ℚ] ℚ) (f : F.realification.Group ⧸ Γ → ℂ)
    (hvert : ∀ z ∈ F.realification.subgroup s, ∀ x,
      f (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * f x)
    (hne : ∃ x, f x ≠ 0) (c : L) (hc : c ∈ F.layer s)
    (hline : ∀ t : ℝ, ∀ x,
      f ((⟨t ⊗ₜ[ℚ] c⟩ : F.realification.Group) • x) =
        character (t : CircleFourier.Circle) * f x) :
    η c = 1 := by
  apply vertical_frequency_eq_of_real_line F Γ η f hvert hne c hc 1
  simpa only [Rat.cast_one, mul_one] using hline

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ResetFromCommonQuotient
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_symbol_reset_from_common_quotient (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ T : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ T i) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ (U : LieSubalgebra ℚ (F.PolynomialSymbol w)) (v : κ → F.PolynomialSymbol w),
        Submodule.span ℚ (Set.range v) = U.toSubmodule →
        BasisGradedSubmodule (F.polynomialSymbolBasis b ω hlayers w) (fun z => ω z.val.2) U.toSubmodule →
        (∀ i z, RationalHeightLE ((F.polynomialSymbolBasis b ω hlayers w).repr (v i) z) H) →
        ∀ k : ℕ, k ≤ s + 1 → ∀ E P R E₀ P₀ R₀ : F.RealPolynomialSymbolGroup w,
        P.coord ∈ realificationLieSubalgebra U →
        F.realSymbolGradeQuotientHom w k P₀ ∈
          (NilpotentLieBCHGroup.realificationSubgroup
            (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) U).map (F.realSymbolGradeQuotientHom w k) →
        F.realSymbolGradeQuotientHom w k (E₀ * P₀ * R₀) = F.realSymbolGradeQuotientHom w k (E * P * R) →
        F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) E →
        F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) E₀ →
        F.SymbolRationalGrid b ω hlayers w l R → F.SymbolRationalGrid b ω hlayers w l R₀ →
        let A := F.truncateRealSymbol b ω hlayers w k (E₀⁻¹ * E)
        let D := F.truncateRealSymbol b ω hlayers w k (R * R₀⁻¹)
        (E * A⁻¹) * (A * P * D) * (D⁻¹ * R) = E * P * R ∧
          (A * P * D).coord ∈ realificationLieSubalgebra U ∧
          F.realSymbolGradeQuotientHom w k (E * A⁻¹) = F.realSymbolGradeQuotientHom w k E₀ ∧
          F.realSymbolGradeQuotientHom w k (D⁻¹ * R) = F.realSymbolGradeQuotientHom w k R₀ ∧
          F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + C) ^ C)) (E * A⁻¹) ∧
          F.SymbolRationalGrid b ω hlayers w m (D⁻¹ * R) := by
  obtain ⟨cc, hcc, hcompare⟩ := exists_controlled_symbol_comparison_mod_layer s a
  obtain ⟨cr, hcr, hreset⟩ := exists_controlled_symbol_reset s a
  refine ⟨max cc cr, hcc.trans (le_max_left _ _), ?_⟩
  intro σ ι κ L _ _ _ _ _ F b ω hlayers w hw H l p hH hl hp hι hσ hκ hHp hlp hb T hT
  have hc : (p + cc) ^ cc ≤ (p + (max cc cr : ℕ)) ^ max cc cr :=
    shifted_power_self_mono hp (by omega) (le_max_left _ _)
  have hr : (p + cr) ^ cr ≤ (p + (max cc cr : ℕ)) ^ max cc cr :=
    shifted_power_self_mono hp (by omega) (le_max_right _ _)
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  obtain ⟨m, hm, hmp, hlm, hresetm⟩ := hreset F b ω hlayers w hw H l p hH hl hp hι hσ hHp hlp hb T hTpos
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hr), hlm, ?_⟩
  intro U v hspan hU hv k hk E P R E₀ P₀ R₀ hP hP₀ hidentity hE hE₀ hR hR₀
  have hPq : F.realSymbolGradeQuotientHom w k P ∈
      (NilpotentLieBCHGroup.realificationSubgroup
        (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) U).map (F.realSymbolGradeQuotientHom w k) :=
    Subgroup.mem_map.mpr ⟨P, hP, rfl⟩
  obtain ⟨hleft, hright⟩ := hcompare F b ω hlayers w hw U v hspan H l p hH hl hp hι hσ hκ hHp hlp hb hv T
    (fun i => (Real.exp_le_exp.mpr hc).trans (hT i)) k hk E₀ P₀ R₀ E P R hP₀ hPq hidentity hE₀ hE hR₀ hR
  obtain ⟨hprod, hmid, hEq, hRq, hslow, hgrid⟩ := hresetm U hU k E P R E₀ R₀ hP hE hE₀ hR hR₀ hleft hright
  exact ⟨hprod, hmid, hEq, hRq,
    F.symbolSlowBound_mono b ω hlayers w T hTpos (Real.exp_le_exp.mpr hr) _ hslow, hgrid⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SymbolFastMembership
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s)

@[simp] theorem adaptedWeightedDilation_coe (w : σ → ℕ) (r : ℚ)
    (p : F.adaptedLieSubalgebra w) :
    (F.adaptedWeightedDilation w r p : VectorPolynomial σ ℚ L) =
      weightedDilation w r (p : VectorPolynomial σ ℚ L) := rfl

theorem polynomialSymbolDilation_repr (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (r : ℚ) (x : F.PolynomialSymbol w) (z : SymbolBasisIndex w ω) :
    (F.polynomialSymbolBasis b ω hF w).repr (F.polynomialSymbolDilation w r x) z =
      r ^ Finsupp.weight w z.val.1 * (F.polynomialSymbolBasis b ω hF w).repr x z := by
  obtain ⟨p, rfl⟩ := F.polynomialSymbolMap_surjective w x
  rw [F.polynomialSymbolDilation_map, F.polynomialSymbolBasis_repr_map,
    F.polynomialSymbolBasis_repr_map]
  change b.repr (coefficients (weightedDilation w r (p : VectorPolynomial σ ℚ L)) z.val.1) z.val.2 = _
  rw [coefficients_weightedDilation, map_smul, Finsupp.smul_apply, smul_eq_mul]

noncomputable def realPolynomialSymbolDilation (w : σ → ℕ) (r : ℚ) :
    F.RealPolynomialSymbol w →ₗ⁅ℚ⁆ F.RealPolynomialSymbol w :=
  LieAlgebra.ExtendScalars.map (AlgHom.id ℚ ℝ) (F.polynomialSymbolDilation w r)

@[simp] theorem realPolynomialSymbolDilation_tmul (w : σ → ℕ) (r : ℚ)
    (a : ℝ) (x : F.PolynomialSymbol w) :
    F.realPolynomialSymbolDilation w r (a ⊗ₜ[ℚ] x) =
      a ⊗ₜ[ℚ] F.polynomialSymbolDilation w r x := by
  simp only [realPolynomialSymbolDilation, LieAlgebra.ExtendScalars.map_apply_tmul, AlgHom.id_apply]

theorem realPolynomialSymbolDilation_repr (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (r : ℚ) (x : F.RealPolynomialSymbol w) (z : SymbolBasisIndex w ω) :
    ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ).repr (F.realPolynomialSymbolDilation w r x) z =
      (r : ℝ) ^ Finsupp.weight w z.val.1 * ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ).repr x z := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [F.realPolynomialSymbolDilation_tmul, Basis.baseChange_repr_tmul,
      Basis.baseChange_repr_tmul, F.polynomialSymbolDilation_repr]
    simp only [Rat.smul_def, Rat.cast_mul, Rat.cast_pow]
    ring
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, mul_add]

@[simp] theorem realPolynomialSymbolDilation_one (w : σ → ℕ) (x : F.RealPolynomialSymbol w) :
    F.realPolynomialSymbolDilation w 1 x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp only [F.realPolynomialSymbolDilation_tmul, F.polynomialSymbolDilation_one]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realPolynomialSymbolDilation_mul (w : σ → ℕ) (a b : ℚ) (x : F.RealPolynomialSymbol w) :
    F.realPolynomialSymbolDilation w (a * b) x =
      F.realPolynomialSymbolDilation w a (F.realPolynomialSymbolDilation w b x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c x => simp only [F.realPolynomialSymbolDilation_tmul, F.polynomialSymbolDilation_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

noncomputable def realPolynomialSymbolDilationHom (w : σ → ℕ) (r : ℚ) :
    F.RealPolynomialSymbolGroup w →* F.RealPolynomialSymbolGroup w :=
  NilpotentLieBCHGroup.map (F.realPolynomialSymbolDilation w r)

@[simp] theorem realPolynomialSymbolDilationHom_coord (w : σ → ℕ) (r : ℚ)
    (g : F.RealPolynomialSymbolGroup w) :
    (F.realPolynomialSymbolDilationHom w r g).coord = F.realPolynomialSymbolDilation w r g.coord := rfl

theorem realSymbolOfPolynomial_dilation (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (r : ℚ) (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) :
    F.realSymbolOfPolynomial b ω hF w (weightedDilation w r p) =
      F.realPolynomialSymbolDilation w r (F.realSymbolOfPolynomial b ω hF w p) := by
  apply ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ).repr.injective
  ext z
  rw [F.realPolynomialSymbolDilation_repr, F.realSymbolOfPolynomial_coordinate,
    F.realSymbolOfPolynomial_coordinate]
  simp only [coefficients_weightedDilation, map_rat_smul, Finsupp.smul_apply,
    Rat.smul_def, Rat.cast_pow]

theorem realPolynomialSymbolHom_dilation (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (r : ℚ) (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.realPolynomialSymbolHom b ω hF w
      (NilpotentLieBCHGroup.map (F.realification.adaptedWeightedDilation w r) g) =
      F.realPolynomialSymbolDilationHom w r (F.realPolynomialSymbolHom b ω hF w g) := by
  have hmap : (NilpotentLieBCHGroup.map (F.realification.adaptedWeightedDilation w r) g :
      (F.realification.adaptedPolynomialFiltration w).Group).coord =
      F.realification.adaptedWeightedDilation w r g.coord := rfl
  apply NilpotentLieBCHGroup.ext
  rw [F.realPolynomialSymbolHom_coord, F.realPolynomialSymbolDilationHom_coord,
    F.realPolynomialSymbolHom_coord, hmap]
  simp only [F.realPolynomialSymbolMap_apply, F.realification.adaptedWeightedDilation_coe]
  apply realSymbolOfPolynomial_dilation

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

def ControlledSymbolFactorization (η : L →ₗ[ℚ] ℚ) (T : σ → ℝ)
    (X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)) (p : ℝ) : Prop :=
  ∃ (m : ℕ) (E P R : F.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (W : LieSubalgebra ℚ F.AssociatedGraded) (v : ι → F.AssociatedGraded),
    0 < m ∧ (m : ℝ) ≤ Real.exp p ∧ E * P * R = X ∧
    F.SymbolSlowBound b ω hF (fun _ => 1) T (Real.exp p) E ∧
    F.SymbolRationalGrid b ω hF (fun _ => 1) m R ∧
    Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
    BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule ∧
    (∀ i j, rationalLogHeight ((F.associatedGradedBasis b ω hF).repr (v i) j) ≤ p) ∧
    (∀ x ∈ W, basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x →
      F.gradedFrequency b ω hF η x = 0) ∧
    P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF (fun _ => 1) W)

theorem ControlledSymbolFactorization.mono {η : L →ₗ[ℚ] ℚ} {T : σ → ℝ}
    {X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)} {p q : ℝ}
    (h : F.ControlledSymbolFactorization b ω hF η T X p) (hpq : p ≤ q)
    (hT : ∀ i, 0 < T i) : F.ControlledSymbolFactorization b ω hF η T X q := by
  obtain ⟨m, E, P, R, W, v, hm, hmp, hprod, hE, hR, hv, hW, hh, hη, hP⟩ := h
  exact ⟨m, E, P, R, W, v, hm, hmp.trans (Real.exp_le_exp.mpr hpq), hprod,
    F.symbolSlowBound_mono b ω hF (fun _ => 1) T hT (Real.exp_le_exp.mpr hpq) E hE,
    hR, hv, hW, (fun i j => (hh i j).trans hpq), hη, hP⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

def ControlledSymbolCompositionSpec (s C : ℕ) : Prop :=
  ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (H : ℕ) (p : ℝ) (_hH : 1 ≤ H) (_hp : 0 ≤ p)
    (_hι : (Fintype.card ι : ℝ) ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hHp : (H : ℝ) ≤ Real.exp p)
    (_hc : ∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H)
    (T : σ → ℝ) (_hT : ∀ i, 0 < T i) (η : L →ₗ[ℚ] ℚ)
    (l : ℕ) (_hl : 0 < l) (_hlp : (l : ℝ) ≤ Real.exp p)
    (A X R : F.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (_hA : F.SymbolSlowBound b ω hF (fun _ => 1) T (Real.exp p) A)
    (_hR : F.SymbolRationalGrid b ω hF (fun _ => 1) l R)
    (_hX : F.ControlledSymbolFactorization b ω hF η T X p),
    F.ControlledSymbolFactorization b ω hF η T (A * X * R) ((p + C) ^ C)

theorem exists_controlled_symbol_composition (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ControlledSymbolCompositionSpec s C := by
  obtain ⟨a, _, hslow⟩ := exists_symbol_slow_product_bound s 1 2
  obtain ⟨b, _, hgrid⟩ := exists_symbol_rational_product_bound s 2
  let P : Polynomial ℕ := Polynomial.X + (2 * Polynomial.X + Polynomial.C a) ^ a +
    (2 * Polynomial.X + Polynomial.C b) ^ b
  obtain ⟨C, hC, hfinal⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F e ω hF H p hH hp hι hσ hHp hc T hT η l hl hlp A X R hA hR hX
  have hpa : 0 ≤ (2 * p + a) ^ a := by positivity
  have hpb : 0 ≤ (2 * p + b) ^ b := by positivity
  have hbound : p + (2 * p + a) ^ a + (2 * p + b) ^ b ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hfinal p hp
  have hpC : p ≤ (p + C) ^ C := by linarith
  have haC : (2 * p + a) ^ a ≤ (p + C) ^ C := by linarith
  have hbC : (2 * p + b) ^ b ≤ (p + C) ^ C := by linarith
  have h2p : 0 ≤ 2 * p := by positivity
  have hp2 : p ≤ 2 * p := by linarith
  have he2 := Real.exp_le_exp.mpr hp2
  have he : Real.exp p ≤ Real.exp ((2 * p + 2) ^ 1) := Real.exp_le_exp.mpr (by rw [pow_one]; linarith)
  obtain ⟨m, E, Q, B, Z, v, hm, hmp, hprod, hE, hB, hv, hZ, hh, hη, hQ⟩ := hX
  have hleft := hslow F e ω hF (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
    H (2 * p) hH h2p (hι.trans hp2) (hσ.trans hp2) (hHp.trans he2) hc T hT [A, E] (by simp) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact F.symbolSlowBound_mono e ω hF (fun _ => 1) T hT he _ hA
      · exact F.symbolSlowBound_mono e ω hF (fun _ => 1) T hT he _ hE)
  have hleft' : F.SymbolSlowBound e ω hF (fun _ => 1) T (Real.exp ((2 * p + a) ^ a)) (A * E) := by
    simpa only [List.prod_cons, List.prod_nil, mul_one] using hleft
  have hdenom : ((l * m : ℕ) : ℝ) ≤ Real.exp (2 * p) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp p * Real.exp p := mul_le_mul hlp hmp (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨n, hn, hnp, _, hproducts⟩ := hgrid F e ω hF (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
    H (2 * p) hH h2p (hι.trans hp2) (hσ.trans hp2) (hHp.trans he2) hc (l * m) (Nat.mul_pos hl hm) hdenom
  have hright := hproducts [B, R] (by simp) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact F.symbolRationalGrid_mono e ω hF (fun _ => 1) hm (dvd_mul_left m l) _ hB
    · exact F.symbolRationalGrid_mono e ω hF (fun _ => 1) hl (dvd_mul_right l m) _ hR)
  have hright' : F.SymbolRationalGrid e ω hF (fun _ => 1) n (B * R) := by
    simpa only [List.prod_cons, List.prod_nil, mul_one] using hright
  refine ⟨n, A * E, Q, B * R, Z, v, hn, hnp.trans (Real.exp_le_exp.mpr hbC), ?_,
    F.symbolSlowBound_mono e ω hF (fun _ => 1) T hT (Real.exp_le_exp.mpr haC) (A * E) hleft',
    hright', hv, hZ, (fun i j => (hh i j).trans hpC), hη, hQ⟩
  calc
    (A * E) * Q * (B * R) = A * (E * Q * B) * R := by group
    _ = A * X * R := by rw [hprod]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module
open scoped BigOperators

theorem monomialScale_const_mul {σ : Type*} (S : σ → ℝ) (c : ℝ) (α : σ →₀ ℕ) :
    monomialScale (fun i => c * S i) α =
      c ^ Finsupp.weight (fun _ => 1) α * monomialScale S α := by
  classical
  simp only [monomialScale, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_one]

theorem monomialScale_le_exp_mul {σ : Type*} (S T : σ → ℝ)
    (hS : ∀ i, 0 < S i) (hT : ∀ i, 0 < T i) {q : ℝ} (hq : 0 ≤ q)
    (hST : ∀ i, T i ≤ Real.exp q * S i) (α : σ →₀ ℕ) {s : ℕ}
    (hα : Finsupp.weight (fun _ => 1) α ≤ s) :
    monomialScale T α ≤ Real.exp ((s : ℝ) * q) * monomialScale S α := by
  classical
  calc
    monomialScale T α ≤ monomialScale (fun i => Real.exp q * S i) α := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact pow_nonneg (hT i).le _
      · intro i _
        exact pow_le_pow_left₀ (hT i).le (hST i) _
    _ = Real.exp q ^ Finsupp.weight (fun _ => 1) α * monomialScale S α :=
      monomialScale_const_mul S (Real.exp q) α
    _ ≤ Real.exp q ^ s * monomialScale S α :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Real.one_le_exp hq) hα)
        (monomialScale_pos S hS α).le
    _ = Real.exp ((s : ℝ) * q) * monomialScale S α := by rw [Real.exp_nat_mul]

namespace NilpotentLieFiltration

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem symbolSlowBound_rescale (S T : σ → ℝ) (hS : ∀ i, 0 < S i) (hT : ∀ i, 0 < T i)
    {p q : ℝ} (hq : 0 ≤ q) (hST : ∀ i, Real.exp (-q) * T i ≤ S i)
    (E : F.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (hE : F.SymbolSlowBound b ω hF (fun _ => 1) S (Real.exp p) E) :
    F.SymbolSlowBound b ω hF (fun _ => 1) T (Real.exp (p + (s : ℝ) * q)) E := by
  have hratio (i : σ) : T i ≤ Real.exp q * S i := by
    calc
      T i = Real.exp q * (Real.exp (-q) * T i) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp q * S i := mul_le_mul_of_nonneg_left (hST i) (Real.exp_pos _).le
  intro z
  apply (hE z).trans
  apply (div_le_div_iff₀ (monomialScale_pos S hS z.val.1)
    (monomialScale_pos T hT z.val.1)).mpr
  have hscale := monomialScale_le_exp_mul S T hS hT hq hratio z.val.1
    (z.property.le.trans (F.adaptedBasis_weight_le_step b ω hF z.val.2))
  calc
    Real.exp p * monomialScale T z.val.1 ≤
        Real.exp p * (Real.exp ((s : ℝ) * q) * monomialScale S z.val.1) :=
      mul_le_mul_of_nonneg_left hscale (Real.exp_pos _).le
    _ = Real.exp (p + (s : ℝ) * q) * monomialScale S z.val.1 := by
      rw [Real.exp_add, mul_assoc]

theorem ControlledSymbolFactorization.rescale {η : L →ₗ[ℚ] ℚ} {S T : σ → ℝ}
    {X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)} {p q : ℝ}
    (h : F.ControlledSymbolFactorization b ω hF η S X p)
    (hS : ∀ i, 0 < S i) (hT : ∀ i, 0 < T i)
    (hq : 0 ≤ q) (hST : ∀ i, Real.exp (-q) * T i ≤ S i) :
    F.ControlledSymbolFactorization b ω hF η T X (p + (s : ℝ) * q) := by
  obtain ⟨m, E, P, R, W, v, hm, hmp, hprod, hE, hR, hv, hW, hh, hη, hP⟩ := h
  have hpq : p ≤ p + (s : ℝ) * q := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg s) hq)
  exact ⟨m, E, P, R, W, v, hm, hmp.trans (Real.exp_le_exp.mpr hpq), hprod,
    F.symbolSlowBound_rescale b ω hF S T hS hT hq hST E hE,
    hR, hv, hW, (fun i j => (hh i j).trans hpq), hη, hP⟩

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

def SymbolFactorizationIn (T : σ → ℝ)
    (X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)) (p : ℝ) (l : ℕ)
    (W : LieSubalgebra ℚ F.AssociatedGraded) : Prop :=
  ∃ E P R : F.RealPolynomialSymbolGroup (fun _ : σ => 1),
    E * P * R = X ∧ F.SymbolSlowBound b ω hF (fun _ => 1) T (Real.exp p) E ∧
    F.SymbolRationalGrid b ω hF (fun _ => 1) l R ∧
    P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF (fun _ => 1) W)

theorem ControlledSymbolFactorization.exists_in {η : L →ₗ[ℚ] ℚ} {T : σ → ℝ}
    {X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)} {p : ℝ}
    (h : F.ControlledSymbolFactorization b ω hF η T X p) :
    ∃ (l : ℕ) (W : LieSubalgebra ℚ F.AssociatedGraded) (u : ι → F.AssociatedGraded),
      0 < l ∧ (l : ℝ) ≤ Real.exp p ∧ Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule ∧
      (∀ i j, rationalLogHeight ((F.associatedGradedBasis b ω hF).repr (u i) j) ≤ p) ∧
      (∀ x ∈ W, basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x →
        F.gradedFrequency b ω hF η x = 0) ∧
      F.SymbolFactorizationIn b ω hF T X p l W := by
  obtain ⟨l, E, P, R, W, u, hl, hlp, hprod, hE, hR, hu, hW, hh, hη, hP⟩ := h
  exact ⟨l, W, u, hl, hlp, hu, hW, hh, hη, E, P, R, hprod, hE, hR, hP⟩

theorem SymbolFactorizationIn.mono {T : σ → ℝ}
    {X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)} {p q : ℝ} {l : ℕ}
    {W : LieSubalgebra ℚ F.AssociatedGraded}
    (h : F.SymbolFactorizationIn b ω hF T X p l W) (hpq : p ≤ q) (hT : ∀ i, 0 < T i) :
    F.SymbolFactorizationIn b ω hF T X q l W := by
  obtain ⟨E, P, R, hprod, hE, hR, hP⟩ := h
  exact ⟨E, P, R, hprod,
    F.symbolSlowBound_mono b ω hF (fun _ => 1) T hT (Real.exp_le_exp.mpr hpq) E hE, hR, hP⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module

theorem monomialScale_div_const {σ : Type*} (S : σ → ℝ) (c : ℝ) (α : σ →₀ ℕ) :
    monomialScale (fun i => S i / c) α =
      monomialScale S α / c ^ Finsupp.weight (fun _ => 1) α := by
  calc
    _ = monomialScale (fun i => c⁻¹ * S i) α := by
      congr 1
      funext i
      simp only [div_eq_mul_inv, mul_comm]
    _ = c⁻¹ ^ Finsupp.weight (fun _ => 1) α * monomialScale S α := monomialScale_const_mul S c⁻¹ α
    _ = _ := by rw [inv_pow, div_eq_mul_inv, mul_comm]

namespace NilpotentLieFiltration

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem symbolRationalGrid_dilation_ratio (w : σ → ℕ) (D d : ℕ) (a : ℤ) (hd : 0 < d)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolRationalGrid b ω hF w D g) :
    F.SymbolRationalGrid b ω hF w (D * d ^ s)
      (F.realPolynomialSymbolDilationHom w ((a : ℚ) / d) g) := by
  change (fun z => ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ).repr
    (F.realPolynomialSymbolDilationHom w ((a : ℚ) / d) g).coord z) ∈ _
  simp_rw [F.realPolynomialSymbolDilationHom_coord, F.realPolynomialSymbolDilation_repr,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  exact realDenominatorGrid_rational_power_scale (fun z : SymbolBasisIndex w ω => Finsupp.weight w z.val.1)
    D d s a hd (fun z => z.property.le.trans (F.adaptedBasis_weight_le_step b ω hF z.val.2)) _ hg

theorem symbolSlowBound_dilation_inverse_scale (S : σ → ℝ) (hS : ∀ i, 0 < S i)
    (p : ℝ) (r : ℚ) (hr : r ≠ 0) (E : F.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (hE : F.SymbolSlowBound b ω hF (fun _ => 1) S (Real.exp p) E) :
    F.SymbolSlowBound b ω hF (fun _ => 1) (fun i => S i / |(r : ℝ)|) (Real.exp p)
      (F.realPolynomialSymbolDilationHom (fun _ => 1) r E) := by
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have habs : 0 < |(r : ℝ)| := abs_pos.mpr hrR
  intro z
  rw [F.realPolynomialSymbolDilationHom_coord, F.realPolynomialSymbolDilation_repr, abs_mul, abs_pow]
  apply (mul_le_mul_of_nonneg_left (hE z) (pow_nonneg habs.le _)).trans_eq
  rw [monomialScale_div_const]
  field_simp [(monomialScale_pos S hS z.val.1).ne', habs.ne']

theorem symbolSlowBound_dilation_physical (S T : σ → ℝ)
    (hS : ∀ i, 0 < S i) (hT : ∀ i, 0 < T i) (p q : ℝ) (hq : 0 ≤ q)
    (r : ℚ) (hr : r ≠ 0)
    (hphysical : ∀ i, Real.exp (-q) * (|(r : ℝ)| * T i) ≤ S i)
    (E : F.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (hE : F.SymbolSlowBound b ω hF (fun _ => 1) S (Real.exp p) E) :
    F.SymbolSlowBound b ω hF (fun _ => 1) T (Real.exp (p + (s : ℝ) * q))
      (F.realPolynomialSymbolDilationHom (fun _ => 1) r E) := by
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have habs : 0 < |(r : ℝ)| := abs_pos.mpr hrR
  have hscaled := F.symbolSlowBound_dilation_inverse_scale b ω hF S hS p r hr E hE
  apply F.symbolSlowBound_rescale b ω hF (fun i => S i / |(r : ℝ)|) T
    (fun i => div_pos (hS i) habs) hT hq _ _ hscaled
  intro i
  apply (le_div_iff₀ habs).mpr
  calc
    Real.exp (-q) * T i * |(r : ℝ)| = Real.exp (-q) * (|(r : ℝ)| * T i) := by ring
    _ ≤ S i := hphysical i

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

def SymbolFastIn {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (w : σ → ℕ)
    (U : LieSubalgebra ℚ (F.PolynomialSymbol w)) (g : F.RealPolynomialSymbolGroup w) : Prop :=
  g.coord ∈ realificationLieSubalgebra U

theorem SymbolFactorizationIn.exists_fast_factors {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    {T : σ → ℝ} {X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)} {p : ℝ} {l : ℕ}
    {W : LieSubalgebra ℚ F.AssociatedGraded}
    (h : F.SymbolFactorizationIn b ω hF T X p l W) :
    ∃ E P R : F.RealPolynomialSymbolGroup (fun _ : σ => 1),
      E * P * R = X ∧ F.SymbolSlowBound b ω hF (fun _ => 1) T (Real.exp p) E ∧
      F.SymbolRationalGrid b ω hF (fun _ => 1) l R ∧
      F.SymbolFastIn (fun _ => 1) (F.symbolPointwiseSubalgebra b ω hF (fun _ => 1) W) P := h

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RationalCentralCircle
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d)

noncomputable def rationalDirectionPeriod (v : L) : ℕ :=
  D.grid * arrayDenominator (D.basis.equivFun v)

theorem rationalDirectionPeriod_pos (v : L) : 0 < D.rationalDirectionPeriod v :=
  Nat.mul_pos D.grid_pos (arrayDenominator_pos _)

theorem rationalDirectionPeriod_mem_lattice (v : L) :
    (⟨(D.rationalDirectionPeriod v : ℚ) • v⟩ : D.filtration.Group) ∈ D.lattice := by
  have hc : D.basis.equivFun ((D.rationalDirectionPeriod v : ℚ) • v) ∈
      scaledIntegerGrid D.grid := by
    refine ⟨clearedArray (D.basis.equivFun v), ?_⟩
    rw [map_smul]
    ext i
    change (D.rationalDirectionPeriod v : ℚ) * D.basis.equivFun v i =
      (D.grid : ℚ) * (clearedArray (D.basis.equivFun v) i : ℚ)
    rw [clearedArray_cast]
    simp only [rationalDirectionPeriod, Nat.cast_mul, mul_assoc]
  have h := D.inner_grid hc
  change (⟨D.basis.equivFun.symm (D.basis.equivFun
    ((D.rationalDirectionPeriod v : ℚ) • v))⟩ : D.filtration.Group) ∈ D.lattice at h
  simpa only [LinearEquiv.symm_apply_apply] using h

noncomputable def periodicRealDirection (v : L) : ℝ ⊗[ℚ] L :=
  rationalLieInclusion ((D.rationalDirectionPeriod v : ℚ) • v)

theorem periodicRealDirection_eq (v : L) :
    D.periodicRealDirection v = (D.rationalDirectionPeriod v : ℝ) • rationalLieInclusion v := by
  simp only [periodicRealDirection, Nat.cast_smul_eq_nsmul, map_nsmul]

theorem periodicRealDirection_mem_lattice (v : L) :
    (⟨D.periodicRealDirection v⟩ : D.RealGroup) ∈ D.realLattice := by
  exact Subgroup.mem_map.mpr ⟨⟨(D.rationalDirectionPeriod v : ℚ) • v⟩,
    D.rationalDirectionPeriod_mem_lattice v, rfl⟩

theorem periodicRealDirection_central (v : L) (hv : v ∈ D.filtration.layer s)
    (w : ℝ ⊗[ℚ] L) : ⁅D.periodicRealDirection v, w⁆ = 0 := by
  rw [D.periodicRealDirection_eq, smul_lie,
    rationalLieInclusion_central v (D.filtration.top_layer_central hv), smul_zero]

theorem periodicRealDirection_mem_top (v : L) (hv : v ∈ D.filtration.layer s) :
    (⟨D.periodicRealDirection v⟩ : D.RealGroup) ∈ D.filtration.realification.subgroup s := by
  change (1 : ℝ) ⊗ₜ[ℚ] ((D.rationalDirectionPeriod v : ℚ) • v) ∈
    (D.filtration.layer s).baseChange ℝ
  exact Submodule.tmul_mem_baseChange_of_mem 1 ((D.filtration.layer s).smul_mem _ hv)

theorem periodicRealDirection_span {ι : Type*} (v : ι → L) :
    Submodule.span ℝ (Set.range (fun i => D.periodicRealDirection (v i))) =
      Submodule.span ℝ (Set.range (fun i => rationalLieInclusion (v i))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change D.periodicRealDirection (v i) ∈ _
    rw [D.periodicRealDirection_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have h := Submodule.smul_mem
      (Submodule.span ℝ (Set.range (fun i => D.periodicRealDirection (v i))))
      (D.rationalDirectionPeriod (v i) : ℝ)⁻¹ (Submodule.subset_span ⟨i, rfl⟩)
    change (D.rationalDirectionPeriod (v i) : ℝ)⁻¹ • D.periodicRealDirection (v i) ∈ _ at h
    rw [D.periodicRealDirection_eq, smul_smul, inv_mul_cancel₀, one_smul] at h
    · exact h
    · exact_mod_cast (D.rationalDirectionPeriod_pos (v i)).ne'

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d)
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

noncomputable def centralRationalCircle (v : L) (hv : v ∈ D.filtration.layer s) :
    let := D.metricSpace
    IsometricCircleAction D.Space := by
  let := D.metricSpace
  exact centralBCHCircleAction (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (D.periodicRealDirection v)
    (D.periodicRealDirection_central v hv) (D.periodicRealDirection_mem_lattice v)

theorem centralRationalCircle_act_coe (v : L) (hv : v ∈ D.filtration.layer s)
    (r : ℝ) (x : D.Space) :
    let := D.metricSpace
    (D.centralRationalCircle v hv).act (r : CircleFourier.Circle) x =
      realBCHLine (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.periodicRealDirection v) r • x := by
  let := D.metricSpace
  exact centralBCHCircleAction_act_coe (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (D.periodicRealDirection v)
    (D.periodicRealDirection_central v hv) (D.periodicRealDirection_mem_lattice v) r x

theorem centralRationalCircle_commutes (v w : L)
    (hv : v ∈ D.filtration.layer s) (hw : w ∈ D.filtration.layer s) :
    let := D.metricSpace
    (D.centralRationalCircle v hv).Commutes (D.centralRationalCircle w hw) := by
  let := D.metricSpace
  exact centralBCHCircleAction_commutes (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 (D.periodicRealDirection v) (D.periodicRealDirection w)
    (D.periodicRealDirection_central v hv) (D.periodicRealDirection_central w hw)
    (D.periodicRealDirection_mem_lattice v) (D.periodicRealDirection_mem_lattice w)

theorem exists_centralRationalCircle_frequency (v : L) (hv : v ∈ D.filtration.layer s)
    (eta : L →ₗ[ℚ] ℚ) (f : D.Space → ℂ)
    (hf : ∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
      f (z • x) = character ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) * f x) :
    let := D.metricSpace
    ∃ n : ℤ,
      (∀ t x, f ((D.centralRationalCircle v hv).act t x) = character (n • t) * f x) ∧
      (eta v = 0 → n = 0) := by
  classical
  let := D.metricSpace
  by_cases hz : ∀ x, f x = 0
  · exact ⟨0, fun t x => by simp [hz], fun _ => rfl⟩
  push Not at hz
  obtain ⟨n, hn⟩ := vertical_frequency_integral_on_lattice D.filtration D.realLattice eta f hf hz
    (⟨D.periodicRealDirection v⟩ : D.RealGroup)
    (D.periodicRealDirection_mem_top v hv) (D.periodicRealDirection_mem_lattice v)
  refine ⟨n, ?_, ?_⟩
  · intro t x
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [D.centralRationalCircle_act_coe]
    have hr : realBCHLine (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.periodicRealDirection v) r ∈ D.filtration.realification.subgroup s := by
      change r • D.periodicRealDirection v ∈ D.filtration.realLayer s
      exact (D.filtration.realLayer s).smul_mem r (D.periodicRealDirection_mem_top v hv)
    rw [hf _ hr]
    apply congrArg (fun z : CircleFourier.Circle => character z * f x)
    change ((realifyFunctional eta (r • D.periodicRealDirection v) : ℝ) : CircleFourier.Circle) =
      n • (r : CircleFourier.Circle)
    rw [map_smul, hn, ← AddCircle.coe_zsmul]
    congr 1
    simp only [smul_eq_mul, zsmul_eq_mul, mul_comm]
  · intro heta
    have hzero : realifyFunctional eta (D.periodicRealDirection v) = 0 := by
      simp [periodicRealDirection, realifyFunctional_tmul, heta]
    have hn0 : (n : ℝ) = 0 := hn.symm.trans hzero
    exact_mod_cast hn0

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SimultaneousSymbolSplitting
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem symbolSlowBound_one (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M) :
    F.SymbolSlowBound b ω hlayers w T M 1 := by
  intro z
  change |((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr 0 z| ≤ _
  simp only [map_zero, Finsupp.zero_apply, abs_zero]
  exact div_nonneg hM (monomialScale_pos T hT z.val.1).le

theorem symbolRationalGrid_one (l : ℕ) : F.SymbolRationalGrid b ω hlayers w l 1 := by
  change (fun z => ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr 0 z) ∈ realDenominatorGrid l
  have hzero : (fun z => ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr 0 z) =
      (0 : SymbolBasisIndex w ω → ℝ) := by
    funext z
    simp only [map_zero, Finsupp.zero_apply, Pi.zero_apply]
  rw [hzero]
  exact realDenominatorGrid_zero l

theorem realSymbolGradeQuotientHom_first (g : F.RealPolynomialSymbolGroup w) :
    F.realSymbolGradeQuotientHom w 1 g = 1 := by
  apply NilpotentLieBCHGroup.ext
  apply (lieQuotientMap_eq_zero ((F.polynomialSymbolFiltration w).realification.layerIdeal 1) _).mpr
  change g.coord ∈ (F.polynomialSymbolFiltration w).realification.layer 1
  rw [(F.polynomialSymbolFiltration w).realification.one_eq_top]
  exact Submodule.mem_top

theorem realSymbolGradeQuotient_mem_terminal_iff
    (U : LieSubalgebra ℚ (F.PolynomialSymbol w)) (g : F.RealPolynomialSymbolGroup w) :
    F.realSymbolGradeQuotientHom w (s + 1) g ∈
      (NilpotentLieBCHGroup.realificationSubgroup
        (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) U).map
        (F.realSymbolGradeQuotientHom w (s + 1)) ↔ g.coord ∈ realificationLieSubalgebra U := by
  rw [F.realSymbolGradeQuotient_mem_iff w U (s + 1) g,
    (F.polynomialSymbolFiltration w).realification.terminal, sup_bot_eq]
  rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_controlled_terminal_symbol_comparison (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ L : Type*} [Fintype σ] [Fintype ι] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (U : LieSubalgebra ℚ (F.PolynomialSymbol w)) (v : κ → F.PolynomialSymbol w),
      Submodule.span ℚ (Set.range v) = U.toSubmodule →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      (∀ i z, RationalHeightLE ((F.polynomialSymbolBasis b ω hlayers w).repr (v i) z) H) →
      ∀ T : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ T i) →
      ∀ E P R E' P' R' : F.RealPolynomialSymbolGroup w,
      P.coord ∈ realificationLieSubalgebra U →
      P'.coord ∈ realificationLieSubalgebra U →
      E * P * R = E' * P' * R' →
      F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) E →
      F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) E' →
      F.SymbolRationalGrid b ω hlayers w l R →
      F.SymbolRationalGrid b ω hlayers w l R' →
      (E⁻¹ * E').coord ∈ realificationLieSubalgebra U ∧
        (R' * R⁻¹).coord ∈ realificationLieSubalgebra U := by
  obtain ⟨C, hC, hcompare⟩ := exists_controlled_symbol_comparison_mod_layer s a
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L _ _ _ _ _ F b ω hlayers w hw U v hspan H l p hH hl hp
    hι hσ hκ hHp hlp hb hv T hT E P R E' P' R' hP hP' heq hE hE' hR hR'
  have hresult := hcompare F b ω hlayers w hw U v hspan H l p hH hl hp
    hι hσ hκ hHp hlp hb hv T hT (s + 1) le_rfl E P R E' P' R'
    ((F.realSymbolGradeQuotient_mem_terminal_iff w U P).mpr hP)
    ((F.realSymbolGradeQuotient_mem_terminal_iff w U P').mpr hP')
    (congrArg (F.realSymbolGradeQuotientHom w (s + 1)) heq) hE hE' hR hR'
  exact ⟨(F.realSymbolGradeQuotient_mem_terminal_iff w U (E⁻¹ * E')).mp hresult.1,
    (F.realSymbolGradeQuotient_mem_terminal_iff w U (R' * R⁻¹)).mp hresult.2⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_simultaneous_symbol_extension (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ η L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype η]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (U : η → LieSubalgebra ℚ (F.PolynomialSymbol w)) (v : η → κ → F.PolynomialSymbol w),
      (∀ j, Submodule.span ℚ (Set.range (v j)) = (U j).toSubmodule) →
      (∀ j, BasisBlockInvariant (F.polynomialSymbolBasis b ω hlayers w)
        (fun z => z.val.1) (U j).toSubmodule) →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card κ : ℝ) ≤ p → (Fintype.card η : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      (∀ j i z, RationalHeightLE ((F.polynomialSymbolBasis b ω hlayers w).repr (v j i) z) H) →
      ∀ T : σ → ℝ, (∀ i, Real.exp ((p + 2) ^ C) ≤ T i) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧ l ∣ m ∧
        ∀ k : ℕ, k ≤ s → ∀ (X E₀ R₀ : F.RealPolynomialSymbolGroup w)
          (E P R : η → F.RealPolynomialSymbolGroup w),
        (∀ j, E j * P j * R j = X) →
        (∀ j, (P j).coord ∈ realificationLieSubalgebra (U j)) →
        F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) E₀ →
        (∀ j, F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) (E j)) →
        F.SymbolRationalGrid b ω hlayers w l R₀ →
        (∀ j, F.SymbolRationalGrid b ω hlayers w l (R j)) →
        (∀ j, F.realSymbolGradeQuotientHom w k (E₀⁻¹ * X * R₀⁻¹) ∈
          (NilpotentLieBCHGroup.realificationSubgroup
            (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) (U j)).map
            (F.realSymbolGradeQuotientHom w k)) →
        ∃ E₁ R₁ : F.RealPolynomialSymbolGroup w,
          F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ C)) E₁ ∧
          F.SymbolRationalGrid b ω hlayers w m R₁ ∧
          F.realSymbolGradeQuotientHom w k E₁ = F.realSymbolGradeQuotientHom w k E₀ ∧
          F.realSymbolGradeQuotientHom w k R₁ = F.realSymbolGradeQuotientHom w k R₀ ∧
          ∀ j, F.realSymbolGradeQuotientHom w (k + 1) (E₁⁻¹ * X * R₁⁻¹) ∈
            (NilpotentLieBCHGroup.realificationSubgroup
              (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) (U j)).map
              (F.realSymbolGradeQuotientHom w (k + 1)) := by
  obtain ⟨c₀, _, hreset⟩ := exists_symbol_reset_from_common_quotient s a
  obtain ⟨c₁, _, hslowprod⟩ := exists_symbol_slow_product_bound s 1 2
  obtain ⟨c₂, _, hratprod⟩ := exists_symbol_rational_product_bound s 2
  obtain ⟨c₃, _, hcommon⟩ := exists_common_symbol_grade_corrections s 1
  obtain ⟨c₄, _, hstep⟩ := exists_controlled_symbol_grade_step s 1
  obtain ⟨C, hC, hbudget⟩ := exists_symbol_extension_budget a c₀ c₁ c₂ c₃ c₄
  refine ⟨C, hC, ?_⟩
  intro σ ι κ η L _ _ _ _ _ _ F b ω hlayers w hw U v hspan hblock H l p hH hl hp
    hι hσ hκ hη hHp hlp hb hv T hT
  let q₁ : ℝ := (p + c₀) ^ c₀ + (p + 2) ^ a + p + 2
  let q₂ : ℝ := (q₁ + c₁) ^ c₁ + (q₁ + c₂) ^ c₂ + q₁ + 2
  let q₃ : ℝ := (q₂ + c₃) ^ c₃ + q₂ + 2
  have h₀ : 0 ≤ (p + c₀) ^ c₀ := by positivity
  have ha : 0 ≤ (p + 2) ^ a := by positivity
  have hq₁ : 0 ≤ q₁ := by dsimp [q₁]; positivity
  have hp₁ : p ≤ q₁ := by dsimp [q₁]; linarith
  have hreset₁ : (p + c₀) ^ c₀ ≤ q₁ := by dsimp [q₁]; linarith
  have ha₁ : (p + 2) ^ a ≤ q₁ := by dsimp [q₁]; linarith
  have hs₁ : 0 ≤ (q₁ + c₁) ^ c₁ := by positivity
  have hr₁ : 0 ≤ (q₁ + c₂) ^ c₂ := by positivity
  have hq₂ : 0 ≤ q₂ := by dsimp [q₂]; positivity
  have h₁₂ : q₁ ≤ q₂ := by dsimp [q₂]; linarith
  have hs₂ : (q₁ + c₁) ^ c₁ ≤ q₂ := by dsimp [q₂]; linarith
  have hr₂ : (q₁ + c₂) ^ c₂ ≤ q₂ := by dsimp [q₂]; linarith
  have hc₂ : 0 ≤ (q₂ + c₃) ^ c₃ := by positivity
  have hq₃ : 0 ≤ q₃ := by dsimp [q₃]; positivity
  have h₂₃ : q₂ ≤ q₃ := by dsimp [q₃]; linarith
  have hc₃ : (q₂ + c₃) ^ c₃ ≤ q₃ := by dsimp [q₃]; linarith
  have hp₂ : p ≤ q₂ := hp₁.trans h₁₂
  have hp₃ : p ≤ q₃ := hp₂.trans h₂₃
  have hf : 0 ≤ (q₃ + c₄) ^ c₄ := by positivity
  have htotal : (p + c₀) ^ c₀ + (q₂ + c₃) ^ c₃ + (q₃ + c₄) ^ c₄ ≤ (p + 2) ^ C := hbudget p hp
  have hcut₀ : (p + c₀) ^ c₀ ≤ (p + 2) ^ C :=
    (le_add_of_nonneg_right hc₂).trans ((le_add_of_nonneg_right hf).trans htotal)
  have hcut₃ : (q₂ + c₃) ^ c₃ ≤ (p + 2) ^ C :=
    (le_add_of_nonneg_left h₀).trans ((le_add_of_nonneg_right hf).trans htotal)
  have hfinal : (q₃ + c₄) ^ c₄ ≤ (p + 2) ^ C :=
    (le_add_of_nonneg_left (add_nonneg h₀ hc₂)).trans htotal
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  let : Fintype (SymbolBasisIndex w ω) :=
    symbolBasisIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hlayers)
  have hgraded (j : η) : BasisGradedSubmodule (F.polynomialSymbolBasis b ω hlayers w)
      (fun z => ω z.val.2) (U j).toSubmodule := by
    have heq : (fun z : SymbolBasisIndex w ω => ω z.val.2) = (fun z => Finsupp.weight w z.val.1) :=
      funext (fun z => z.property.symm)
    rw [heq]
    exact (hblock j).graded _ _ _ (Finsupp.weight w)
  obtain ⟨m₁, hm₁, hm₁p, hlm₁, hresetm⟩ := hreset F b ω hlayers w hw H l p hH hl hp hι hσ hκ hHp hlp hb
    T (fun i => (Real.exp_le_exp.mpr hcut₀).trans (hT i))
  obtain ⟨m₂, hm₂, hm₂p, hm₁m₂, hproductsm⟩ := hratprod F b ω hlayers w hw H q₁ hH hq₁
    (hι.trans hp₁) (hσ.trans hp₁) (hHp.trans (Real.exp_le_exp.mpr hp₁)) hb m₁ hm₁
    (hm₁p.trans (Real.exp_le_exp.mpr hreset₁))
  obtain ⟨m₃, hm₃, hm₃p, hm₂m₃, hcommonm⟩ := hcommon F b ω hlayers w hw U v hspan hblock H m₂ q₂
    hH hm₂ hq₂ (hι.trans hp₂) (hσ.trans hp₂) (hκ.trans hp₂) (hη.trans hp₂)
    (hHp.trans (Real.exp_le_exp.mpr hp₂)) (hm₂p.trans (Real.exp_le_exp.mpr hr₂)) hv
    T (fun i => (Real.exp_le_exp.mpr hcut₃).trans (hT i))
  obtain ⟨m₄, hm₄, hm₄p, hm₃m₄, hstepm⟩ := hstep F b ω hlayers w hw H m₃ q₃ hH hm₃ hq₃
    (hι.trans hp₃) (hσ.trans hp₃) (hHp.trans (Real.exp_le_exp.mpr hp₃))
    (hm₃p.trans (Real.exp_le_exp.mpr hc₃)) hb T hTpos
  have hlm₃ : l ∣ m₃ := hlm₁.trans (hm₁m₂.trans hm₂m₃)
  refine ⟨m₄, hm₄, hm₄p.trans (Real.exp_le_exp.mpr hfinal), hlm₃.trans hm₃m₄, ?_⟩
  intro k hk X E₀ R₀ E P R hX hP hE₀ hE hR₀ hR hY
  let Y := E₀⁻¹ * X * R₀⁻¹
  let A₀ := fun j => F.truncateRealSymbol b ω hlayers w k (E₀⁻¹ * E j)
  let D₀ := fun j => F.truncateRealSymbol b ω hlayers w k (R j * R₀⁻¹)
  let E' := fun j => E j * (A₀ j)⁻¹
  let P' := fun j => A₀ j * P j * D₀ j
  let R' := fun j => (D₀ j)⁻¹ * R j
  have hdata (j : η) : E' j * P' j * R' j = X ∧
      (P' j).coord ∈ realificationLieSubalgebra (U j) ∧
      F.realSymbolGradeQuotientHom w k (E' j) = F.realSymbolGradeQuotientHom w k E₀ ∧
      F.realSymbolGradeQuotientHom w k (R' j) = F.realSymbolGradeQuotientHom w k R₀ ∧
      F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + c₀) ^ c₀)) (E' j) ∧
      F.SymbolRationalGrid b ω hlayers w m₁ (R' j) := by
    have hprod : E₀ * Y * R₀ = E j * P j * R j := by
      calc
        E₀ * Y * R₀ = X := by dsimp [Y]; group
        _ = E j * P j * R j := (hX j).symm
    obtain ⟨hprod', hmid, hEq, hRq, hslow, hgrid⟩ := hresetm (U j) (v j) (hspan j) (hgraded j) (hv j)
      k (by omega) (E j) (P j) (R j) E₀ Y R₀ (hP j) (hY j)
      (congrArg (F.realSymbolGradeQuotientHom w k) hprod) (hE j) hE₀ (hR j) hR₀
    exact ⟨hprod'.trans (hX j), hmid, hEq, hRq, hslow, hgrid⟩
  let A := fun j => E₀⁻¹ * E' j
  let D := fun j => R' j * R₀⁻¹
  have hAs (j : η) : F.SymbolSlowBound b ω hlayers w T (Real.exp ((q₁ + c₁) ^ c₁)) (A j) := by
    have hi : ∀ g ∈ [E₀⁻¹, E' j], F.SymbolSlowBound b ω hlayers w T (Real.exp ((q₁ + 2) ^ 1)) g := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · apply (F.symbolSlowBound_inv_iff b ω hlayers w T _ _).mpr
        exact F.symbolSlowBound_mono b ω hlayers w T hTpos
          (Real.exp_le_exp.mpr (by simpa only [pow_one] using ha₁.trans (le_add_of_nonneg_right (by norm_num)))) _ hE₀
      · exact F.symbolSlowBound_mono b ω hlayers w T hTpos
          (Real.exp_le_exp.mpr (by simpa only [pow_one] using hreset₁.trans (le_add_of_nonneg_right (by norm_num)))) _
          (hdata j).2.2.2.2.1
    simpa only [List.prod_cons, List.prod_nil, mul_one] using hslowprod F b ω hlayers w hw H q₁ hH hq₁
      (hι.trans hp₁) (hσ.trans hp₁) (hHp.trans (Real.exp_le_exp.mpr hp₁)) hb T hTpos [E₀⁻¹, E' j] (by simp) hi
  have hDg (j : η) : F.SymbolRationalGrid b ω hlayers w m₂ (D j) := by
    have hi : ∀ g ∈ [R' j, R₀⁻¹], F.SymbolRationalGrid b ω hlayers w m₁ g := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact (hdata j).2.2.2.2.2
      · exact F.symbolRationalGrid_inv b ω hlayers w m₁ (F.symbolRationalGrid_mono b ω hlayers w hl hlm₁ _ hR₀)
    simpa only [List.prod_cons, List.prod_nil, mul_one] using hproductsm [R' j, R₀⁻¹] (by simp) hi
  let π := basisGradeProjection ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ) (fun z => ω z.val.2) k
  have hlin (j : η) : π Y.coord - π (A j).coord - π (D j).coord ∈ realificationLieSubalgebra (U j) := by
    have h := F.symbol_current_grade_residual_mem b ω hlayers w (U j) (hgraded j) k
      (E' j) (P' j) (R' j) E₀ R₀ (hdata j).2.1 (hdata j).2.2.1.symm (hdata j).2.2.2.1
    change π (E₀⁻¹ * (E' j * P' j * R' j) * R₀⁻¹).coord - π (A j).coord - π (D j).coord ∈ _ at h
    rw [(hdata j).1] at h
    exact h
  obtain ⟨Ac, Dc, hAc, hDc, hAcs, hDcg, hres⟩ := hcommonm k Y.coord A D
    (fun j => F.symbolSlowBound_mono b ω hlayers w T hTpos
      (Real.exp_le_exp.mpr (by simpa only [pow_one] using hs₂.trans (le_add_of_nonneg_right (by norm_num)))) _ (hAs j))
    hDg hlin
  obtain ⟨_, hEq, hRq, hnext, hslow, hgrid⟩ := hstepm U hgraded k X E₀ R₀ Ac Dc hY hAc hDc hres
    (F.symbolSlowBound_mono b ω hlayers w T hTpos
      (Real.exp_le_exp.mpr (by simpa only [pow_one] using
        ((ha₁.trans (h₁₂.trans h₂₃)).trans (le_add_of_nonneg_right (by norm_num))))) _ hE₀)
    (F.symbolSlowBound_mono b ω hlayers w T hTpos
      (Real.exp_le_exp.mpr (by simpa only [pow_one] using hc₃.trans (le_add_of_nonneg_right (by norm_num)))) _ hAcs)
    (F.symbolRationalGrid_mono b ω hlayers w hl hlm₃ _ hR₀) hDcg
  refine ⟨E₀ * Ac, Dc * R₀, F.symbolSlowBound_mono b ω hlayers w T hTpos
    (Real.exp_le_exp.mpr hfinal) _ hslow, hgrid, hEq, hRq, ?_⟩
  intro j
  have hnorm : (E₀ * Ac)⁻¹ * X * (Dc * R₀)⁻¹ = Ac⁻¹ * (E₀⁻¹ * X * R₀⁻¹) * Dc⁻¹ := by group
  rw [hnorm]
  exact hnext j

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_simultaneous_symbol_splitting (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ η L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype η]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (U : η → LieSubalgebra ℚ (F.PolynomialSymbol w)) (v : η → κ → F.PolynomialSymbol w),
      (∀ j, Submodule.span ℚ (Set.range (v j)) = (U j).toSubmodule) →
      (∀ j, BasisBlockInvariant (F.polynomialSymbolBasis b ω hlayers w)
        (fun z => z.val.1) (U j).toSubmodule) →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card κ : ℝ) ≤ p → (Fintype.card η : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      (∀ j i z, RationalHeightLE ((F.polynomialSymbolBasis b ω hlayers w).repr (v j i) z) H) →
      ∀ T : σ → ℝ, (∀ i, Real.exp ((p + 2) ^ C) ≤ T i) →
      ∀ (X : F.RealPolynomialSymbolGroup w) (E P R : η → F.RealPolynomialSymbolGroup w),
      (∀ j, E j * P j * R j = X) →
      (∀ j, (P j).coord ∈ realificationLieSubalgebra (U j)) →
      (∀ j, F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) (E j)) →
      (∀ j, F.SymbolRationalGrid b ω hlayers w l (R j)) →
      ∃ (m : ℕ) (E₀ P₀ R₀ : F.RealPolynomialSymbolGroup w),
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧ l ∣ m ∧
        E₀ * P₀ * R₀ = X ∧
        P₀.coord ∈ realificationLieSubalgebra (⨅ j, U j) ∧
        F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ C)) E₀ ∧
        F.SymbolRationalGrid b ω hlayers w m R₀ := by
  obtain ⟨K, hK, hextend⟩ := exists_simultaneous_symbol_extension s 1
  let C := max 2 ((a + 4) * budgetDepthExponent K s)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro σ ι κ η L _ _ _ _ _ _ F b ω hlayers w hw U v hspan hblock H l p hH hl hp
    hι hσ hκ hη hHp hlp hb hv T hT X E P R hX hP hE hR
  let q₀ : ℝ := (p + 2) ^ a + p
  let Q := iteratedPowerBudget K q₀
  have hq₀ : 0 ≤ q₀ := by dsimp [q₀]; positivity
  have hp₀ : p ≤ q₀ := le_add_of_nonneg_left (by positivity)
  have ha₀ : (p + 2) ^ a ≤ q₀ := le_add_of_nonneg_right hp
  have hK₁ : 1 ≤ K := by omega
  have hQnonneg : ∀ n, 0 ≤ Q n := iteratedPowerBudget_nonneg K hq₀
  have hQmono : Monotone Q := iteratedPowerBudget_monotone hK₁ hq₀
  have hpQ (n : ℕ) : p ≤ Q n := hp₀.trans (iteratedPowerBudget_ge hK₁ hq₀ n)
  have haQ (n : ℕ) : (p + 2) ^ a ≤ Q n := ha₀.trans (iteratedPowerBudget_ge hK₁ hq₀ n)
  have hstart : q₀ ≤ (p + 2) ^ (a + 2) := by
    have hbase : 1 ≤ p + 2 := by linarith
    have hpow : (p + 2) ^ a ≤ (p + 2) ^ (a + 1) := pow_le_pow_right₀ hbase (by omega)
    have hpp : p ≤ (p + 2) ^ (a + 1) := le_power_budget hp (by omega)
    calc
      q₀ ≤ (p + 2) ^ (a + 1) + (p + 2) ^ (a + 1) := add_le_add hpow hpp
      _ = 2 * (p + 2) ^ (a + 1) := by ring
      _ ≤ (p + 2) * (p + 2) ^ (a + 1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (p + 2) ^ (a + 2) := (pow_succ' (p + 2) (a + 1)).symm
  have hQfinal : Q s ≤ (p + 2) ^ C := by
    have hbound := polynomial_budget_comp hp hq₀ (a + 2) (budgetDepthExponent K s)
      hstart (iteratedPowerBudget_le_power K hq₀ s)
    apply hbound.trans
    apply pow_le_pow_right₀ (by linarith : 1 ≤ p + 2)
    exact le_max_right _ _
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  have hTstage (n : ℕ) (hn : n < s) : ∀ i, Real.exp ((Q n + 2) ^ K) ≤ T i := by
    intro i
    apply (Real.exp_le_exp.mpr ?_).trans (hT i)
    change Q (n + 1) ≤ (p + 2) ^ C
    exact (hQmono (by omega)).trans hQfinal
  have hind : ∀ n : ℕ, n ≤ s →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (Q n) ∧ l ∣ m ∧
        ∃ E₀ R₀ : F.RealPolynomialSymbolGroup w,
          F.SymbolSlowBound b ω hlayers w T (Real.exp (Q n)) E₀ ∧
          F.SymbolRationalGrid b ω hlayers w m R₀ ∧
          ∀ j, F.realSymbolGradeQuotientHom w (n + 1) (E₀⁻¹ * X * R₀⁻¹) ∈
            (NilpotentLieBCHGroup.realificationSubgroup
              (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) (U j)).map
              (F.realSymbolGradeQuotientHom w (n + 1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨l, hl, hlp.trans (Real.exp_le_exp.mpr (hpQ 0)), dvd_refl l, 1, 1,
        F.symbolSlowBound_one b ω hlayers w T hTpos (Real.exp_nonneg _),
        F.symbolRationalGrid_one b ω hlayers w l, ?_⟩
      intro j
      rw [F.realSymbolGradeQuotientHom_first w]
      exact Subgroup.one_mem _
    | succ n ih =>
      intro hn
      obtain ⟨m, hm, hmp, hlm, E₀, R₀, hE₀, hR₀, hY⟩ := ih (by omega)
      obtain ⟨m', hm', hmp', hmm', hstep⟩ := hextend F b ω hlayers w hw U v hspan hblock H m (Q n)
        hH hm (hQnonneg n) (hι.trans (hpQ n)) (hσ.trans (hpQ n)) (hκ.trans (hpQ n)) (hη.trans (hpQ n))
        (hHp.trans (Real.exp_le_exp.mpr (hpQ n))) hmp hb hv T (hTstage n (by omega))
      have hEn : F.SymbolSlowBound b ω hlayers w T (Real.exp ((Q n + 2) ^ 1)) E₀ :=
        F.symbolSlowBound_mono b ω hlayers w T hTpos
          (Real.exp_le_exp.mpr (by simpa only [pow_one] using
            (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2) : Q n ≤ Q n + 2))) _ hE₀
      have hEi : ∀ j, F.SymbolSlowBound b ω hlayers w T (Real.exp ((Q n + 2) ^ 1)) (E j) := by
        intro j
        apply F.symbolSlowBound_mono b ω hlayers w T hTpos _ _ (hE j)
        apply Real.exp_le_exp.mpr
        simpa only [pow_one] using (haQ n).trans (le_add_of_nonneg_right (by norm_num))
      have hRi : ∀ j, F.SymbolRationalGrid b ω hlayers w m (R j) :=
        fun j => F.symbolRationalGrid_mono b ω hlayers w hl hlm _ (hR j)
      obtain ⟨E₁, R₁, hE₁, hR₁, _, _, hY₁⟩ := hstep (n + 1) hn X E₀ R₀ E P R hX hP hEn hEi hR₀ hRi hY
      exact ⟨m', hm', hmp', hlm.trans hmm', E₁, R₁, hE₁, hR₁, hY₁⟩
  obtain ⟨m, hm, hmp, hlm, E₀, R₀, hE₀, hR₀, hY⟩ := hind s le_rfl
  refine ⟨m, E₀, E₀⁻¹ * X * R₀⁻¹, R₀, hm, hmp.trans (Real.exp_le_exp.mpr hQfinal), hlm,
    by group, ?_, F.symbolSlowBound_mono b ω hlayers w T hTpos (Real.exp_le_exp.mpr hQfinal) _ hE₀, hR₀⟩
  rw [realificationLieSubalgebra_iInf, lieSubalgebra_mem_iInf]
  intro j
  exact (F.realSymbolGradeQuotient_mem_terminal_iff w (U j) _).mp (hY j)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.HorizontalCoordinateBounds
noncomputable section
namespace OAI

section

namespace Erdos3.DegreeRankLieFiltration

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s r : ℕ} (F : DegreeRankLieFiltration L s r)

def horizontalImageOfSubmodule (B : Submodule ℚ (Fin 4 → L)) (d : ℕ) :
    Submodule ℚ (Fin 4 → F.HigherHorizontal d) :=
  (B.comap (F.fourHorizontalLayer d).subtype).map (F.fourHorizontalMap d)

theorem layerHorizontalImage_eq_of_submodule (A : ℕ → Submodule ℚ M)
    (φ : M →ₗ⁅ℚ⁆ (Fin 4 → L))
    (hφ : ∀ d x, x ∈ A d → ∀ k, φ x k ∈ F.layer d 1) (d : ℕ) :
    F.layerHorizontalImage A φ hφ d =
      F.horizontalImageOfSubmodule ((A d).map φ.toLinearMap) d := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨φ x.val, (F.mem_fourHorizontalLayer d _).mpr (hφ d x.val x.property)⟩, ?_, rfl⟩
    exact ⟨x.val, x.property, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := hy
    refine ⟨⟨x, hx⟩, ?_⟩
    apply congrArg (F.fourHorizontalMap d)
    exact Subtype.ext hxy

theorem layerHorizontalImage_eq_of_map_eq {M' : Type*} [LieRing M'] [LieAlgebra ℚ M']
    (A : ℕ → Submodule ℚ M) (A' : ℕ → Submodule ℚ M')
    (φ : M →ₗ⁅ℚ⁆ (Fin 4 → L)) (ψ : M' →ₗ⁅ℚ⁆ (Fin 4 → L))
    (hφ : ∀ d x, x ∈ A d → ∀ k, φ x k ∈ F.layer d 1)
    (hψ : ∀ d x, x ∈ A' d → ∀ k, ψ x k ∈ F.layer d 1)
    (d : ℕ) (heq : (A d).map φ.toLinearMap = (A' d).map ψ.toLinearMap) :
    F.layerHorizontalImage A φ hφ d = F.layerHorizontalImage A' ψ hψ d := by
  rw [F.layerHorizontalImage_eq_of_submodule, F.layerHorizontalImage_eq_of_submodule, heq]

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

open Module

variable {ι μ L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (d : ℕ) (f : Basis ι ℚ (L ⧸ F.layer d 2))

noncomputable def higherHorizontalCoordinates : F.HigherHorizontal d →ₗ[ℚ] (ι → ℚ) :=
  f.equivFun.toLinearMap.comp (F.higherHorizontalAmbient d)

noncomputable def ambientHorizontalCoordinates : L →ₗ[ℚ] (ι → ℚ) :=
  f.equivFun.toLinearMap.comp (F.layer d 2).mkQ

theorem higherHorizontalCoordinates_injective : Function.Injective (F.higherHorizontalCoordinates d f) :=
  f.equivFun.injective.comp (F.higherHorizontalAmbient_injective d)

noncomputable def fourHorizontalCoordinates :
    (Fin 4 → F.HigherHorizontal d) →ₗ[ℚ] (Fin 4 → ι → ℚ) :=
  LinearMap.pi (fun k => (F.higherHorizontalCoordinates d f).comp (LinearMap.proj k))

noncomputable def fourAmbientCoordinates : (Fin 4 → L) →ₗ[ℚ] (Fin 4 → ι → ℚ) :=
  LinearMap.pi (fun k => (F.ambientHorizontalCoordinates d f).comp (LinearMap.proj k))

theorem fourHorizontalCoordinates_injective : Function.Injective (F.fourHorizontalCoordinates d f) := by
  intro x y h
  funext k
  exact F.higherHorizontalCoordinates_injective d f (congrFun h k)

theorem fourHorizontalCoordinates_map (x : F.fourHorizontalLayer d) :
    F.fourHorizontalCoordinates d f (F.fourHorizontalMap d x) =
      F.fourAmbientCoordinates d f x.val := by
  ext k i
  rfl

theorem horizontalImage_coordinates (B : Submodule ℚ (Fin 4 → L))
    (hB : B ≤ F.fourHorizontalLayer d) :
    (F.horizontalImageOfSubmodule B d).map (F.fourHorizontalCoordinates d f) =
      B.map (F.fourAmbientCoordinates d f) := by
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x.val, hx, (F.fourHorizontalCoordinates_map d f x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    let y : F.fourHorizontalLayer d := ⟨x, hB hx⟩
    exact ⟨F.fourHorizontalMap d y, ⟨y, hx, rfl⟩, F.fourHorizontalCoordinates_map d f y⟩

theorem fourAmbientCoordinates_height [Fintype μ] (b : Basis μ ℚ L) {H K : ℕ}
    (hf : ∀ i j, RationalHeightLE (f.repr ((F.layer d 2).mkQ (b j)) i) H)
    (x : Fin 4 → L) (hx : ∀ k j, RationalHeightLE (b.repr (x k) j) K)
    (k : Fin 4) (i : ι) :
    RationalHeightLE (F.fourAmbientCoordinates d f x k i)
      ((Fintype.card μ + 1) * (K * H) ^ Fintype.card μ) :=
  linearMap_coordinate_height b f (F.layer d 2).mkQ (fun j i => hf i j) (x k) (hx k) i

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (d : ℕ) (f : Basis ι ℚ (L ⧸ F.layer d 2))

noncomputable def realFourCoordinateEquiv :
    (ℝ ⊗[ℚ] (Fin 4 → ι → ℚ)) ≃ₗ[ℝ] ((Σ _ : Fin 4, ι) → ℝ) :=
  ((Pi.basis (fun _ : Fin 4 => Pi.basisFun ℚ ι)).baseChange ℝ).equivFun

noncomputable def realFourHorizontalCoordinates :
    (ℝ ⊗[ℚ] (Fin 4 → F.HigherHorizontal d)) →ₗ[ℝ] ((Σ _ : Fin 4, ι) → ℝ) :=
  (realFourCoordinateEquiv (ι := ι)).toLinearMap.comp
    ((F.fourHorizontalCoordinates d f).baseChange ℝ)

noncomputable def realFourAmbientCoordinates :
    (ℝ ⊗[ℚ] (Fin 4 → L)) →ₗ[ℝ] ((Σ _ : Fin 4, ι) → ℝ) :=
  (realFourCoordinateEquiv (ι := ι)).toLinearMap.comp
    ((F.fourAmbientCoordinates d f).baseChange ℝ)

theorem realFourHorizontalCoordinates_injective :
    Function.Injective (F.realFourHorizontalCoordinates d f) := by
  let : Module.Free ℚ ℝ := Module.Free.of_divisionRing ℚ ℝ
  exact (realFourCoordinateEquiv (ι := ι)).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ)
      (F.fourHorizontalCoordinates d f) (F.fourHorizontalCoordinates_injective d f))

theorem realFourHorizontalCoordinates_tensor_map (x : ℝ ⊗[ℚ] F.fourHorizontalLayer d) :
    F.realFourHorizontalCoordinates d f ((F.fourHorizontalMap d).baseChange ℝ x) =
      F.realFourAmbientCoordinates d f ((F.fourHorizontalLayer d).subtype.baseChange ℝ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change realFourCoordinateEquiv
      ((F.fourHorizontalCoordinates d f).baseChange ℝ ((F.fourHorizontalMap d).baseChange ℝ (a ⊗ₜ[ℚ] x))) =
        realFourCoordinateEquiv
          ((F.fourAmbientCoordinates d f).baseChange ℝ
            ((F.fourHorizontalLayer d).subtype.baseChange ℝ (a ⊗ₜ[ℚ] x)))
    simp only [LinearMap.baseChange_tmul, F.fourHorizontalCoordinates_map]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realFourHorizontalCoordinates_map (x : (F.fourHorizontalLayer d).baseChange ℝ) :
    F.realFourHorizontalCoordinates d f (F.realFourHorizontalMap d x) =
      F.realFourAmbientCoordinates d f x.val := by
  obtain ⟨v, rfl⟩ := (realificationSubmoduleEquiv (F.fourHorizontalLayer d)).surjective x
  rw [F.realFourHorizontalMap_baseChange]
  exact F.realFourHorizontalCoordinates_tensor_map d f v

theorem realFourHorizontalCoordinates_image (J : Submodule ℚ (Fin 4 → F.HigherHorizontal d)) :
    (J.baseChange ℝ).map (F.realFourHorizontalCoordinates d f) =
      ((J.map (F.fourHorizontalCoordinates d f)).baseChange ℝ).map
        (realFourCoordinateEquiv (ι := ι)).toLinearMap := by
  rw [realification_map]
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(F.fourHorizontalCoordinates d f).baseChange ℝ x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem realFourAmbientCoordinates_component (x : ℝ ⊗[ℚ] (Fin 4 → L)) (k : Fin 4) (i : ι) :
    F.realFourAmbientCoordinates d f x ⟨k, i⟩ =
      (f.baseChange ℝ).repr ((F.layer d 2).mkQ.baseChange ℝ ((LinearMap.proj k).baseChange ℝ x)) i := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change ((Pi.basis (fun _ : Fin 4 => Pi.basisFun ℚ ι)).baseChange ℝ).repr
      (a ⊗ₜ[ℚ] F.fourAmbientCoordinates d f x) ⟨k, i⟩ =
        (f.baseChange ℝ).repr (a ⊗ₜ[ℚ] (F.layer d 2).mkQ (x k)) i
    rw [Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul, Pi.basis_repr]
    rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, Finsupp.add_apply, hx, hy]

theorem realFourHorizontalCoordinates_component
    (x : ℝ ⊗[ℚ] (Fin 4 → F.HigherHorizontal d)) (k : Fin 4) (i : ι) :
    F.realFourHorizontalCoordinates d f x ⟨k, i⟩ =
      (f.baseChange ℝ).repr
        ((F.higherHorizontalAmbient d).baseChange ℝ ((LinearMap.proj k).baseChange ℝ x)) i := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change ((Pi.basis (fun _ : Fin 4 => Pi.basisFun ℚ ι)).baseChange ℝ).repr
      (a ⊗ₜ[ℚ] F.fourHorizontalCoordinates d f x) ⟨k, i⟩ =
        (f.baseChange ℝ).repr (a ⊗ₜ[ℚ] F.higherHorizontalAmbient d (x k)) i
    rw [Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul, Pi.basis_repr]
    rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, Finsupp.add_apply, hx, hy]

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι κ : Type*} [Fintype ι]

noncomputable def realRationalCoordinateEquiv : (ℝ ⊗[ℚ] (ι → ℚ)) ≃ₗ[ℝ] (ι → ℝ) :=
  ((Pi.basisFun ℚ ι).baseChange ℝ).equivFun

theorem realRationalCoordinateEquiv_tmul (a : ℝ) (x : ι → ℚ) (i : ι) :
    realRationalCoordinateEquiv (a ⊗ₜ[ℚ] x) i = a * (x i : ℝ) := by
  change ((Pi.basisFun ℚ ι).baseChange ℝ).repr (a ⊗ₜ[ℚ] x) i = _
  rw [Basis.baseChange_repr_tmul]
  change (x i) • a = _
  simp only [Rat.smul_def, mul_comm]

theorem realFourCoordinateEquiv_tmul (a : ℝ) (x : Fin 4 → ι → ℚ) (j : Σ _ : Fin 4, ι) :
    DegreeRankLieFiltration.realFourCoordinateEquiv (a ⊗ₜ[ℚ] x) j = a * (x j.1 j.2 : ℝ) := by
  change ((Pi.basis (fun _ : Fin 4 => Pi.basisFun ℚ ι)).baseChange ℝ).repr
    (a ⊗ₜ[ℚ] x) j = _
  rw [Basis.baseChange_repr_tmul, Pi.basis_repr]
  change (x j.1 j.2) • a = _
  simp only [Rat.smul_def, mul_comm]

noncomputable def realRationalCoordinateSpan (U : Submodule ℚ (ι → ℚ)) : Submodule ℝ (ι → ℝ) :=
  (U.baseChange ℝ).map realRationalCoordinateEquiv.toLinearMap

noncomputable def realFourCoordinateSpan (J : Submodule ℚ (Fin 4 → ι → ℚ)) :
    Submodule ℝ ((Σ _ : Fin 4, ι) → ℝ) :=
  (J.baseChange ℝ).map DegreeRankLieFiltration.realFourCoordinateEquiv.toLinearMap

theorem realCoordinate_projection (x : ℝ ⊗[ℚ] (Fin 4 → ι → ℚ)) (k : Fin 4) (i : ι) :
    realRationalCoordinateEquiv ((LinearMap.proj k).baseChange ℝ x) i =
      DegreeRankLieFiltration.realFourCoordinateEquiv x ⟨k, i⟩ := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, realRationalCoordinateEquiv_tmul, realFourCoordinateEquiv_tmul]
    rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem realFourCoordinateSpan_span (v : κ → Fin 4 → ι → ℚ) :
    realFourCoordinateSpan (Submodule.span ℚ (Set.range v)) =
      Submodule.span ℝ (Set.range (fun a (j : Σ _ : Fin 4, ι) => (v a j.1 j.2 : ℝ))) := by
  unfold realFourCoordinateSpan
  rw [Submodule.baseChange_span, Submodule.map_span, Set.image_image]
  apply congrArg (Submodule.span ℝ)
  ext x
  constructor
  · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
    refine ⟨a, ?_⟩
    funext j
    change (v a j.1 j.2 : ℝ) =
      DegreeRankLieFiltration.realFourCoordinateEquiv (1 ⊗ₜ[ℚ] v a) j
    simpa only [one_mul] using (realFourCoordinateEquiv_tmul (1 : ℝ) (v a) j).symm
  · rintro ⟨a, rfl⟩
    refine ⟨v a, ⟨a, rfl⟩, ?_⟩
    funext j
    change DegreeRankLieFiltration.realFourCoordinateEquiv (1 ⊗ₜ[ℚ] v a) j =
      (v a j.1 j.2 : ℝ)
    simpa only [one_mul] using realFourCoordinateEquiv_tmul (1 : ℝ) (v a) j

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix TensorProduct NNReal

variable {L ι μ ν : Type*} [LieRing L] [LieAlgebra ℚ L]
  {E V : Submodule ℚ L}

noncomputable def realQuotientCoordinateMap (f : Basis ι ℚ (L ⧸ V)) :
    (ℝ ⊗[ℚ] L) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi (fun i => ((f.baseChange ℝ).coord i).comp (V.mkQ.baseChange ℝ))

@[simp] theorem realQuotientCoordinateMap_apply (f : Basis ι ℚ (L ⧸ V))
    (x : ℝ ⊗[ℚ] L) (i : ι) :
    realQuotientCoordinateMap f x i = (f.baseChange ℝ).repr (V.mkQ.baseChange ℝ x) i := rfl

theorem realQuotientCoordinateMap_tmul_one (f : Basis ι ℚ (L ⧸ V)) (x : L) (i : ι) :
    realQuotientCoordinateMap f ((1 : ℝ) ⊗ₜ[ℚ] x) i = (f.repr (V.mkQ x) i : ℝ) := by
  rw [realQuotientCoordinateMap_apply, LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul]
  simp [Algebra.smul_def]

theorem realQuotientCoordinateMap_eq_zero_iff (f : Basis ι ℚ (L ⧸ V)) (x : ℝ ⊗[ℚ] L) :
    realQuotientCoordinateMap f x = 0 ↔ x ∈ V.baseChange ℝ := by
  rw [← realification_mkQ_eq_zero_iff]
  constructor
  · intro h
    apply (f.baseChange ℝ).repr.injective
    ext i
    simpa only [realQuotientCoordinateMap_apply, map_zero, Finsupp.zero_apply, Pi.zero_apply]
      using congrFun h i
  · intro h
    funext i
    simp only [realQuotientCoordinateMap_apply, h, map_zero, Finsupp.zero_apply, Pi.zero_apply]

noncomputable def subspaceQuotientMatrix (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V)) :
    Matrix ι ν ℚ := fun i n => f.repr (V.mkQ (e n : L)) i

theorem subspaceQuotientMatrix_real_apply [Fintype ν]
    (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V)) (x : ν → ℝ) :
    (fun i n => (subspaceQuotientMatrix e f i n : ℝ)) *ᵥ x =
      realQuotientCoordinateMap f (bracketSystemLift e x) := by
  classical
  have h : Matrix.mulVecLin (fun i n => (subspaceQuotientMatrix e f i n : ℝ)) =
      (realQuotientCoordinateMap f).comp (bracketSystemLift e) := by
    apply (Pi.basisFun ℝ ν).ext
    intro n
    change Matrix.of (fun i t => (subspaceQuotientMatrix e f i t : ℝ)) *ᵥ Pi.single n 1 =
      realQuotientCoordinateMap f (bracketSystemLift e (Pi.single n 1))
    rw [Matrix.mulVec_single_one, bracketSystemLift_single]
    funext i
    exact (realQuotientCoordinateMap_tmul_one f (e n : L) i).symm
  exact DFunLike.congr_fun h x

theorem exists_subspace_basis_coordinates [Fintype ν] (e : Basis ν ℚ E)
    (x : ℝ ⊗[ℚ] L) (hx : x ∈ E.baseChange ℝ) :
    ∃ v : ν → ℝ, bracketSystemLift e v = x := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨(e.baseChange ℝ).equivFun y, ?_⟩
  simp only [bracketSystemLift, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

theorem subspaceQuotientMatrix_height [Fintype μ] (b : Basis μ ℚ L)
    (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V)) {H J : ℕ}
    (hq : ∀ i n, RationalHeightLE (f.repr (V.mkQ (b i)) n) H)
    (he : ∀ n i, RationalHeightLE (b.repr (e n : L) i) J) (i : ι) (n : ν) :
    RationalHeightLE (subspaceQuotientMatrix e f i n)
      ((Fintype.card μ + 1) * (J * H) ^ Fintype.card μ) :=
  linearMap_coordinate_height b f V.mkQ hq (e n : L) (he n) i

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

variable {ι κ : Type*} [Fintype ι]

theorem realRationalCoordinateSpan_span (v : κ → ι → ℚ) :
    realRationalCoordinateSpan (Submodule.span ℚ (Set.range v)) =
      Submodule.span ℝ (Set.range (fun a i => (v a i : ℝ))) := by
  unfold realRationalCoordinateSpan
  rw [Submodule.baseChange_span, Submodule.map_span, Set.image_image]
  apply congrArg (Submodule.span ℝ)
  ext x
  constructor
  · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
    refine ⟨a, ?_⟩
    funext i
    change (v a i : ℝ) = realRationalCoordinateEquiv (1 ⊗ₜ[ℚ] v a) i
    simpa only [one_mul] using (realRationalCoordinateEquiv_tmul (1 : ℝ) (v a) i).symm
  · rintro ⟨a, rfl⟩
    refine ⟨v a, ⟨a, rfl⟩, ?_⟩
    funext i
    change realRationalCoordinateEquiv (1 ⊗ₜ[ℚ] v a) i = (v a i : ℝ)
    simpa only [one_mul] using realRationalCoordinateEquiv_tmul (1 : ℝ) (v a) i

theorem realRationalCoordinateSpan_eq_image [Fintype κ]
    (U : Submodule ℚ (ι → ℚ)) (v : κ → ι → ℚ)
    (hv : Submodule.span ℚ (Set.range v) = U) :
    realRationalCoordinateSpan U =
      LinearMap.range (Matrix.mulVecLin (fun i a => (v a i : ℝ))) := by
  rw [← hv, realRationalCoordinateSpan_span]
  ext x
  exact real_column_span_mem_iff (fun i a => v a i) x

end Erdos3

end

section

namespace Erdos3.DegreeRankLieFiltration

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (d : ℕ) (f : Basis ι ℚ (L ⧸ F.layer d 2))

noncomputable def realHigherHorizontalCoordinates : (ℝ ⊗[ℚ] F.HigherHorizontal d) →ₗ[ℝ] (ι → ℝ) :=
  realRationalCoordinateEquiv.toLinearMap.comp ((F.higherHorizontalCoordinates d f).baseChange ℝ)

theorem realHigherHorizontalCoordinates_component (x : ℝ ⊗[ℚ] F.HigherHorizontal d) (i : ι) :
    F.realHigherHorizontalCoordinates d f x i =
      (f.baseChange ℝ).repr ((F.higherHorizontalAmbient d).baseChange ℝ x) i := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change ((Pi.basisFun ℚ ι).baseChange ℝ).repr
      (a ⊗ₜ[ℚ] F.higherHorizontalCoordinates d f x) i =
        (f.baseChange ℝ).repr (a ⊗ₜ[ℚ] F.higherHorizontalAmbient d x) i
    rw [Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul]
    rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, Finsupp.add_apply, hx, hy]

theorem realHigherHorizontalCoordinates_injective :
    Function.Injective (F.realHigherHorizontalCoordinates d f) := by
  let : Module.Free ℚ ℝ := Module.Free.of_divisionRing ℚ ℝ
  exact realRationalCoordinateEquiv.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ)
      (F.higherHorizontalCoordinates d f) (F.higherHorizontalCoordinates_injective d f))

theorem realHigherHorizontalCoordinates_image (U : Submodule ℚ (F.HigherHorizontal d)) :
    (U.baseChange ℝ).map (F.realHigherHorizontalCoordinates d f) =
      realRationalCoordinateSpan (U.map (F.higherHorizontalCoordinates d f)) := by
  unfold realRationalCoordinateSpan
  rw [realification_map]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(F.higherHorizontalCoordinates d f).baseChange ℝ x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3

open Module
open scoped Matrix TensorProduct NNReal

variable {L ι μ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype ι] [Fintype μ] {V : Submodule ℚ L}

noncomputable def quotientCoordinateMatrix (b : Basis μ ℚ L) (f : Basis ι ℚ (L ⧸ V)) :
    Matrix ι μ ℚ := fun i j => f.repr (V.mkQ (b j)) i

omit [Fintype ι] in
theorem realQuotientCoordinateMap_eq_matrix (b : Basis μ ℚ L) (f : Basis ι ℚ (L ⧸ V))
    (x : ℝ ⊗[ℚ] L) :
    realQuotientCoordinateMap f x =
      (fun i j => (quotientCoordinateMatrix b f i j : ℝ)) *ᵥ (b.baseChange ℝ).equivFun x := by
  classical
  have h : (realQuotientCoordinateMap f).comp
      (b.baseChange ℝ).equivFun.symm.toLinearMap =
        Matrix.mulVecLin (fun i j => (quotientCoordinateMatrix b f i j : ℝ)) := by
    apply (Pi.basisFun ℝ μ).ext
    intro j
    change realQuotientCoordinateMap f ((b.baseChange ℝ).equivFun.symm (Pi.single j 1)) =
      Matrix.of (fun i n => (quotientCoordinateMatrix b f i n : ℝ)) *ᵥ Pi.single j 1
    rw [Basis.equivFun_symm_single, Matrix.mulVec_single_one, Basis.baseChange_apply]
    funext i
    exact realQuotientCoordinateMap_tmul_one f (b j) i
  have hx := DFunLike.congr_fun h ((b.baseChange ℝ).equivFun x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hx
  exact hx.trans (Matrix.mulVecLin_apply _ _)

theorem realQuotientCoordinateMap_norm_bound (b : Basis μ ℚ L) (f : Basis ι ℚ (L ⧸ V))
    {H : ℕ} (hf : ∀ i j, RationalHeightLE (f.repr (V.mkQ (b j)) i) H)
    (x : ℝ ⊗[ℚ] L) :
    ‖realQuotientCoordinateMap f x‖ ≤
      ((Fintype.card μ : ℝ) + 1) * (H + 1) * ‖(b.baseChange ℝ).equivFun x‖ := by
  rw [realQuotientCoordinateMap_eq_matrix b f x]
  exact norm_matrix_mulVec_le _ (H : ℝ≥0) (fun i j => (hf i j).abs_real_le) _

theorem realQuotientCoordinateMap_grid (b : Basis μ ℚ L) (f : Basis ι ℚ (L ⧸ V))
    (l : ℕ) (x : ℝ ⊗[ℚ] L) (hx : (b.baseChange ℝ).equivFun x ∈ realDenominatorGrid l) :
    realQuotientCoordinateMap f x ∈
      realDenominatorGrid (matrixDenominator (quotientCoordinateMatrix b f) * l) := by
  rw [realQuotientCoordinateMap_eq_matrix b f x]
  exact real_matrix_denominator_grid (quotientCoordinateMatrix b f) l _ hx

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem real_pi_projection_coordinates {μ L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (b : Basis μ ℚ L) (x : ℝ ⊗[ℚ] (Fin 4 → L)) (k : Fin 4) (i : μ) :
    (b.baseChange ℝ).repr ((LinearMap.proj k).baseChange ℝ x) i =
      ((Pi.basis (fun _ : Fin 4 => b)).baseChange ℝ).repr x ⟨k, i⟩ :=
  (realification_pi_basis_repr (fun _ : Fin 4 => b) x k i).symm

namespace DegreeRankLieFiltration

variable {ι μ L : Type*} [Fintype ι] [Fintype μ] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (d : ℕ) (f : Basis ι ℚ (L ⧸ F.layer d 2))
  (b : Basis μ ℚ L)

theorem realFourAmbientCoordinates_bound {H : ℕ}
    (hf : ∀ i j, RationalHeightLE (f.repr ((F.layer d 2).mkQ (b j)) i) H)
    (x : ℝ ⊗[ℚ] (Fin 4 → L)) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ j, |((Pi.basis (fun _ : Fin 4 => b)).baseChange ℝ).repr x j| ≤ B)
    (k : Fin 4) (i : ι) :
    |F.realFourAmbientCoordinates d f x ⟨k, i⟩| ≤
      ((Fintype.card μ : ℝ) + 1) * (H + 1) * B := by
  let y := (LinearMap.proj k).baseChange ℝ x
  have hy : ‖(b.baseChange ℝ).equivFun y‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro j
    rw [Real.norm_eq_abs]
    change |(b.baseChange ℝ).repr ((LinearMap.proj k).baseChange ℝ x) j| ≤ B
    rw [real_pi_projection_coordinates]
    exact hx ⟨k, j⟩
  rw [F.realFourAmbientCoordinates_component]
  calc
    _ = ‖realQuotientCoordinateMap f y i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖realQuotientCoordinateMap f y‖ := norm_le_pi_norm _ i
    _ ≤ ((Fintype.card μ : ℝ) + 1) * (H + 1) * ‖(b.baseChange ℝ).equivFun y‖ :=
      realQuotientCoordinateMap_norm_bound b f hf y
    _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)

theorem realFourAmbientCoordinates_grid (l : ℕ) (x : ℝ ⊗[ℚ] (Fin 4 → L))
    (hx : (fun j => ((Pi.basis (fun _ : Fin 4 => b)).baseChange ℝ).repr x j) ∈ realDenominatorGrid l) :
    F.realFourAmbientCoordinates d f x ∈
      realDenominatorGrid (matrixDenominator (quotientCoordinateMatrix b f) * l) := by
  obtain ⟨z, hz⟩ := hx
  have hsource (k : Fin 4) :
      (b.baseChange ℝ).equivFun ((LinearMap.proj k).baseChange ℝ x) ∈ realDenominatorGrid l := by
    refine ⟨fun i => z ⟨k, i⟩, ?_⟩
    funext i
    exact (congrFun hz ⟨k, i⟩).trans
      (congrArg (fun y : ℝ => (l : ℝ) * y) (real_pi_projection_coordinates b x k i).symm)
  choose a ha using fun k => realQuotientCoordinateMap_grid b f l
    ((LinearMap.proj k).baseChange ℝ x) (hsource k)
  refine ⟨fun j => a j.1 j.2, ?_⟩
  funext j
  exact (congrFun (ha j.1) j.2).trans
    (congrArg (fun y : ℝ => ((matrixDenominator (quotientCoordinateMatrix b f) * l : ℕ) : ℝ) * y)
      (F.realFourAmbientCoordinates_component d f x j.1 j.2).symm)

end DegreeRankLieFiltration

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialDerivativeBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]

theorem directionalDerivative_coordinate (f : L →ₗ[ℚ] ℝ) (h : σ → ℚ)
    (p : VectorPolynomial σ ℚ L) (α : σ →₀ ℕ) :
    f (coefficients (directionalDerivative h p) α) =
      ∑ i, (h i : ℝ) * (α i + 1 : ℝ) * f (coefficients p (α + Finsupp.single i 1)) := by
  rw [coefficients_directionalDerivative, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Rat.smul_def, mul_assoc]

theorem directionalDerivative_scaled_coordinate_bound
    (f : L →ₗ[ℚ] ℝ) (p : VectorPolynomial σ ℚ L)
    (d : ℕ) (hdegree : ∀ (β : σ →₀ ℕ) (i : σ), d < β i → f (coefficients p β) = 0)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ β, |f (coefficients p β)| ≤ M / monomialScale T β)
    (h : σ → ℚ) (hh : ∀ i, |(h i : ℝ)| ≤ T i) (α : σ →₀ ℕ) :
    |f (coefficients (directionalDerivative h p) α)| ≤
      (Fintype.card σ : ℝ) * d * M / monomialScale T α := by
  classical
  rw [directionalDerivative_coordinate]
  have hscale := monomialScale_pos T hT α
  have hterm (i : σ) :
      |(h i : ℝ) * (α i + 1 : ℝ) * f (coefficients p (α + Finsupp.single i 1))| ≤
        d * M / monomialScale T α := by
    by_cases hd : d < α i + 1
    · rw [hdegree _ i (by simpa using hd), mul_zero, abs_zero]
      positivity
    · have hdi : α i + 1 ≤ d := Nat.le_of_not_gt hd
      have hdir : (α i + 1 : ℝ) ≤ d := by exact_mod_cast hdi
      have hiScale : monomialScale T (α + Finsupp.single i 1) = monomialScale T α * T i := by
        rw [monomialScale_add]
        congr 1
        simp [monomialScale]
      have hcoef := hp (α + Finsupp.single i 1)
      rw [hiScale] at hcoef
      calc
        _ = |(h i : ℝ)| * (α i + 1 : ℝ) * |f (coefficients p (α + Finsupp.single i 1))| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ α i + 1)]
        _ ≤ (T i * d) * (M / (monomialScale T α * T i)) :=
          mul_le_mul (mul_le_mul (hh i) hdir (by positivity) (hT i).le) hcoef
            (abs_nonneg _) (mul_nonneg (hT i).le (Nat.cast_nonneg d))
        _ = d * M / monomialScale T α := by
          field_simp [ne_of_gt hscale, ne_of_gt (hT i)]
  calc
    _ ≤ ∑ i, |(h i : ℝ) * (α i + 1 : ℝ) * f (coefficients p (α + Finsupp.single i 1))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : σ, (d : ℝ) * M / monomialScale T α := Finset.sum_le_sum (fun i _ => hterm i)
    _ = _ := by simp [mul_assoc, mul_div_assoc]

theorem directionalDerivative_integral_coordinate
    (f : L →ₗ[ℚ] ℝ) (p : VectorPolynomial σ ℚ L) (l : ℕ)
    (hp : ∀ β, ∃ z : ℤ, (z : ℝ) = (l : ℝ) * f (coefficients p β))
    (h : σ → ℤ) (α : σ →₀ ℕ) :
    ∃ z : ℤ, (z : ℝ) = (l : ℝ) *
      f (coefficients (directionalDerivative (fun i => (h i : ℚ)) p) α) := by
  classical
  let z : σ → ℤ := fun i => Classical.choose (hp (α + Finsupp.single i 1))
  have hz (i : σ) : (z i : ℝ) = (l : ℝ) * f (coefficients p (α + Finsupp.single i 1)) :=
    Classical.choose_spec (hp (α + Finsupp.single i 1))
  refine ⟨∑ i, h i * (α i + 1 : ℤ) * z i, ?_⟩
  rw [directionalDerivative_coordinate, Finset.mul_sum]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, Rat.cast_intCast]
  apply Finset.sum_congr rfl
  intro i _
  rw [hz]
  ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.OrdinarySymbolBasisDimension
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

theorem homogeneousSymbolLift_mem_pointwise (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis b ω hlayers) ω U.toSubmodule)
    (α : σ →₀ ℕ) (v : F.AssociatedGraded) (hv : v ∈ U) :
    F.homogeneousSymbolLift b ω hlayers w α v ∈ F.symbolPointwiseSubalgebra b ω hlayers w U := by
  classical
  rw [F.mem_symbolPointwiseSubalgebra_iff]
  intro β
  rw [F.gradedSymbolPolynomial_homogeneousSymbolLift, coefficients_monomial]
  by_cases h : α = β
  · subst β
    rw [Finsupp.single_eq_same]
    exact hU (Finsupp.weight w α) v hv
  · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
    exact U.zero_mem

noncomputable def pointwiseSymbolSpanningFamily (v : κ → F.AssociatedGraded) :
    SymbolBasisIndex w ω × κ → F.PolynomialSymbol w :=
  fun z => F.homogeneousSymbolLift b ω hlayers w z.1.val.1 (v z.2)

theorem pointwiseSymbolSpanningFamily_span [Fintype (SymbolBasisIndex w ω)]
    (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hU : BasisGradedSubmodule (F.associatedGradedBasis b ω hlayers) ω U.toSubmodule)
    (v : κ → F.AssociatedGraded) (hspan : Submodule.span ℚ (Set.range v) = U.toSubmodule) :
    Submodule.span ℚ (Set.range (F.pointwiseSymbolSpanningFamily b ω hlayers w v)) =
      (F.symbolPointwiseSubalgebra b ω hlayers w U).toSubmodule := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    apply F.homogeneousSymbolLift_mem_pointwise b ω hlayers w U hU
    change v z.2 ∈ U.toSubmodule
    rw [← hspan]
    exact Submodule.subset_span ⟨z.2, rfl⟩
  · intro x hx
    rw [← sum_basisBlockProjection (F.polynomialSymbolBasis b ω hlayers w) (fun z => z.val.1) x]
    apply Submodule.sum_mem
    intro α hα
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hα
    rw [← F.homogeneousSymbolLift_coefficient]
    let W := Submodule.span ℚ (Set.range (F.pointwiseSymbolSpanningFamily b ω hlayers w v))
    have hmap : U.toSubmodule ≤ W.comap (F.homogeneousSymbolLift b ω hlayers w z.val.1) := by
      rw [← hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨(z, j), rfl⟩
    exact hmap ((F.mem_symbolPointwiseSubalgebra_iff b ω hlayers w U x).mp hx z.val.1)

theorem pointwiseSymbolSpanningFamily_height (v : κ → F.AssociatedGraded) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ j i, RationalHeightLE ((F.associatedGradedBasis b ω hlayers).repr (v j) i) H) :
    ∀ z i, RationalHeightLE ((F.polynomialSymbolBasis b ω hlayers w).repr
      (F.pointwiseSymbolSpanningFamily b ω hlayers w v z) i) H := by
  classical
  intro z i
  change RationalHeightLE ((F.polynomialSymbolBasis b ω hlayers w).repr
    (F.homogeneousSymbolLift b ω hlayers w z.1.val.1 (v z.2)) i) H
  rw [F.homogeneousSymbolLift_coordinate]
  split_ifs
  · exact hv z.2 i.val.2
  · exact rationalHeightLE_zero hH

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

def pointwiseFastSectionInput (s : ℕ) (p : ℝ) : ℝ :=
  2 * (p + (s + 3)) ^ (s + 3) + ((p + (s + 3)) ^ (s + 3)) ^ 2 + p

theorem pointwiseFastSectionInput_ge (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p ≤ pointwiseFastSectionInput s p := by
  unfold pointwiseFastSectionInput
  exact le_add_of_nonneg_left (by positivity)

theorem symbolBasisIndex_card_le_spanning_budget
    {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) [Fintype (SymbolBasisIndex w ω)]
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hσ : (Fintype.card σ : ℝ) ≤ p) :
    (Fintype.card (SymbolBasisIndex w ω) : ℝ) ≤ (p + (s + 3)) ^ (s + 3) := by
  apply (Nat.cast_le.mpr (symbolBasisIndex_card_le w ω s hw
    (F.adaptedBasis_weight_le_step b ω hF))).trans
  apply (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ).trans
  apply (pow_le_pow_left₀ (by positivity : 0 ≤ p + (s + 2))
    (by linarith : p + (s + 2 : ℝ) ≤ p + (s + 3)) (s + 2)).trans
  exact pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) s; linarith) (by omega)

theorem pointwiseSymbolSpanning_section_counts
    {σ ι κ ξ L M : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype ξ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (τ : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    [Fintype (SymbolBasisIndex w ω)] [Fintype (SymbolBasisIndex w τ)]
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hξ : (Fintype.card ξ : ℝ) ≤ p)
    (hσ : (Fintype.card σ : ℝ) ≤ p) :
    (Fintype.card (SymbolBasisIndex w ω × ξ) : ℝ) ≤ pointwiseFastSectionInput s p ∧
    (Fintype.card (SymbolBasisIndex w ω ⊕ SymbolBasisIndex w τ) : ℝ) ≤
      pointwiseFastSectionInput s p ∧
    ((Fintype.card (SymbolBasisIndex w ω) *
      Fintype.card (SymbolBasisIndex w ω × ξ) : ℕ) : ℝ) ≤ pointwiseFastSectionInput s p := by
  let A : ℝ := (p + (s + 3)) ^ (s + 3)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hb := F.symbolBasisIndex_card_le_spanning_budget b ω hF w hw hp hι hσ
  have hc := G.symbolBasisIndex_card_le_spanning_budget c τ hG w hw hp hκ hσ
  have hv : (Fintype.card (SymbolBasisIndex w ω × ξ) : ℝ) ≤ A := by
    have hnat : Fintype.card (SymbolBasisIndex w ω × ξ) ≤
        Fintype.card ι * (s + 1) * (Fintype.card σ + 1) ^ s * Fintype.card ξ := by
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul_right _ (symbolBasisIndex_card_le w ω s hw
        (F.adaptedBasis_weight_le_step b ω hF))
    exact (Nat.cast_le.mpr hnat).trans (symbol_spanning_count_bound s _ _ _ hp hι hσ hξ)
  have hrows : (Fintype.card (SymbolBasisIndex w ω ⊕ SymbolBasisIndex w τ) : ℝ) ≤ 2 * A := by
    rw [Fintype.card_sum, Nat.cast_add]
    dsimp only [A]
    linarith
  have hcols : ((Fintype.card (SymbolBasisIndex w ω) *
      Fintype.card (SymbolBasisIndex w ω × ξ) : ℕ) : ℝ) ≤ A ^ 2 := by
    rw [Nat.cast_mul, pow_two]
    exact mul_le_mul hb hv (Nat.cast_nonneg _) hA
  change _ ≤ 2 * A + A ^ 2 + p ∧ _ ≤ 2 * A + A ^ 2 + p ∧ _ ≤ 2 * A + A ^ 2 + p
  refine ⟨hv.trans ?_, hrows.trans ?_, hcols.trans ?_⟩ <;> nlinarith [sq_nonneg A]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [Fintype σ] [Fintype ι]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

@[instance_reducible] noncomputable def ordinarySymbolBasisFintype :
    Fintype (SymbolBasisIndex (fun _ : σ => 1) ω) :=
  symbolBasisIndexFintype (fun _ : σ => 1) ω s (fun _ => Nat.zero_lt_one)
    (F.adaptedBasis_weight_le_step b ω hF)

include hF

theorem ordinarySymbolBasisIndex_card_le
    [Fintype (SymbolBasisIndex (fun _ : σ => 1) ω)]
    {p : ℝ} (hp : 0 ≤ p)
    (hdimension : (Fintype.card ι : ℝ) + (Fintype.card σ : ℝ) ≤ p) :
    (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω) : ℝ) ≤
      (p + (s + 3)) ^ (s + 3) := by
  apply F.symbolBasisIndex_card_le_spanning_budget b ω hF (fun _ : σ => 1)
    (fun _ => Nat.zero_lt_one) hp
  · exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hdimension
  · exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hdimension

theorem ordinarySymbolBasisFintype_card_le
    {p : ℝ} (hp : 0 ≤ p)
    (hdimension : (Fintype.card ι : ℝ) + (Fintype.card σ : ℝ) ≤ p) :
    (@Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω)
      (F.ordinarySymbolBasisFintype b ω hF) : ℝ) ≤
      (p + (s + 3)) ^ (s + 3) := by
  let : Fintype (SymbolBasisIndex (fun _ : σ => 1) ω) :=
    F.ordinarySymbolBasisFintype b ω hF
  exact F.ordinarySymbolBasisIndex_card_le b ω hF hp hdimension

theorem ordinaryPolynomialSymbol_finrank_le
    {p : ℝ} (hp : 0 ≤ p)
    (hdimension : (Fintype.card ι : ℝ) + (Fintype.card σ : ℝ) ≤ p) :
    (finrank ℚ (F.PolynomialSymbol (fun _ : σ => 1)) : ℝ) ≤
      (p + (s + 3)) ^ (s + 3) := by
  let : Fintype (SymbolBasisIndex (fun _ : σ => 1) ω) :=
    F.ordinarySymbolBasisFintype b ω hF
  rw [finrank_eq_card_basis (F.polynomialSymbolBasis b ω hF (fun _ : σ => 1))]
  exact F.ordinarySymbolBasisIndex_card_le b ω hF hp hdimension

omit hF in

theorem pointwiseFastSectionInput_le_envelope (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    pointwiseFastSectionInput s p ≤ (p + (s + 5)) ^ (2 * (s + 4)) := by
  let A : ℝ := (p + (s + 3)) ^ (s + 3)
  let B : ℝ := (p + (s + 5)) ^ (s + 3)
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hx : 1 ≤ p + (s + 3 : ℝ) := by linarith
  have hy : 2 ≤ p + (s + 5 : ℝ) := by linarith
  have hA : 1 ≤ A := one_le_pow₀ hx
  have hpA : p ≤ A := by
    calc
      p ≤ p + (s + 3 : ℝ) := by linarith
      _ = (p + (s + 3 : ℝ)) ^ 1 := by simp
      _ ≤ A := pow_le_pow_right₀ hx (by omega)
  have hAB : A ≤ B := pow_le_pow_left₀ (by positivity)
    (by linarith : p + (s + 3 : ℝ) ≤ p + (s + 5 : ℝ)) _
  have hABsq : A ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hAB 2
  have hy2 : 4 ≤ (p + (s + 5 : ℝ)) ^ 2 := by nlinarith
  change 2 * A + A ^ 2 + p ≤ _
  calc
    2 * A + A ^ 2 + p ≤ 4 * A ^ 2 := by nlinarith [sq_nonneg (A - 1)]
    _ ≤ (p + (s + 5 : ℝ)) ^ 2 * B ^ 2 :=
      mul_le_mul hy2 hABsq (sq_nonneg _) (sq_nonneg _)
    _ = (p + (s + 5)) ^ (2 * (s + 4)) := by
      dsimp [B]
      rw [← pow_mul, ← pow_add]
      congr 1
      omega

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RealSymbolAffine
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem realSymbolOfPolynomial_translate (hw : ∀ i, 0 < w i) (h : σ → ℚ)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (hp : F.realification.Adapted w p) :
    F.realSymbolOfPolynomial b ω hF w (translate h p) = F.realSymbolOfPolynomial b ω hF w p := by
  let q : F.realification.adaptedLieSubalgebra w :=
    ⟨p, (F.realification.mem_adaptedSubmodule w p).mpr hp⟩
  let q' : F.realification.adaptedLieSubalgebra w :=
    ⟨translate h p, (F.realification.mem_adaptedSubmodule w _).mpr
      (F.realification.adapted_translate w hw h hp)⟩
  exact (F.realSymbolOfPolynomial_eq_iff_symbolMap_eq b ω hF w q' q).mpr
    (F.realification.polynomialSymbolMap_translate w hw h q)

theorem realSymbolOfPolynomial_affine (hw : ∀ i, 0 < w i) (h : σ → ℚ) (r : ℚ)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (hp : F.realification.Adapted w p) :
    F.realSymbolOfPolynomial b ω hF w (weightedDilation w r (translate h p)) =
      F.realPolynomialSymbolDilation w r (F.realSymbolOfPolynomial b ω hF w p) := by
  rw [F.realSymbolOfPolynomial_dilation, F.realSymbolOfPolynomial_translate b ω hF w hw h p hp]

theorem realGradedSymbolPolynomial_dilation_coefficient (r : ℚ)
    (x : F.RealPolynomialSymbol w) (α : σ →₀ ℕ) :
    coefficients (F.realGradedSymbolPolynomial b ω hF w (F.realPolynomialSymbolDilation w r x)) α =
      (r : ℝ) ^ Finsupp.weight w α • coefficients (F.realGradedSymbolPolynomial b ω hF w x) α := by
  apply ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr.injective
  ext i
  rw [map_smul, Finsupp.smul_apply]
  by_cases h : Finsupp.weight w α = ω i
  · rw [F.realGradedSymbolPolynomial_coordinate b ω hF w _ ⟨(α, i), h⟩,
      F.realGradedSymbolPolynomial_coordinate b ω hF w _ ⟨(α, i), h⟩,
      F.realPolynomialSymbolDilation_repr]
    rfl
  · rw [F.realGradedSymbolPolynomial_coordinate_of_ne b ω hF w _ α i h,
      F.realGradedSymbolPolynomial_coordinate_of_ne b ω hF w _ α i h, smul_zero]

theorem realSymbolDilation_mem_pointwise (U : LieSubalgebra ℚ F.AssociatedGraded)
    (r : ℚ) (x : F.RealPolynomialSymbol w)
    (hx : x ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U)) :
    F.realPolynomialSymbolDilation w r x ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U) := by
  apply (F.mem_real_symbolPointwiseSubalgebra_iff_coefficients b ω hF w U _).mpr
  intro α
  rw [F.realGradedSymbolPolynomial_dilation_coefficient]
  exact (realificationLieSubalgebra U).smul_mem _
    ((F.mem_real_symbolPointwiseSubalgebra_iff_coefficients b ω hF w U x).mp hx α)

theorem realSymbolDilation_mem_pointwise_iff (U : LieSubalgebra ℚ F.AssociatedGraded)
    (r : ℚ) (hr : r ≠ 0) (x : F.RealPolynomialSymbol w) :
    F.realPolynomialSymbolDilation w r x ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U) ↔
      x ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U) := by
  constructor
  · intro hx
    have h := F.realSymbolDilation_mem_pointwise b ω hF w U r⁻¹ _ hx
    simpa only [← F.realPolynomialSymbolDilation_mul, inv_mul_cancel₀ hr,
      F.realPolynomialSymbolDilation_one] using h
  · exact F.realSymbolDilation_mem_pointwise b ω hF w U r x

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RationalKernelInvariance
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d)
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem invariant_of_kernel_circles (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s)
    (b : Basis ι ℚ K) (f : D.Space → ℂ)
    (hf : let := D.metricSpace; ∀ i t x,
      f ((D.centralRationalCircle (b i) (hK (b i).property)).act t x) = f x)
    (z : D.RealGroup) (hz : z.coord ∈ K.baseChange ℝ) (x : D.Space) :
    f (z • x) = f x := by
  let := D.metricSpace
  have hspan : Submodule.span ℝ (Set.range (fun i => D.periodicRealDirection (b i))) =
      K.baseChange ℝ :=
    (D.periodicRealDirection_span (fun i => (b i : L))).trans
      (real_span_rational_family K (fun i => (b i : L)) (span_submodule_basis K b))
  have h := central_span_character (fun i => D.periodicRealDirection (b i))
    (fun i => D.periodicRealDirection_central (b i) (hK (b i).property))
    (0 : (ℝ ⊗[ℚ] L) →ₗ[ℝ] ℝ) f (fun i r y => by
      have hi := hf i (r : CircleFourier.Circle) y
      rw [D.centralRationalCircle_act_coe] at hi
      simpa only [LinearMap.zero_apply, mul_zero, AddCircle.coe_zero, character_zero, one_mul] using hi)
    (hspan.symm ▸ hz) x
  simpa only [LinearMap.zero_apply, AddCircle.coe_zero, character_zero, one_mul] using h

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SimultaneousPolynomialSymbolSplitting
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

@[simp] theorem realPolynomialSymbolLift_log (g : F.RealPolynomialSymbolGroup w) :
    ((F.realPolynomialSymbolLift b ω hlayers w g).coord :
      VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) = F.realSymbolRepresentative b ω hlayers w g.coord := rfl

theorem exists_realPolynomial_symbol_factorization
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (E P R : F.RealPolynomialSymbolGroup w)
    (h : E * P * R = F.realPolynomialSymbolHom b ω hlayers w g) :
    ∃ e p r : (F.realification.adaptedPolynomialFiltration w).Group,
      e * p * r = g ∧
      (e.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) = F.realSymbolRepresentative b ω hlayers w E.coord ∧
      (r.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) = F.realSymbolRepresentative b ω hlayers w R.coord ∧
      F.realPolynomialSymbolHom b ω hlayers w p = P := by
  let e := F.realPolynomialSymbolLift b ω hlayers w E
  let r := F.realPolynomialSymbolLift b ω hlayers w R
  refine ⟨e, e⁻¹ * g * r⁻¹, r, ?_, rfl, rfl, ?_⟩
  · simp [mul_assoc]
  · rw [map_mul, map_mul, map_inv, map_inv, ← h]
    simp [e, r, mul_assoc]

theorem exists_realPolynomial_controlled_symbol_factorization
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M) (l : ℕ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (E P R : F.RealPolynomialSymbolGroup w)
    (h : E * P * R = F.realPolynomialSymbolHom b ω hlayers w g)
    (hE : F.SymbolSlowBound b ω hlayers w T M E)
    (hR : F.SymbolRationalGrid b ω hlayers w l R) :
    ∃ e p r : (F.realification.adaptedPolynomialFiltration w).Group,
      e * p * r = g ∧
      F.realPolynomialSymbolHom b ω hlayers w p = P ∧
      (∀ α i, |(b.baseChange ℝ).repr
        (coefficients (e.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
          M / monomialScale T α) ∧
      ((fun z : (σ →₀ ℕ) × ι => (b.baseChange ℝ).repr
        (coefficients (r.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈
          realDenominatorGrid l) ∧
      coefficients (e.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
      coefficients (r.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
      coefficients (p.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 =
        coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 := by
  obtain ⟨e, p, r, hepr, he, hr, hp⟩ :=
    F.exists_realPolynomial_symbol_factorization b ω hlayers w g E P R h
  have he0 : coefficients (e.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 := by
    rw [he]
    exact F.realSymbolRepresentative_constant b ω hlayers w E.coord
  have hr0 : coefficients (r.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 := by
    rw [hr]
    exact F.realSymbolRepresentative_constant b ω hlayers w R.coord
  refine ⟨e, p, r, hepr, hp, ?_, ?_, he0, hr0,
    F.realification.polynomial_factor_middle_constant w g e p r hepr he0 hr0⟩
  · rw [he]
    exact F.realSymbolRepresentative_slow_coefficients b ω hlayers w T hT hM E hE
  · rw [hr]
    exact F.realSymbolRepresentative_rational_coefficients b ω hlayers w l R hR

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

theorem exists_simultaneous_polynomial_symbol_splitting (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ η L : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype η]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (U : η → LieSubalgebra ℚ (F.PolynomialSymbol w)) (v : η → κ → F.PolynomialSymbol w),
      (∀ j, Submodule.span ℚ (Set.range (v j)) = (U j).toSubmodule) →
      (∀ j, BasisBlockInvariant (F.polynomialSymbolBasis b ω hlayers w)
        (fun z => z.val.1) (U j).toSubmodule) →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card κ : ℝ) ≤ p → (Fintype.card η : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      (∀ j i z, RationalHeightLE ((F.polynomialSymbolBasis b ω hlayers w).repr (v j i) z) H) →
      ∀ T : σ → ℝ, (∀ i, Real.exp ((p + 2) ^ C) ≤ T i) →
      ∀ (g : (F.realification.adaptedPolynomialFiltration w).Group)
        (E P R : η → F.RealPolynomialSymbolGroup w),
      (∀ j, E j * P j * R j = F.realPolynomialSymbolHom b ω hlayers w g) →
      (∀ j, (P j).coord ∈ realificationLieSubalgebra (U j)) →
      (∀ j, F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) (E j)) →
      (∀ j, F.SymbolRationalGrid b ω hlayers w l (R j)) →
      ∃ (m : ℕ) (e₀ p₀ r₀ : (F.realification.adaptedPolynomialFiltration w).Group),
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧ l ∣ m ∧
        e₀ * p₀ * r₀ = g ∧
        (F.realPolynomialSymbolHom b ω hlayers w p₀).coord ∈
          realificationLieSubalgebra (⨅ j, U j) ∧
        (∀ α i, |(b.baseChange ℝ).repr
          (coefficients (e₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
            Real.exp ((p + 2) ^ C) / monomialScale T α) ∧
        ((fun z : (σ →₀ ℕ) × ι => (b.baseChange ℝ).repr
          (coefficients (r₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈
            realDenominatorGrid m) ∧
        coefficients (e₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (r₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (p₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 =
          coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 := by
  obtain ⟨C, hC, hsplit⟩ := exists_simultaneous_symbol_splitting s a
  refine ⟨C, hC, ?_⟩
  intro σ ι κ η L _ _ _ _ _ _ F b ω hlayers w hw U v hspan hblock H l p hH hl hp
    hι hσ hκ hη hHp hlp hb hv T hT g E P R hX hP hE hR
  obtain ⟨m, E₀, P₀, R₀, hm, hmp, hlm, hprod, hmid, hslow, hrat⟩ :=
    hsplit F b ω hlayers w hw U v hspan hblock H l p hH hl hp
      hι hσ hκ hη hHp hlp hb hv T hT (F.realPolynomialSymbolHom b ω hlayers w g)
      E P R hX hP hE hR
  have hTpos : ∀ i, 0 < T i := fun i => (Real.exp_pos _).trans_le (hT i)
  obtain ⟨e₀, p₀, r₀, hepr, hp₀, he, hr, he0, hr0, hp0⟩ :=
    F.exists_realPolynomial_controlled_symbol_factorization b ω hlayers w T hTpos
      (Real.exp_nonneg _) m g E₀ P₀ R₀ hprod hslow hrat
  refine ⟨m, e₀, p₀, r₀, hm, hmp, hlm, hepr, ?_, he, hr, he0, hr0, hp0⟩
  rw [hp₀]
  exact hmid

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialSymbolBounds
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

theorem polynomialSlowBound_symbol (T : σ → ℝ) (M : ℝ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialSlowBound b w T M g) :
    F.SymbolSlowBound b ω hlayers w T M (F.realPolynomialSymbolHom b ω hlayers w g) := by
  intro z
  change |((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr
    (F.realSymbolOfPolynomial b ω hlayers w g.coord) z| ≤ _
  rw [F.realSymbolOfPolynomial_coordinate]
  exact hg z.val.1 z.val.2

theorem polynomialRationalGrid_symbol (m : ℕ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialRationalGrid b w m g) :
    F.SymbolRationalGrid b ω hlayers w m (F.realPolynomialSymbolHom b ω hlayers w g) := by
  obtain ⟨a, ha⟩ := hg
  refine ⟨fun z => a z.val, ?_⟩
  funext z
  change (a z.val : ℝ) = (m : ℝ) *
    ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr
      (F.realSymbolOfPolynomial b ω hlayers w g.coord) z
  rw [F.realSymbolOfPolynomial_coordinate]
  exact congrFun ha z.val

theorem realPolynomialSymbolHom_eq_of_quotient_eq
    (g h : (F.realification.adaptedPolynomialFiltration w).Group)
    (hgh : F.realification.polynomialSymbolHom w g = F.realification.polynomialSymbolHom w h) :
    F.realPolynomialSymbolHom b ω hlayers w g = F.realPolynomialSymbolHom b ω hlayers w h := by
  apply NilpotentLieBCHGroup.ext
  exact (F.realSymbolOfPolynomial_eq_iff_symbolMap_eq b ω hlayers w g.coord h.coord).mpr
    (congrArg NilpotentLieBCHGroup.coord hgh)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SubspacePolynomialCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

variable {L ν σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ν] {E : Submodule ℚ L}

theorem bracketSystemLift_injective (e : Basis ν ℚ E) : Function.Injective (bracketSystemLift e) := by
  intro x y h
  apply (e.baseChange ℝ).equivFun.symm.injective
  exact realification_subtype_injective E h

theorem exists_subspace_coordinate_polynomial (e : Basis ν ℚ E)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (hP : ∀ α, coefficients P α ∈ E.baseChange ℝ) :
    ∃ Q : VectorPolynomial σ ℚ (ν → ℝ),
      map ((bracketSystemLift e).restrictScalars ℚ) Q = P ∧
        ∀ α, coefficients P α = 0 → coefficients Q α = 0 := by
  classical
  choose v hv using fun α : σ →₀ ℕ => exists_subspace_basis_coordinates e (coefficients P α) (hP α)
  have hzero (α : σ →₀ ℕ) (hα : coefficients P α = 0) : v α = 0 := by
    apply bracketSystemLift_injective e
    rw [hv, hα, map_zero]
  let C : (σ →₀ ℕ) →₀ (ν → ℝ) := {
    support := (coefficients P).support
    toFun := v
    mem_support_toFun := by
      intro α
      rw [Finsupp.mem_support_iff]
      constructor
      · intro h hα
        apply h
        rw [← hv α, hα, map_zero]
      · intro h hα
        exact h (hzero α hα) }
  let Q : VectorPolynomial σ ℚ (ν → ℝ) := coefficients.symm C
  have hcoeff (α : σ →₀ ℕ) : coefficients Q α = v α := by
    change coefficients (coefficients.symm C) α = v α
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hmap : map ((bracketSystemLift e).restrictScalars ℚ) Q = P := by
    apply coefficients.injective
    apply Finsupp.ext
    intro α
    rw [coefficients_map]
    change bracketSystemLift e (coefficients Q α) = _
    rw [hcoeff]
    exact hv α
  refine ⟨Q, hmap, ?_⟩
  intro α hα
  rw [hcoeff]
  exact hzero α hα

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.PolynomialBCHRemoval
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

namespace VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def bchRemove (s : ℕ) (A P B : VectorPolynomial σ ℚ L) :
    VectorPolynomial σ ℚ L := lieBCH s (lieBCH s (-A) P) (-B)

theorem bchRemove_factorization {s : ℕ} (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (A P B : VectorPolynomial σ ℚ L) :
    lieBCH s (lieBCH s A (bchRemove s A P B)) B = P := by
  let a : NilpotentLieBCHGroup.PolynomialGroup σ hnil := ⟨A⟩
  let g : NilpotentLieBCHGroup.PolynomialGroup σ hnil := ⟨P⟩
  let c : NilpotentLieBCHGroup.PolynomialGroup σ hnil := ⟨B⟩
  have h : a * (a⁻¹ * g * c⁻¹) * c = g := by group
  exact congrArg NilpotentLieBCHGroup.coord h

theorem eval₂_bchRemove [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
    (s : ℕ) (A P B : VectorPolynomial σ ℚ L) (t : σ → ℝ) :
    eval₂ t (bchRemove s A P B) = lieBCH s (lieBCH s (-eval₂ t A) (eval₂ t P)) (-eval₂ t B) := by
  have h₁ := map_lieBCH (eval₂Lie (R := ℚ) (S := ℝ) (L := L) t) s (lieBCH s (-A) P) (-B)
  have h₂ := map_lieBCH (eval₂Lie (R := ℚ) (S := ℝ) (L := L) t) s (-A) P
  rw [h₂] at h₁
  simp only [map_neg, eval₂Lie_apply] at h₁
  exact h₁

theorem bchRemove_constant {s : ℕ} (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (A P B : VectorPolynomial σ ℚ L) (hA : coefficients A 0 = 0) (hB : coefficients B 0 = 0) :
    coefficients (bchRemove s A P B) 0 = coefficients P 0 := by
  have h₁ := eval_lieBCH (fun _ : σ => (0 : ℚ)) s (lieBCH s (-A) P) (-B)
  have h₂ := eval_lieBCH (fun _ : σ => (0 : ℚ)) s (-A) P
  rw [h₂] at h₁
  simp only [map_neg, eval_zero_eq_coefficient, hA, hB, neg_zero] at h₁
  apply h₁.trans
  change ((1 : NilpotentLieBCHGroup L s hnil) * ⟨coefficients P 0⟩ * 1).coord = _
  simp only [one_mul, mul_one]

theorem bchRemove_coefficients_mem (U : LieSubalgebra ℚ L) (s : ℕ)
    (A P B : VectorPolynomial σ ℚ L)
    (hA : ∀ α, coefficients A α ∈ U) (hP : ∀ α, coefficients P α ∈ U)
    (hB : ∀ α, coefficients B α ∈ U) :
    ∀ α, coefficients (bchRemove s A P B) α ∈ U := by
  let W := coefficientLieSubalgebra (σ := σ) U
  have ha : A ∈ W := hA
  have hp : P ∈ W := hP
  have hb : B ∈ W := hB
  exact lieBCH_mem W s (lieBCH_mem W s (W.neg_mem ha) hp) (W.neg_mem hb)

end VectorPolynomial

namespace NilpotentLieFiltration

open VectorPolynomial

variable {σ L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

include hlayers in
theorem polynomial_bchRemove_grades (E : Submodule ℝ (ℝ ⊗[ℚ] L)) (j : ℕ)
    (hE : ∀ x ∈ E, basisGradeProjection (b.baseChange ℝ) w j x = x)
    (A P B : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hA : ∀ α, coefficients A α ∈ E) (hB : ∀ α, coefficients B α ∈ E) :
    map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) (bchRemove s A P B) =
      map ((basisGradeProjection (b.baseChange ℝ) w j).restrictScalars ℚ) P - A - B ∧
      ∀ d < j, map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) (bchRemove s A P B) =
        map ((basisGradeProjection (b.baseChange ℝ) w d).restrictScalars ℚ) P := by
  have heq (X Y : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
      (h : ∀ t : σ → ℝ, eval₂ t X = eval₂ t Y) : X = Y := by
    apply sub_eq_zero.mp
    apply eq_zero_of_eval₂_zero (K := ℝ)
    intro t
    rw [map_sub, h t, sub_self]
  have hvalues (t : σ → ℝ) :
      basisGradeProjection (b.baseChange ℝ) w j
          (lieBCH s (lieBCH s (-eval₂ t A) (eval₂ t P)) (-eval₂ t B)) =
        basisGradeProjection (b.baseChange ℝ) w j (eval₂ t P) - eval₂ t A - eval₂ t B ∧
      ∀ d < j, basisGradeProjection (b.baseChange ℝ) w d
          (lieBCH s (lieBCH s (-eval₂ t A) (eval₂ t P)) (-eval₂ t B)) =
        basisGradeProjection (b.baseChange ℝ) w d (eval₂ t P) := by
    have ha := hE _ ((eval₂_mem_iff_coefficients E A).mpr hA t)
    have hc := hE _ ((eval₂_mem_iff_coefficients E B).mpr hB t)
    have hal : eval₂ t A ∈ F.realification.layer j := by
      simpa only [ha] using F.realGradeProjection_mem_layer b w hlayers j (eval₂ t A)
    have hcl : eval₂ t B ∈ F.realification.layer j := by
      simpa only [hc] using F.realGradeProjection_mem_layer b w hlayers j (eval₂ t B)
    have hcurrent := F.real_correction_current_grade b w hlayers j
      ⟨eval₂ t A⟩ ⟨eval₂ t P⟩ ⟨eval₂ t B⟩ hal hcl
    have hbelow := F.real_correction_preserves_grades_below b w hlayers j
      ⟨eval₂ t A⟩ ⟨eval₂ t P⟩ ⟨eval₂ t B⟩ hal hcl
    change basisGradeProjection (b.baseChange ℝ) w j
      (lieBCH s (lieBCH s (-eval₂ t A) (eval₂ t P)) (-eval₂ t B)) = _ at hcurrent
    rw [ha, hc] at hcurrent
    exact ⟨hcurrent, hbelow⟩
  constructor
  · apply heq
    intro t
    simp only [eval₂_map, eval₂_bchRemove, map_sub]
    exact (hvalues t).1
  · intro d hd
    apply heq
    intro t
    simp only [eval₂_map, eval₂_bchRemove]
    exact (hvalues t).2 d hd

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SymbolFactorizationTransport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {σ V : Type*} [AddCommGroup V] [Module ℚ V]

theorem eval_rational_affine (w : σ → ℕ) (r : ℚ) (h x : σ → ℚ)
    (p : VectorPolynomial σ ℚ V) :
    eval x (weightedDilation w r (translate h p)) =
      eval (fun i => r ^ w i * x i + h i) p := by
  rw [eval_weightedDilation, eval_translate]

end Erdos3.VectorPolynomial

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem SymbolFactorizationIn.dilate_ratio
    {S T : σ → ℝ} {X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)}
    {p q : ℝ} {D : ℕ} {U : LieSubalgebra ℚ F.AssociatedGraded}
    (h : F.SymbolFactorizationIn b ω hF S X p D U)
    (a : ℤ) (d : ℕ) (ha : a ≠ 0) (hd : 0 < d)
    (hS : ∀ i, 0 < S i) (hT : ∀ i, 0 < T i) (hq : 0 ≤ q)
    (hphysical : ∀ i, Real.exp (-q) * (|(((a : ℚ) / d : ℚ) : ℝ)| * T i) ≤ S i) :
    F.SymbolFactorizationIn b ω hF T
      (F.realPolynomialSymbolDilationHom (fun _ => 1) ((a : ℚ) / d) X)
      (p + (s : ℝ) * q) (D * d ^ s) U := by
  have hr : (a : ℚ) / d ≠ 0 := div_ne_zero (by exact_mod_cast ha) (by exact_mod_cast hd.ne')
  let φ := F.realPolynomialSymbolDilationHom (fun _ : σ => 1) ((a : ℚ) / d)
  obtain ⟨E, P, R, hprod, hE, hR, hP⟩ := h
  refine ⟨φ E, φ P, φ R, ?_, ?_, ?_, ?_⟩
  · simpa only [map_mul] using congrArg φ hprod
  · exact F.symbolSlowBound_dilation_physical b ω hF S T hS hT p q hq _ hr hphysical E hE
  · exact F.symbolRationalGrid_dilation_ratio b ω hF (fun _ => 1) D d a hd R hR
  · exact F.realSymbolDilation_mem_pointwise b ω hF (fun _ => 1) U _ P.coord hP

theorem symbolFactorizationIn_affine_transport
    {S T : σ → ℝ} {p q : ℝ} {D : ℕ} {U : LieSubalgebra ℚ F.AssociatedGraded}
    (f : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (hf : F.realification.Adapted (fun _ => 1) f)
    (h : F.SymbolFactorizationIn b ω hF S
      ⟨F.realSymbolOfPolynomial b ω hF (fun _ => 1) f⟩ p D U)
    (a : ℤ) (d : ℕ) (ha : a ≠ 0) (hd : 0 < d) (shift : σ → ℚ)
    (hS : ∀ i, 0 < S i) (hT : ∀ i, 0 < T i) (hq : 0 ≤ q)
    (hphysical : ∀ i, Real.exp (-q) * (|(((a : ℚ) / d : ℚ) : ℝ)| * T i) ≤ S i) :
    F.SymbolFactorizationIn b ω hF T
      ⟨F.realSymbolOfPolynomial b ω hF (fun _ => 1)
        (weightedDilation (fun _ => 1) ((a : ℚ) / d) (translate shift f))⟩
      (p + (s : ℝ) * q) (D * d ^ s) U := by
  have hsymbol : (⟨F.realSymbolOfPolynomial b ω hF (fun _ => 1)
      (weightedDilation (fun _ => 1) ((a : ℚ) / d) (translate shift f))⟩ :
      F.RealPolynomialSymbolGroup (fun _ : σ => 1)) =
      F.realPolynomialSymbolDilationHom (fun _ => 1) ((a : ℚ) / d)
        ⟨F.realSymbolOfPolynomial b ω hF (fun _ => 1) f⟩ := by
    apply NilpotentLieBCHGroup.ext
    simp only [F.realPolynomialSymbolDilationHom_coord]
    apply realSymbolOfPolynomial_affine
    · exact fun _ => Nat.zero_lt_one
    · exact hf
  rw [hsymbol]
  exact SymbolFactorizationIn.dilate_ratio F b ω hF h a d ha hd hS hT hq hphysical

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NiltestProbabilityProjection
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open CircleFourier
open scoped TensorProduct BigOperators NNReal

variable {σ α L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def averageCircles (T : D.Niltest w)
    (A : let := D.metricSpace; α → IsometricCircleAction D.Space) (is : List α) : D.Niltest w := by
  let := D.metricSpace
  exact {
    orbit := T.orbit
    observable := iteratedCircleAverage A is T.observable
    normBound := T.normBound
    lipBound := T.lipBound
    norm_le := iteratedCircleAverage_norm_le A is T.norm_le
    lipschitz := iteratedCircleAverage_lipschitz A is T.lipschitz }

theorem averageCircles_orbit (T : D.Niltest w)
    (A : let := D.metricSpace; α → IsometricCircleAction D.Space) (is : List α) :
    (T.averageCircles A is).orbit = T.orbit := rfl

theorem averageCircles_complexity (T : D.Niltest w)
    (A : let := D.metricSpace; α → IsometricCircleAction D.Space) (is : List α)
    {p : ℝ} (hT : T.ComplexityLE p) : (T.averageCircles A is).ComplexityLE p := hT

theorem averageCircles_unit_interval (T : D.Niltest w)
    (A : let := D.metricSpace; α → IsometricCircleAction D.Space) (is : List α)
    (hT : T.UnitIntervalValued) : (T.averageCircles A is).UnitIntervalValued := by
  let := D.metricSpace
  exact iteratedCircleAverage_unit_interval A is T.lipschitz hT

theorem averageCircles_invariant (T : D.Niltest w)
    (A : let := D.metricSpace; α → IsometricCircleAction D.Space) (is : List α)
    (hcomm : let := D.metricSpace; ∀ i ∈ is, ∀ j ∈ is, (A i).Commutes (A j))
    (j : α) (hj : j ∈ is) (t : CircleFourier.Circle) (x : D.Space) :
    let := D.metricSpace
    (T.averageCircles A is).observable ((A j).act t x) = (T.averageCircles A is).observable x := by
  let := D.metricSpace
  exact iteratedCircleAverage_invariant A is hcomm T.observable j hj t x

theorem averageCircles_evalCyclic (T : D.Niltest w)
    (A : let := D.metricSpace; α → IsometricCircleAction D.Space) (is : List α)
    (N : ℕ) [NeZero N] (x : σ → ZMod N) :
    (T.averageCircles A is).evalCyclic N x =
      (let := D.metricSpace; iteratedCircleAverage A is T.observable (D.cyclicOrbitPoint T.orbit N x)) := rfl

theorem averageCircles_tested_error (T : D.Niltest (fun _ : Unit => 1))
    (A : let := D.metricSpace; α → IsometricCircleAction D.Space) (is : List α)
    {J : Type*} [Fintype J] (U : J → D.Niltest (fun _ : Unit => 1)) (n : J → α → ℤ)
    (horbit : ∀ j, (U j).orbit = T.orbit) {N : ℕ} [NeZero N] (weight : ZMod N → ℂ)
    {B rho tau : ℝ} (hB : 0 ≤ B) (htau : 0 ≤ tau) (hweight : ∀ x, ‖weight x‖ ≤ B)
    (happrox : ∀ x, ‖T.observable x - ∑ j, (U j).observable x‖ ≤ rho)
    (heigen : let := D.metricSpace; ∀ j i, i ∈ is → ∀ t x,
      (U j).observable ((A i).act t x) = character (n j i • t) * (U j).observable x)
    (hdiscard : ∀ j, ¬ (∀ i ∈ is, n j i = 0) →
      ‖𝔼 x, weight x * (U j).evalCyclic N (fun _ => x)‖ ≤ tau) :
    ‖(𝔼 x, weight x * T.evalCyclic N (fun _ => x)) -
      (𝔼 x, weight x * (T.averageCircles A is).evalCyclic N (fun _ => x))‖ ≤
      2 * B * rho + Fintype.card J * tau := by
  let := D.metricSpace
  let path : ZMod N → D.Space := fun x => D.cyclicOrbitPoint T.orbit N (fun _ => x)
  have heval (j : J) (x : ZMod N) :
      (U j).observable (path x) = (U j).evalCyclic N (fun _ => x) := by
    change (U j).observable (D.cyclicOrbitPoint T.orbit N (fun _ => x)) =
      (U j).observable (D.cyclicOrbitPoint (U j).orbit N (fun _ => x))
    rw [horbit j]
  have hdiscard' (j : J) (hj : ¬ (∀ i ∈ is, n j i = 0)) :
      ‖𝔼 x, weight x * (U j).observable (path x)‖ ≤ tau := by
    simpa only [heval] using hdiscard j hj
  exact iteratedCircleAverage_tested_error A is T.observable (fun j => (U j).observable)
    n path weight T.lipBound (fun j => (U j).lipBound) T.lipschitz (fun j => (U j).lipschitz)
    hB htau hweight happrox heigen hdiscard'

theorem exists_positive_circle_projection (T : D.Niltest (fun _ : Unit => 1))
    (hT : T.UnitIntervalValued) {p : ℝ} (hTc : T.ComplexityLE p)
    (A : let := D.metricSpace; α → IsometricCircleAction D.Space) (is : List α)
    (hcomm : let := D.metricSpace; ∀ i ∈ is, ∀ j ∈ is, (A i).Commutes (A j))
    {J : Type*} [Fintype J] (U : J → D.Niltest (fun _ : Unit => 1)) (n : J → α → ℤ)
    (horbit : ∀ j, (U j).orbit = T.orbit) {N : ℕ} [NeZero N] (weight : ZMod N → ℂ)
    {B rho tau : ℝ} (hB : 0 ≤ B) (htau : 0 ≤ tau) (hweight : ∀ x, ‖weight x‖ ≤ B)
    (happrox : ∀ x, ‖T.observable x - ∑ j, (U j).observable x‖ ≤ rho)
    (heigen : let := D.metricSpace; ∀ j i, i ∈ is → ∀ t x,
      (U j).observable ((A i).act t x) = character (n j i • t) * (U j).observable x)
    (hsignificant : ∀ j, tau < ‖𝔼 x, weight x * (U j).evalCyclic N (fun _ => x)‖ →
      ∀ i ∈ is, n j i = 0) :
    let := D.metricSpace
    ∃ S : D.Niltest (fun _ : Unit => 1), S.UnitIntervalValued ∧ S.ComplexityLE p ∧
      S.orbit = T.orbit ∧
      (∀ i ∈ is, ∀ t x, S.observable ((A i).act t x) = S.observable x) ∧
      ‖(𝔼 x, weight x * T.evalCyclic N (fun _ => x)) -
        (𝔼 x, weight x * S.evalCyclic N (fun _ => x))‖ ≤
        2 * B * rho + Fintype.card J * tau := by
  let := D.metricSpace
  refine ⟨T.averageCircles A is, T.averageCircles_unit_interval A is hT,
    T.averageCircles_complexity A is hTc, T.averageCircles_orbit A is, ?_, ?_⟩
  · intro i hi t x
    exact T.averageCircles_invariant A is hcomm i hi t x
  · apply T.averageCircles_tested_error A is U n horbit weight hB htau hweight happrox heigen
    intro j hj
    exact le_of_not_gt (fun h => hj (hsignificant j h))

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open CircleFourier
open scoped TensorProduct BigOperators NNReal

variable {σ α L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

theorem averageCircles_weighted_error (T : D.Niltest w)
    (A : let := D.metricSpace; α → IsometricCircleAction D.Space) (is : List α)
    {J G : Type*} [Fintype J] [Fintype G] (U : J → D.Niltest w) (n : J → α → ℤ)
    (horbit : ∀ j, (U j).orbit = T.orbit) (path : G → σ → ℤ) (weight : G → ℂ)
    {B rho tau : ℝ} (hmass : (∑ x, ‖weight x‖) ≤ B) (hrho : 0 ≤ rho) (htau : 0 ≤ tau)
    (happrox : ∀ x, ‖T.observable x - ∑ j, (U j).observable x‖ ≤ rho)
    (heigen : let := D.metricSpace; ∀ j i, i ∈ is → ∀ t x,
      (U j).observable ((A i).act t x) = character (n j i • t) * (U j).observable x)
    (hdiscard : ∀ j, ¬ (∀ i ∈ is, n j i = 0) →
      ‖∑ x, weight x * (U j).eval (path x)‖ ≤ tau) :
    ‖(∑ x, weight x * T.eval (path x)) -
      (∑ x, weight x * (T.averageCircles A is).eval (path x))‖ ≤
      2 * B * rho + Fintype.card J * tau := by
  let := D.metricSpace
  let orbitPath : G → D.Space := fun x =>
    QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w (path x) T.orbit)
  have heval (j : J) (x : G) :
      (U j).observable (orbitPath x) = (U j).eval (path x) := by
    change (U j).observable (QuotientGroup.mk
      (D.filtration.realification.polynomialOrbitEval w (path x) T.orbit)) =
      (U j).observable (QuotientGroup.mk
        (D.filtration.realification.polynomialOrbitEval w (path x) (U j).orbit))
    rw [horbit j]
  have hdiscard' (j : J) (hj : ¬ (∀ i ∈ is, n j i = 0)) :
      ‖∑ x, weight x * (U j).observable (orbitPath x)‖ ≤ tau := by
    simpa only [heval] using hdiscard j hj
  exact iteratedCircleAverage_weighted_error A is T.observable (fun j => (U j).observable)
    n orbitPath weight T.lipBound (fun j => (U j).lipBound) T.lipschitz
    (fun j => (U j).lipschitz) hmass hrho htau happrox heigen hdiscard'

theorem exists_positive_circle_projection_family (T : D.Niltest w)
    (hT : T.UnitIntervalValued) {p : ℝ} (hTc : T.ComplexityLE p)
    (A : let := D.metricSpace; α → IsometricCircleAction D.Space) (is : List α)
    (hcomm : let := D.metricSpace; ∀ i ∈ is, ∀ j ∈ is, (A i).Commutes (A j))
    {J β : Type*} {G : β → Type*} [Fintype J] [∀ a, Fintype (G a)]
    (U : J → D.Niltest w) (n : J → α → ℤ) (horbit : ∀ j, (U j).orbit = T.orbit)
    (path : ∀ a, G a → σ → ℤ) (weight : ∀ a, G a → ℂ) (B tau : β → ℝ)
    {rho : ℝ} (hmass : ∀ a, (∑ x, ‖weight a x‖) ≤ B a)
    (hrho : 0 ≤ rho) (htau : ∀ a, 0 ≤ tau a)
    (happrox : ∀ x, ‖T.observable x - ∑ j, (U j).observable x‖ ≤ rho)
    (heigen : let := D.metricSpace; ∀ j i, i ∈ is → ∀ t x,
      (U j).observable ((A i).act t x) = character (n j i • t) * (U j).observable x)
    (hsignificant : ∀ j, (∃ a, tau a < ‖∑ x, weight a x * (U j).eval (path a x)‖) →
      ∀ i ∈ is, n j i = 0) :
    let := D.metricSpace
    ∃ S : D.Niltest w, S.UnitIntervalValued ∧ S.ComplexityLE p ∧ S.orbit = T.orbit ∧
      (∀ i ∈ is, ∀ t x, S.observable ((A i).act t x) = S.observable x) ∧
      ∀ a, ‖(∑ x, weight a x * T.eval (path a x)) -
        (∑ x, weight a x * S.eval (path a x))‖ ≤
          2 * B a * rho + Fintype.card J * tau a := by
  let := D.metricSpace
  refine ⟨T.averageCircles A is, T.averageCircles_unit_interval A is hT,
    T.averageCircles_complexity A is hTc, T.averageCircles_orbit A is, ?_, ?_⟩
  · intro i hi t x
    exact T.averageCircles_invariant A is hcomm i hi t x
  · intro a
    apply T.averageCircles_weighted_error A is U n horbit (path a) (weight a)
      (hmass a) hrho (htau a) happrox heigen
    intro j hj
    exact le_of_not_gt (fun h => hj (hsignificant j ⟨a, h⟩))

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open Module CircleFourier
open scoped TensorProduct BigOperators

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

theorem exists_positive_kernel_projection_family (T : D.Niltest w)
    (hT : T.UnitIntervalValued) {p : ℝ} (hTc : T.ComplexityLE p)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s)
    {J β : Type*} {G : β → Type*} [Fintype J] [∀ a, Fintype (G a)]
    (eta : J → L →ₗ[ℚ] ℚ) (U : J → D.Niltest w)
    (horbit : ∀ j, (U j).orbit = T.orbit)
    (hvertical : ∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
      (U j).observable (z • x) =
        character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x)
    (path : ∀ a, G a → σ → ℤ) (weight : ∀ a, G a → ℂ) (B tau : β → ℝ)
    {rho : ℝ} (hmass : ∀ a, (∑ x, ‖weight a x‖) ≤ B a)
    (hrho : 0 ≤ rho) (htau : ∀ a, 0 ≤ tau a)
    (happrox : ∀ x, ‖T.observable x - ∑ j, (U j).observable x‖ ≤ rho)
    (hkill : ∀ j, (∃ a, tau a < ‖∑ x, weight a x * (U j).eval (path a x)‖) →
      ∀ v ∈ K, eta j v = 0) :
    ∃ S : D.Niltest w, S.UnitIntervalValued ∧ S.ComplexityLE p ∧ S.orbit = T.orbit ∧
      (∀ z : D.RealGroup, z.coord ∈ K.baseChange ℝ →
        ∀ x, S.observable (z • x) = S.observable x) ∧
      ∀ a, ‖(∑ x, weight a x * T.eval (path a x)) -
        (∑ x, weight a x * S.eval (path a x))‖ ≤
          2 * B a * rho + Fintype.card J * tau a := by
  classical
  let := D.metricSpace
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let b := Module.finBasis ℚ K
  let v : Fin (finrank ℚ K) → L := fun i => b i
  have hv (i : Fin (finrank ℚ K)) : v i ∈ D.filtration.layer s := hK (b i).property
  let A : Fin (finrank ℚ K) → IsometricCircleAction D.Space :=
    fun i => D.centralRationalCircle (v i) (hv i)
  have hfreq (j : J) (i : Fin (finrank ℚ K)) : ∃ n : ℤ,
      (∀ t x, (U j).observable ((A i).act t x) = character (n • t) * (U j).observable x) ∧
      (eta j (v i) = 0 → n = 0) :=
    D.exists_centralRationalCircle_frequency (v i) (hv i) (eta j) (U j).observable (hvertical j)
  choose n heigen hzero using hfreq
  let is := List.finRange (finrank ℚ K)
  have hcomm : ∀ i ∈ is, ∀ j ∈ is, (A i).Commutes (A j) :=
    fun i _ j _ => D.centralRationalCircle_commutes (v i) (v j) (hv i) (hv j)
  have hsignificant (j : J)
      (hj : ∃ a, tau a < ‖∑ x, weight a x * (U j).eval (path a x)‖) :
      ∀ i ∈ is, n j i = 0 := by
    intro i _
    exact hzero j i (hkill j hj (v i) (b i).property)
  obtain ⟨S, hS, hSc, hSo, hSinv, herror⟩ := T.exists_positive_circle_projection_family hT hTc
    A is hcomm U n horbit path weight B tau hmass hrho htau happrox
    (fun j i _ => heigen j i) hsignificant
  refine ⟨S, hS, hSc, hSo, ?_, herror⟩
  intro z hz x
  exact D.invariant_of_kernel_circles K hK b S.observable
    (fun i t y => hSinv i (by simp [is]) t y) z hz x

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open CircleFourier
open scoped TensorProduct BigOperators

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

theorem exists_probability_kernel_projection_family (T : D.Niltest w)
    (hT : T.UnitIntervalValued) {p : ℝ} (hTc : T.ComplexityLE p)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s)
    {J β : Type*} {G : β → Type*} [Fintype J] [∀ a, Fintype (G a)]
    (eta : J → L →ₗ[ℚ] ℚ) (U : J → D.Niltest w)
    (horbit : ∀ j, (U j).orbit = T.orbit)
    (hvertical : ∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
      (U j).observable (z • x) =
        character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x)
    (law : ∀ a, FiniteProbabilityWeights (G a)) (path : ∀ a, G a → σ → ℤ)
    (tau : β → ℝ) {rho : ℝ} (hrho : 0 ≤ rho) (htau : ∀ a, 0 ≤ tau a)
    (happrox : ∀ x, ‖T.observable x - ∑ j, (U j).observable x‖ ≤ rho)
    (hkill : ∀ j, (∃ a, tau a < ‖(law a).complexMean (fun x => (U j).eval (path a x))‖) →
      ∀ v ∈ K, eta j v = 0) :
    ∃ S : D.Niltest w, S.UnitIntervalValued ∧ S.ComplexityLE p ∧ S.orbit = T.orbit ∧
      (∀ z : D.RealGroup, z.coord ∈ K.baseChange ℝ →
        ∀ x, S.observable (z • x) = S.observable x) ∧
      ∀ a, ‖(law a).complexMean (fun x => T.eval (path a x)) -
        (law a).complexMean (fun x => S.eval (path a x))‖ ≤
          2 * rho + Fintype.card J * tau a := by
  have hmass (a : β) : (∑ x, ‖((law a).weight x : ℂ)‖) ≤ 1 := by
    have hnorm (x : G a) : ‖((law a).weight x : ℂ)‖ = (law a).weight x := by
      rw [Complex.norm_real, Real.norm_of_nonneg ((law a).nonneg x)]
    simp_rw [hnorm]
    exact (law a).total.le
  simpa only [FiniteProbabilityWeights.complexMean, mul_one] using
    T.exists_positive_kernel_projection_family hT hTc K hK eta U horbit hvertical path
      (fun a x => ((law a).weight x : ℂ)) (fun _ => 1) tau hmass hrho htau happrox hkill

theorem exists_finset_kernel_projection_family (T : D.Niltest w)
    (hT : T.UnitIntervalValued) {p : ℝ} (hTc : T.ComplexityLE p)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s)
    {J β : Type*} [Fintype J]
    (eta : J → L →ₗ[ℚ] ℚ) (U : J → D.Niltest w)
    (horbit : ∀ j, (U j).orbit = T.orbit)
    (hvertical : ∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
      (U j).observable (z • x) =
        character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x)
    (boxes : β → Finset (σ → ℤ)) (hboxes : ∀ a, (boxes a).Nonempty)
    (tau : β → ℝ) {rho : ℝ} (hrho : 0 ≤ rho) (htau : ∀ a, 0 ≤ tau a)
    (happrox : ∀ x, ‖T.observable x - ∑ j, (U j).observable x‖ ≤ rho)
    (hkill : ∀ j, (∃ a, tau a < ‖𝔼 x ∈ boxes a, (U j).eval x‖) →
      ∀ v ∈ K, eta j v = 0) :
    ∃ S : D.Niltest w, S.UnitIntervalValued ∧ S.ComplexityLE p ∧ S.orbit = T.orbit ∧
      (∀ z : D.RealGroup, z.coord ∈ K.baseChange ℝ →
        ∀ x, S.observable (z • x) = S.observable x) ∧
      ∀ a, ‖(𝔼 x ∈ boxes a, T.eval x) - (𝔼 x ∈ boxes a, S.eval x)‖ ≤
        2 * rho + Fintype.card J * tau a := by
  let law (a : β) := FiniteProbabilityWeights.uniformFinset (boxes a) (hboxes a)
  have hkill' : ∀ j, (∃ a, tau a < ‖(law a).complexMean (fun x => (U j).eval x.val)‖) →
      ∀ v ∈ K, eta j v = 0 := by
    simpa only [law, FiniteProbabilityWeights.uniformFinset_complexMean] using hkill
  simpa only [law, FiniteProbabilityWeights.uniformFinset_complexMean] using
    T.exists_probability_kernel_projection_family hT hTc K hK eta U horbit hvertical
      law (fun _ x => x.val) tau hrho htau happrox hkill'

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

