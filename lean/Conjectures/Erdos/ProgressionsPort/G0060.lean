import Conjectures.Erdos.ProgressionsPort.G0056

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.CoefficientRowEvaluation
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem boundedSiteMatrix_natAbs_le {K S : Type*} (h : ℕ) (site : S → K → ℤ)
    {L : ℕ} (hL : 1 ≤ L) (hsite : ∀ s k, (site s k).natAbs ≤ L)
    (s : S) (d : BoundedCoefficientExponent K h) :
    (boundedSiteMatrix h site s d).natAbs ≤ L ^ h := by
  classical
  change (∏ k ∈ d.val.support, site s k ^ d.val k).natAbs ≤ L ^ h
  rw [show (∏ k ∈ d.val.support, site s k ^ d.val k).natAbs =
      ∏ k ∈ d.val.support, (site s k ^ d.val k).natAbs from
    map_prod Int.natAbsHom _ _]
  simp only [Int.natAbs_pow]
  calc
    _ ≤ ∏ k ∈ d.val.support, L ^ d.val k :=
      Finset.prod_le_prod (fun k _ => Nat.pow_le_pow_left (hsite s k) _)
    _ = L ^ d.val.degree := by rw [Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ L ^ h := Nat.pow_le_pow_right hL d.property

theorem boundedSiteMatrix_height {K S : Type*} (h : ℕ) (site : S → K → ℤ)
    {L : ℕ} (hL : 1 ≤ L) (hsite : ∀ s k, (site s k).natAbs ≤ L)
    (s : S) (d : BoundedCoefficientExponent K h) :
    RationalHeightLE (boundedSiteMatrix h site s d : ℚ) (L ^ h) := by
  constructor
  · simpa using boundedSiteMatrix_natAbs_le h site hL hsite s d
  · simpa using Nat.one_le_pow h L hL

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

theorem emptyCoefficientExponent_eq (h : ℕ) (d : BoundedCoefficientExponent Empty h) :
    d = zeroCoefficientExponent Empty h := by
  apply Subtype.ext
  ext i
  exact isEmptyElim i

noncomputable def constantCoefficientArray {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) : CoefficientArray (K := Empty) U →ₗ[ℝ] CoefficientArray (K := K) U where
  toFun x s := if s.2.val = 0 then x ⟨s.1, zeroCoefficientExponent Empty (s.1.val + 1)⟩ else 0
  map_add' x y := by
    funext s
    by_cases hs : s.2.val = 0 <;> simp [hs]
  map_smul' c x := by
    funext s
    by_cases hs : s.2.val = 0 <;> simp [hs]

theorem constantCoefficientArray_preserves_lattice {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (x : CoefficientArray (K := Empty) U)
    (hx : x ∈ coefficientIntegerLattice U) :
    constantCoefficientArray (K := K) U x ∈ coefficientIntegerLattice U := by
  intro s a
  by_cases hs : s.2.val = 0
  · simpa only [constantCoefficientArray, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_left hs] using
      hx ⟨s.1, zeroCoefficientExponent Empty (s.1.val + 1)⟩ a
  · exact ⟨0, by simp [constantCoefficientArray, hs]⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

noncomputable def coefficientEvaluationArray {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ) :
    CoefficientArray (K := K) U →ₗ[ℝ] CoefficientArray (K := Empty) U where
  toFun x s := ∑ d : BoundedCoefficientExponent K (s.1.val + 1),
    (boundedSiteMatrix (s.1.val + 1) (fun _ : Unit => t) () d : ℝ) • x ⟨s.1, d⟩
  map_add' x y := by
    funext s
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext s
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro d _
    rw [mul_comm]

theorem coefficientEvaluationArray_preserves_lattice {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (x : CoefficientArray (K := K) U) (hx : x ∈ coefficientIntegerLattice U) :
    coefficientEvaluationArray U t x ∈ coefficientIntegerLattice U := by
  choose z hz using hx
  intro s a
  refine ⟨∑ d : BoundedCoefficientExponent K (s.1.val + 1),
    boundedSiteMatrix (s.1.val + 1) (fun _ : Unit => t) () d * z ⟨s.1, d⟩ a, ?_⟩
  change ((∑ d : BoundedCoefficientExponent K (s.1.val + 1),
    (boundedSiteMatrix (s.1.val + 1) (fun _ : Unit => t) () d : ℝ) •
      (x ⟨s.1, d⟩ : U s.1)) : U s.1).val a = _
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, hz, Int.cast_sum, Int.cast_mul]

theorem coefficientEvaluationArray_constant {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ)
    (x : CoefficientArray (K := Empty) U) :
    coefficientEvaluationArray U t (constantCoefficientArray U x) = x := by
  funext s
  rcases s with ⟨j, d⟩
  have hd := emptyCoefficientExponent_eq (j.val + 1) d
  subst d
  change (∑ d : BoundedCoefficientExponent K (j.val + 1),
    (boundedSiteMatrix (j.val + 1) (fun _ : Unit => t) () d : ℝ) •
      (if d.val = 0 then x ⟨j, zeroCoefficientExponent Empty (j.val + 1)⟩ else 0)) =
    x ⟨j, zeroCoefficientExponent Empty (j.val + 1)⟩
  rw [Finset.sum_eq_single (zeroCoefficientExponent K (j.val + 1))]
  · simp only [zeroCoefficientExponent, boundedSiteMatrix, Finsupp.prod_zero_index,
      Int.cast_one, ite_true, one_smul]
  · intro d _ hd
    have hd0 : d.val ≠ 0 := fun he => hd (Subtype.ext he)
    simp [hd0]
  · simp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

noncomputable def coefficientLayerInsertion {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (j : Fin m) :
    (BoundedCoefficientExponent K (j.val + 1) → U j) →ₗ[ℝ] CoefficientArray (K := K) U where
  toFun v s := (LinearMap.single ℝ (fun k : Fin m => BoundedCoefficientExponent K (k.val + 1) → U k) j v) s.1 s.2
  map_add' v w := by
    funext s
    simp only [map_add, Pi.add_apply]
  map_smul' c v := by
    funext s
    simp only [map_smul, RingHom.id_apply, Pi.smul_apply]

theorem coefficientLayerInsertion_same {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (j : Fin m)
    (v : BoundedCoefficientExponent K (j.val + 1) → U j)
    (d : BoundedCoefficientExponent K (j.val + 1)) :
    coefficientLayerInsertion U j v ⟨j, d⟩ = v d := by
  simp [coefficientLayerInsertion]

theorem coefficientLayerInsertion_ne {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (j k : Fin m) (h : k ≠ j)
    (v : BoundedCoefficientExponent K (j.val + 1) → U j)
    (d : BoundedCoefficientExponent K (k.val + 1)) :
    coefficientLayerInsertion U j v ⟨k, d⟩ = 0 := by
  simp [coefficientLayerInsertion, h]

theorem coefficientArrayFunctional_layerInsertion {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) (j : Fin m)
    (v : BoundedCoefficientExponent K (j.val + 1) → U j) :
    coefficientArrayFunctional U frequency (coefficientLayerInsertion U j v) =
      subspaceArrayFunctional (U j) (fun d a => (frequency j d.val a : ℝ)) v := by
  change (∑ s : CoefficientSlot K m, ∑ a, (frequency s.1 s.2.val a : ℝ) *
    (coefficientLayerInsertion U j v s).val a) = _
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp only [coefficientLayerInsertion_same]
    rfl
  · intro k _ hkj
    simp only [coefficientLayerInsertion_ne U j k hkj, ZeroMemClass.coe_zero,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  · simp

theorem coefficientEvaluationArray_layerInsertion {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) (t : K → ℤ) (j : Fin m)
    (v : BoundedCoefficientExponent K (j.val + 1) → U j) :
    coefficientEvaluationArray U t (coefficientLayerInsertion U j v) =
      coefficientLayerInsertion (K := Empty) U j
        (fun _ => ∑ d, (boundedSiteMatrix (j.val + 1) (fun _ : Unit => t) () d : ℝ) • v d) := by
  funext s
  rcases s with ⟨k, d⟩
  by_cases hk : k = j
  · subst k
    simp only [coefficientEvaluationArray, LinearMap.coe_mk, AddHom.coe_mk,
      coefficientLayerInsertion_same]
  · simp only [coefficientEvaluationArray, LinearMap.coe_mk, AddHom.coe_mk,
      coefficientLayerInsertion_ne U j k hk, smul_zero, Finset.sum_const_zero]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {K : Type*} {m : ℕ} {J : Fin m → Type*}
  (U : ∀ j, Submodule ℝ (J j → ℝ))

noncomputable def coefficientLayerEndomorphism
    (R : ∀ j, (BoundedCoefficientExponent K (j.val + 1) → U j) →ₗ[ℝ]
      (BoundedCoefficientExponent K (j.val + 1) → U j)) :
    CoefficientArray (K := K) U →ₗ[ℝ] CoefficientArray (K := K) U :=
  LinearMap.pi (fun s => (LinearMap.proj s.2).comp ((R s.1).comp (coefficientLayerArray U s.1)))

theorem coefficientLayerEndomorphism_insertion
    (R : ∀ j, (BoundedCoefficientExponent K (j.val + 1) → U j) →ₗ[ℝ]
      (BoundedCoefficientExponent K (j.val + 1) → U j)) (j : Fin m)
    (v : BoundedCoefficientExponent K (j.val + 1) → U j) :
    coefficientLayerEndomorphism U R (coefficientLayerInsertion U j v) =
      coefficientLayerInsertion U j (R j v) := by
  funext s
  rcases s with ⟨k, d⟩
  by_cases hk : k = j
  · subst k
    change R j (fun e => coefficientLayerInsertion U j v ⟨j, e⟩) d = _
    simp only [coefficientLayerInsertion_same]
  · change R k (fun e => coefficientLayerInsertion U j v ⟨k, e⟩) d = _
    simp only [coefficientLayerInsertion_ne U j k hk]
    change R k 0 d = 0
    rw [map_zero, Pi.zero_apply]

theorem coefficientLayerEndomorphism_preserves_lattice
    (R : ∀ j, (BoundedCoefficientExponent K (j.val + 1) → U j) →ₗ[ℝ]
      (BoundedCoefficientExponent K (j.val + 1) → U j))
    (hR : ∀ j x, x ∈ subspaceArrayIntegerLattice _ (U j) →
      R j x ∈ subspaceArrayIntegerLattice _ (U j))
    (x : CoefficientArray (K := K) U) (hx : x ∈ coefficientIntegerLattice U) :
    coefficientLayerEndomorphism U R x ∈ coefficientIntegerLattice U := by
  intro s a
  exact hR s.1 (coefficientLayerArray U s.1 x)
    (coefficientLayerArray_preserves_lattice U s.1 x hx) s.2 a

theorem coefficientArrayFunctional_endomorphism_zero_iff [Fintype K] [∀ j, Fintype (J j)]
    (R : ∀ j, (BoundedCoefficientExponent K (j.val + 1) → U j) →ₗ[ℝ]
      (BoundedCoefficientExponent K (j.val + 1) → U j))
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) :
    (coefficientArrayFunctional U frequency).comp (coefficientLayerEndomorphism U R) = 0 ↔
      ∀ j, (subspaceArrayFunctional (U j) (fun d => fun a => (frequency j d.val a : ℝ))).comp
        (R j) = 0 := by
  constructor
  · intro h j
    apply LinearMap.ext
    intro v
    have hv := DFunLike.congr_fun h (coefficientLayerInsertion U j v)
    simpa only [LinearMap.comp_apply, coefficientLayerEndomorphism_insertion,
      coefficientArrayFunctional_layerInsertion, LinearMap.zero_apply] using hv
  · intro h
    apply LinearMap.ext
    intro x
    change (∑ s : CoefficientSlot K m, ∑ a,
      (frequency s.1 s.2.val a : ℝ) * ((coefficientLayerEndomorphism U R x) s).val a) = 0
    rw [Fintype.sum_sigma]
    apply Finset.sum_eq_zero
    intro j _
    exact DFunLike.congr_fun (h j) (coefficientLayerArray U j x)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {K S : Type*} [Fintype K] [Fintype S] {m : ℕ}
  {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))

noncomputable def coefficientSiteResidual (site : S → K → ℤ) (q : Fin m → ℕ)
    (T : ∀ j : Fin m, Matrix (BoundedCoefficientExponent K (j.val + 1)) S ℤ) :
    CoefficientArray (K := K) U →ₗ[ℝ] CoefficientArray (K := K) U :=
  coefficientLayerEndomorphism U (fun j =>
    scaledLinearResidual (matrixModuleAction (fun s d => (boundedSiteMatrix (j.val + 1) site s d : ℝ)))
      (matrixModuleAction (fun d s => (T j d s : ℝ))) (q j : ℝ))

theorem coefficientSiteResidual_preserves_lattice (site : S → K → ℤ) (q : Fin m → ℕ)
    (T : ∀ j : Fin m, Matrix (BoundedCoefficientExponent K (j.val + 1)) S ℤ)
    (x : CoefficientArray (K := K) U) (hx : x ∈ coefficientIntegerLattice U) :
    coefficientSiteResidual U site q T x ∈ coefficientIntegerLattice U :=
  coefficientLayerEndomorphism_preserves_lattice U _
    (fun j x hx => scaledSiteResidual_preserves_lattice (U j) _ (T j) (q j) x hx) x hx

theorem coefficientSiteResidual_zero_iff [∀ j, Fintype (J j)]
    (site : S → K → ℤ) (q : Fin m → ℕ)
    (T : ∀ j : Fin m, Matrix (BoundedCoefficientExponent K (j.val + 1)) S ℤ)
    (hq : ∀ j, 0 < q j)
    (hT : ∀ j (x : BoundedCoefficientExponent K (j.val + 1) → U j),
      matrixModuleAction (fun s d => (boundedSiteMatrix (j.val + 1) site s d : ℝ))
        (matrixModuleAction (fun d s => (T j d s : ℝ))
          (matrixModuleAction (fun s d => (boundedSiteMatrix (j.val + 1) site s d : ℝ)) x)) =
        (q j : ℝ) • matrixModuleAction (fun s d => (boundedSiteMatrix (j.val + 1) site s d : ℝ)) x)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) :
    (coefficientArrayFunctional U frequency).comp (coefficientSiteResidual U site q T) = 0 ↔
      ∀ j, ∃ M : (S → U j) →ₗ[ℝ] ℝ,
        ∀ p : VectorPolynomial K ℝ (U j), DegreeLE (1 : K → ℕ) (j.val + 1) p →
          coefficientFunctional (fun d a => (frequency j d a : ℝ)) (map (U j).subtype p) =
            M (siteEvaluation (fun s k => (site s k : ℝ)) p) := by
  rw [coefficientSiteResidual, coefficientArrayFunctional_endomorphism_zero_iff]
  constructor
  · intro h j
    obtain ⟨M, hM⟩ := (scaledLinearResidual_factor_iff _ _
      (show (q j : ℝ) ≠ 0 by exact_mod_cast (hq j).ne') (hT j) _).mp (h j)
    refine ⟨M, ?_⟩
    intro p hp
    have he := DFunLike.congr_fun hM (fun d => coefficients p d.val)
    have hr := boundedArrayPolynomial_reconstruct p hp
    rw [← hr, coefficientFunctional_boundedArrayPolynomial, siteEvaluation_boundedArrayPolynomial]
    exact he
  · intro h j
    obtain ⟨M, hM⟩ := h j
    apply (scaledLinearResidual_factor_iff _ _
      (show (q j : ℝ) ≠ 0 by exact_mod_cast (hq j).ne') (hT j) _).mpr
    refine ⟨M, ?_⟩
    apply LinearMap.ext
    intro x
    exact bounded_site_factorization_to_array (U j) (j.val + 1) site _ M hM x

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {K S : Type*} [Fintype K] [Fintype S] {m : ℕ} {J : Fin m → Type*}
  (U : ∀ j, Submodule ℝ (J j → ℝ)) (site : S → K → ℤ) (q : ℕ)
  (T : ∀ j : Fin m, Matrix (BoundedCoefficientExponent K (j.val + 1)) S ℤ)

theorem coefficientSiteResidual_cover_on_kernel (x : CoefficientTorus (K := K) U)
    (hx : coefficientSiteTorusMap U site x = 0) :
    linearQuotientEndomorphism (coefficientIntegerLattice U)
      (coefficientSiteResidual U site (fun _ => q) T)
      (coefficientSiteResidual_preserves_lattice U site (fun _ => q) T) x =
        quotientIntegerCover (coefficientIntegerLattice U) q x := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) x
  rw [quotientIntegerCover_mk]
  change QuotientAddGroup.mk' (coefficientIntegerLattice U)
    (coefficientSiteResidual U site (fun _ => q) T v) =
      QuotientAddGroup.mk' (coefficientIntegerLattice U) ((q : ℝ) • v)
  apply QuotientAddGroup.eq.mpr
  intro s a
  have hsite := congrFun hx s.1
  change QuotientAddGroup.mk' (subspaceArrayIntegerLattice S (U s.1))
    (matrixModuleAction (fun t d => (boundedSiteMatrix (s.1.val + 1) site t d : ℝ))
      (coefficientLayerArray U s.1 v)) = 0 at hsite
  have hi := (QuotientAddGroup.eq_zero_iff _).mp hsite
  have ht := integerMatrix_preserves_array_lattice (U s.1) (T s.1) _ hi
  obtain ⟨z, hz⟩ := ht s.2 a
  refine ⟨z, ?_⟩
  change (-((q : ℝ) * (v s).val a -
      (matrixModuleAction (fun d t => (T s.1 d t : ℝ))
        (matrixModuleAction (fun t d => (boundedSiteMatrix (s.1.val + 1) site t d : ℝ))
          (coefficientLayerArray U s.1 v)) s.2).val a) + (q : ℝ) * (v s).val a) = z
  linarith

theorem coefficientSiteResidual_site_zero
    (hT : ∀ j (x : BoundedCoefficientExponent K (j.val + 1) → U j),
      matrixModuleAction (fun s d => (boundedSiteMatrix (j.val + 1) site s d : ℝ))
        (matrixModuleAction (fun d s => (T j d s : ℝ))
          (matrixModuleAction (fun s d => (boundedSiteMatrix (j.val + 1) site s d : ℝ)) x)) =
        (q : ℝ) • matrixModuleAction (fun s d => (boundedSiteMatrix (j.val + 1) site s d : ℝ)) x)
    (x : CoefficientTorus (K := K) U) :
    coefficientSiteTorusMap U site
      (linearQuotientEndomorphism (coefficientIntegerLattice U)
        (coefficientSiteResidual U site (fun _ => q) T)
        (coefficientSiteResidual_preserves_lattice U site (fun _ => q) T) x) = 0 := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) x
  funext j
  change QuotientAddGroup.mk' (subspaceArrayIntegerLattice S (U j))
    (matrixModuleAction (fun s d => (boundedSiteMatrix (j.val + 1) site s d : ℝ))
      (scaledLinearResidual (matrixModuleAction (fun s d => (boundedSiteMatrix (j.val + 1) site s d : ℝ)))
        (matrixModuleAction (fun d s => (T j d s : ℝ))) (q : ℝ)
        (coefficientLayerArray U j v))) = 0
  rw [scaledLinearResidual_evaluation _ _ _ (hT j), map_zero]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

theorem coefficientRowPolynomial_sub (c d : CoefficientArray (K := K) U) (j : Fin m) (i : J j) :
    coefficientRowPolynomial U (c - d) j i =
      coefficientRowPolynomial U c j i - coefficientRowPolynomial U d j i := by
  simp only [coefficientRowPolynomial, monomialArrayPolynomial, Pi.sub_apply,
    Submodule.coe_sub, map_sub, Finset.sum_sub_distrib]

theorem coefficientRowPolynomial_constant (z : ∀ j, U j) (j : Fin m) (i : J j) :
    coefficientRowPolynomial U (constantCoefficientArray (K := K) U (fun s => z s.1)) j i =
      MvPolynomial.C ((z j).val i) := by
  classical
  unfold coefficientRowPolynomial monomialArrayPolynomial
  rw [Finset.sum_eq_single (zeroCoefficientExponent K (j.val + 1))]
  · simp [constantCoefficientArray, zeroCoefficientExponent]
  · intro d _ hd
    have hzero : d.val ≠ 0 := fun h => hd (Subtype.ext h)
    simp [constantCoefficientArray, hzero]
  · simp

theorem coefficientRowPolynomial_eval (c : CoefficientArray (K := K) U)
    (j : Fin m) (i : J j) (x : K → ℝ) :
    MvPolynomial.eval x (coefficientRowPolynomial U c j i) =
      eval x (boundedArrayPolynomial (W := J j → ℝ) (j.val + 1) (fun d => (c ⟨j, d⟩).val)) i := by
  simp [coefficientRowPolynomial, monomialArrayPolynomial, boundedArrayPolynomial,
    eval_monomial, MvPolynomial.eval_monomial, Finset.sum_apply, mul_comm]

theorem coefficientRowPolynomial_affine_eval {V : Type*}
    (p : ∀ j, VectorPolynomial V ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : V → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (frame : Option K → V → ℝ) (j : Fin m) (i : J j) (x : K → ℝ) :
    MvPolynomial.eval x (coefficientRowPolynomial U (affineSampleCoefficientArray U p hm frame) j i) =
      eval (fun v => frame none v + ∑ k, frame (some k) v * x k) (p j) i := by
  rw [coefficientRowPolynomial_eval]
  simp_rw [affineSampleCoefficientArray_val]
  rw [boundedArrayPolynomial_reconstruct _
    (degreeLE_substitute_affine _ (affineParameterSubstitution_degree frame) (p j) (hp j)),
    eval_substitute]
  simp only [affineParameterSubstitution_eval]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedCoefficientSampler
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

noncomputable def allocatedCoefficientDensity :
    CoefficientTorus (K := LayerSamplerVariables G I n B) U → ℝ :=
  canonicalCoefficientDensity U b hb o (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
    (allocatedLayerIntegerPMFs B U b hR hσ S)

noncomputable def allocatedCoefficientSource :
    Measure (CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n) :=
  Measure.pi (fun j => mixedScalarArrayLaw (allocatedLayerCenters B U b S j)
    (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j))

theorem allocatedCoefficientSource_probability :
    IsProbabilityMeasure (allocatedCoefficientSource B U b hR hσ S) := by
  let : ∀ j, IsProbabilityMeasure (mixedScalarArrayLaw (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j)) :=
    fun j => mixedScalarArrayLaw_probability _ _ (allocatedLayerWidths_pos B U b hR hσ S j) _
  exact Measure.pi.instIsProbabilityMeasure _

variable (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)

include hσ1 C hC hchart hsmall in
theorem allocatedCoefficientDensity_recover
    {y : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    (hy : allocatedCoefficientDensity B U b hb o hR hσ S y ≠ 0) :
    ∃! a : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n,
      (canonicalCoefficientSample U b hb o a = y ∧
        ∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (a j) ∧
          mixedArraySupported (allocatedLayerCenters B U b S j) (allocatedLayerWidths B U b S j)
            (allocatedLayerIntegerPMFs B U b hR hσ S j) (a j)) ∧
      ∀ j x, (∀ v, |x v| ≤ layerSamplerBox B U b S v) →
        mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val (a j).1 (a j).2 x ∈
          standardLatticeSmallBox (J j) := by
  obtain ⟨a, ha, hu⟩ := canonicalCoefficientDensity_recover_unique U b hb o
    (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
    (allocatedLayerIntegerPMFs B U b hR hσ S) hy
  refine ⟨a, ⟨ha, ?_⟩, fun z hz => hu z hz.1⟩
  intro j x hx
  exact allocatedLayerSupported_polynomial_chart B U b hR hσ S o hσ1 C hC hchart hsmall
    j (a j) (ha.2 j).2 x hx

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

include hσ1 C hC hchart hsmall ν

theorem allocatedCoefficientDensity_spec :
    Measurable (allocatedCoefficientDensity B U b hb o hR hσ S) ∧
      (∀ y, 0 ≤ allocatedCoefficientDensity B U b hb o hR hσ S y) ∧
      Integrable (allocatedCoefficientDensity B U b hb o hR hσ S) μ ∧
      (∫ y, allocatedCoefficientDensity B U b hb o hR hσ S y ∂μ) = 1 ∧
      Measure.map (canonicalCoefficientSample U b hb o) (allocatedCoefficientSource B U b hR hσ S) =
        realDensityMeasure μ (allocatedCoefficientDensity B U b hb o hR hσ S) := by
  have hw := allocatedLayerWidths_pos B U b hR hσ S
  have hs := allocatedLayerColumns_chart B U b hR hσ S o hσ1 C hC hchart hsmall
  have hm := canonicalCoefficientDensity_mass U b hb o (allocatedLayerCenters B U b S)
    (allocatedLayerWidths B U b S) (allocatedLayerIntegerPMFs B U b hR hσ S) μ ν hw hs
  exact ⟨canonicalCoefficientDensity_measurable U b hb o _ _ _,
    canonicalCoefficientDensity_nonneg U b hb o _ _ _ hw, hm.1, hm.2,
    canonicalCoefficientDensity_law U b hb o _ _ _ μ ν hw hs⟩

theorem exists_allocatedCoefficientSampler (L₀ : ℕ) :
    ∃ S : LayerSamplerScale (G := G) B U b R σ,
      L₀ ≤ S.value ∧ S.value ≤ layerSamplerScaleBound (G := G) B R σ L₀ ∧
      IsProbabilityMeasure (allocatedCoefficientSource B U b hR hσ S) ∧
      Measurable (allocatedCoefficientDensity B U b hb o hR hσ S) ∧
      (∀ y, 0 ≤ allocatedCoefficientDensity B U b hb o hR hσ S y) ∧
      Integrable (allocatedCoefficientDensity B U b hb o hR hσ S) μ ∧
      (∫ y, allocatedCoefficientDensity B U b hb o hR hσ S y ∂μ) = 1 ∧
      Measure.map (canonicalCoefficientSample U b hb o) (allocatedCoefficientSource B U b hR hσ S) =
        realDensityMeasure μ (allocatedCoefficientDensity B U b hb o hR hσ S) ∧
      ∀ y, allocatedCoefficientDensity B U b hb o hR hσ S y ≠ 0 →
        ∃! a : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n,
          (canonicalCoefficientSample U b hb o a = y ∧
            ∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (a j) ∧
              mixedArraySupported (allocatedLayerCenters B U b S j) (allocatedLayerWidths B U b S j)
                (allocatedLayerIntegerPMFs B U b hR hσ S j) (a j)) ∧
          ∀ j x, (∀ v, |x v| ≤ layerSamplerBox B U b S v) →
            mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val (a j).1 (a j).2 x ∈
              standardLatticeSmallBox (J j) := by
  obtain ⟨S, hlo, hhi⟩ := exists_layerSamplerScale (G := G) B U b R σ hR hσ L₀
  have hs := allocatedCoefficientDensity_spec B U b hb o hR hσ S hσ1 C hC hchart hsmall μ ν
  exact ⟨S, hlo, hhi, allocatedCoefficientSource_probability B U b hR hσ S,
    hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2,
    fun _ hy => allocatedCoefficientDensity_recover B U b hb o hR hσ S hσ1 C hC hchart hsmall hy⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CoefficientAmbientFourier
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators NNReal

variable {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

theorem exists_coefficient_ambient_fourier_approximation
    (c w : ∀ j : Fin m, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
    (f : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → ℝ → ℝ)
    (p : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)
    (hf : ∀ j i d (k : ℤ), f j i d ((k : ℝ) / basisAxisScale (b j) i) =
      basisAxisScale (b j) i * (p j i d k).toReal)
    (hs : ∀ j d x, mixedCoefficientDensity (fun i => c j i d) (fun i => w j i d)
      (fun i => p j i d) x ≠ 0 → ∀ a,
        |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) x) a| ≤ 1/4)
    {B L : ℝ≥0} (hB : 1 ≤ B)
    (hcap : ∀ s x, 0 ≤ coefficientAmbientFactor U b o c w f s x ∧
      coefficientAmbientFactor U b o c w f s x ≤ B)
    (hlip : ∀ s, LipschitzWith L (coefficientAmbientFactor U b o c w f s))
    {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P)
    (hdim : (Fintype.card (CoefficientAmbientIndex K J) : ℝ) ≤ P)
    (hLP : ((Fintype.card (CoefficientSlot K m) * L * B^Fintype.card (CoefficientSlot K m) : ℝ≥0) : ℝ)
      ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → ∀ j : Fin m, (K →₀ ℕ) → J j → ℤ) (a : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ t j d, d.degree ≤ j.val + 1 → ∀ i,
        |(frequency t j d i : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4)) ∧
      (∑ t, ‖a t‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) * (B : ℝ)^Fintype.card (CoefficientSlot K m) ∧
      ∀ x, ‖(canonicalCoefficientDensity U b hb o c w p x : ℂ) -
        coefficientTorusFourierSum U frequency a x‖ ≤ δ := by
  obtain ⟨hbound, hLip⟩ := coefficientAmbientDensity_bounds U b o c w f hB hcap hlip
  have hc : LipschitzWith
      (Fintype.card (CoefficientSlot K m) * L * B^Fintype.card (CoefficientSlot K m))
      (fun x => (coefficientAmbientDensity U b o c w f x : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Complex.isometry_ofReal.dist_eq]
    exact hLip.dist_le_mul x y
  have hbnd (x) : ‖(coefficientAmbientDensity U b o c w f x : ℂ)‖ ≤
      (B^Fintype.card (CoefficientSlot K m) : ℝ≥0) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hbound x).1, NNReal.coe_pow]
      using (hbound x).2
  obtain ⟨F, inst, frequency, a, hcard, hfreq, hsum, herr⟩ :=
    exists_ambient_torus_fourier_approximation _ _ _ hc hbnd hδ hP hdim hLP hδP
  let _ := inst
  refine ⟨F, inst, fun t => coefficientSlotFrequency (fun s i => frequency t ⟨s, i⟩), a,
    hcard, ?_, hsum, ?_⟩
  · intro t
    exact coefficientSlotFrequency_bound (fun s i => frequency t ⟨s, i⟩) (fun s i => hfreq t ⟨s, i⟩)
  · intro x
    simpa only [coefficientAmbientDensity_eq U b hb o c w f p hf hs x,
      coefficientAmbientTorus_character, coefficientTorusFourierSum] using
      herr (coefficientAmbientTorus U x)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineCoefficientAmplitudeCongruenceRemoval
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

theorem exists_affine_coefficient_amplitude_residue_uniform_removal (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (F : (Option K × I → ℝ) → ℂ) (_hF : ∀ x, ‖F x‖ ≤ 1)
    {Lip : ℝ≥0} (_hLip : LipschitzWith Lip F) (_hLipP : (Lip : ℝ) ≤ Real.exp P),
    ∃ hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
        (residueProfileWidth stride V),
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride _hs V hV hZ z).toReal : ℂ) *
      (F (fun t => (residueLatticeArray residue stride z t : ℝ) / V t) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (fun k j => (residueLatticeArray residue stride z (k, j) : ℝ)))‖ ≤ ε := by
  obtain ⟨A₀, _, hbudget⟩ := exists_mode_residue_threshold_exp_budget m
  obtain ⟨A, hA, habsorb⟩ := exists_natPolynomial_eval_budget
    ((2 * Polynomial.X + 2 + Polynomial.C A₀) ^ A₀)
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ P hP hn hd U C hC hCP frequency hbound hbad p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR residue V hV hwidth F hF Lip hLip hLipP
  let P' := 2 * P + 2
  have hPP : P ≤ P' := by dsimp [P']; linarith
  have hP' : 0 ≤ P' := hP.trans hPP
  have hExp := Real.exp_le_exp.mpr hPP
  have hacc := modeAmplitudeAccuracy_pos Lip.coe_nonneg hε
  have haccexp : 1 / modeAmplitudeAccuracy Lip ε ≤ Real.exp P' :=
    modeAmplitudeAccuracy_inv_le_exp hP Lip.coe_nonneg hLipP hε hεP
  have hcut : (P' + A₀) ^ A₀ ≤ (P + A) ^ A := by
    simpa [P', Polynomial.eval₂_pow] using habsorb P hP
  obtain ⟨hside, hrankBudget⟩ := hbudget (Fintype.card I) (Fintype.card (Option K × I))
    P' C 1 S ρ (modeAmplitudeAccuracy Lip ε) hP' (hn.trans hPP) (hd.trans hPP)
    hC (hCP.trans hExp) zero_le_one (Real.one_le_exp hP') hS (hSP.trans hExp)
    hρ (hρP.trans hExp) hacc haccexp
  exact affine_coefficient_amplitude_residue_removal_at_error U hC frequency hbound hbad
    p hp hm stride hs hS hρ hε hstride F hF hLip H
    (fun k => hside.trans ((Real.exp_le_exp.mpr hcut).trans (hsize k))) hrank
    (hrankBudget.trans ((Real.exp_le_exp.mpr hcut).trans hR)) residue V hV hwidth

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

theorem exists_affine_coefficient_amplitude_ambient_residue_removal (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (F : (Option K × I → ℝ) → ℂ) (_hF : ∀ x, ‖F x‖ ≤ 1)
    {Lip : ℝ≥0} (_hLip : LipschitzWith Lip F) (_hLipP : (Lip : ℝ) ≤ Real.exp P),
    ∃ hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
        (residueProfileWidth stride V),
    ‖∑' z : Option K × I → ℤ, ((residueSmoothPMF residue stride _hs V hV hZ z).toReal : ℂ) *
      (F (fun t => (z t : ℝ) / V t) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (fun k j => (z (k, j) : ℝ)))‖ ≤ ε := by
  obtain ⟨A, hA, hremove⟩ := exists_affine_coefficient_amplitude_residue_uniform_removal m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ P hP hn hd U C hC hCP frequency hbound hbad p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR residue V hV hwidth F hF Lip hLip hLipP
  obtain ⟨hZ, hrem⟩ := hremove hP hn hd U hC hCP frequency hbound hbad p hp hm stride hs hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR residue V hV hwidth F hF hLip hLipP
  refine ⟨hZ, ?_⟩
  rw [residueSmoothPMF_expectation]
  exact hrem

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

theorem exists_affine_coefficient_amplitude_congruence_removal (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (F : (Option K × I → ℝ) → ℂ) (_hF : ∀ x, ‖F x‖ ≤ 1)
    {Lip : ℝ≥0} (_hLip : LipschitzWith Lip F) (_hLipP : (Lip : ℝ) ≤ Real.exp P),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
      (F (fun t => (z t : ℝ) / V t) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (fun k j => (z (k, j) : ℝ)))‖ ≤ ε := by
  obtain ⟨A, hA, hremove⟩ := exists_affine_coefficient_amplitude_ambient_residue_removal m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ P hP hn hd U C hC hCP frequency hbound hbad p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR G hG V hV hwidth F hF Lip hLip hLipP
  have hh (r : G) := hremove hP hn hd U hC hCP frequency hbound hbad p hp hm stride hs hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR (columnResidueRepresentative stride r.val) V hV hwidth F hF hLip hLipP
  choose hZ hrem using hh
  exact selectedResidueSmoothPMF_bound_of_cells stride hs G hG V hV hZ _ hrem

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineCoefficientCongruenceRemoval
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem affine_coefficient_residue_removal_at_error {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (hC : 0 ≤ C)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (hS : 0 ≤ S) (hρ : 0 < ρ) (hε : 0 < ε)
    (hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (hsize : ∀ k, modeResidueSideThreshold m (Fintype.card (Option K × I))
      1 S ρ ε ≤ H k)
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hR : modeRemovalRankThreshold m (Fintype.card I) (Fintype.card (Option K × I))
      C 1 S ρ ε ≤ R)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hwidth : ∀ z, ρ * H z.2 ≤ V z) :
    ∃ hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
        (residueProfileWidth stride V),
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride hs V hV hZ z).toReal : ℂ) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (fun k j => (residueLatticeArray residue stride z (k, j) : ℝ))‖ ≤ ε := by
  classical
  let d := Fintype.card (Option K × I)
  let D : ℝ := 1
  let T := modeRemovalShrink m d D ρ ε
  let B := finiteLayerBiasBudget m (modeRemovalBias m ε)
  have hD : 0 ≤ D := zero_le_one
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (modeRemovalShrink_one_le m d hD hρ hε)
  have hB : 1 ≤ B := finiteLayerBiasBudget_one_le m (modeRemovalBias_pos m hε)
  have hside := modeRemovalSideThreshold_bounds m d hD hS hρ hε
  have hsizeBase k : modeRemovalSideThreshold m d D S ρ ε ≤ H k :=
    (modeResidueSideThreshold_bounds m d hD hS hρ hε).1.trans (hsize k)
  have hH k : 0 < H k := hside.1.trans_le (hsizeBase k)
  have hsize' k : (stride k : ℝ) * T * (B + 1) ≤ H k := by
    calc
      _ ≤ S * T * (B + 1) := by gcongr; exact hstride k
      _ ≤ H k := hside.2.1.trans (hsizeBase k)
  have hv z : 1 ≤ residueProfileWidth stride V z ∧
      1 / residueProfileWidth stride V z ≤ modeRemovalMesh d :=
    modeResidueWidth_mesh m d hD hS hρ hε (hs z.2) (hstride z.2) (hsize z.2) (hV z) (hwidth z)
  have hmass := shiftedSmoothProductMass_lower (residueProfileCenter residue stride)
    (residueProfileWidth stride V) (residueProfileWidth_pos stride V hs hV)
    (modeRemovalMesh_pos d).le (modeRemovalMesh_le_one d) (fun z => (hv z).2) (modeRemovalMesh_small d)
  have hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V) :=
    (div_pos (Finset.prod_pos (fun z _ => residueProfileWidth_pos stride V hs hV z)) (by norm_num)).trans_le hmass
  refine ⟨hZ, ?_⟩
  have hout := affine_coefficient_residue_removal_of_widths U hC frequency hbound hbad
    p hp hm stride hs (modeRemovalBias_pos m hε) hT hS hstride H hH hsize' hrank hR
    residue V hV hZ (fun z => (hv z).1) (modeRemovalMesh_pos d).le (modeRemovalMesh_le_one d)
    (fun z => (hv z).2) (modeRemovalMesh_small d) hρ (modeRemovalRadius_pos d hε).le hwidth
    (modeRemovalShrink_move m d hρ hε) (modeRemovalBeta_pos hε).le (fun i => modeRemovalBias_le i hε)
  exact hout.trans (modeRemovalError_bound d hε)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem exists_affine_coefficient_residue_uniform_removal (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
        (residueProfileWidth stride V),
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride _hs V hV hZ z).toReal : ℂ) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (fun k j => (residueLatticeArray residue stride z (k, j) : ℝ))‖ ≤ ε := by
  obtain ⟨A, hA, hbudget⟩ := exists_mode_residue_threshold_exp_budget m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ P hP hn hd U C hC hCP frequency hbound hbad p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR residue V hV hwidth
  obtain ⟨hside, hrankBudget⟩ := hbudget (Fintype.card I) (Fintype.card (Option K × I))
    P C 1 S ρ ε hP hn hd hC hCP zero_le_one (Real.one_le_exp hP) hS hSP hρ hρP hε hεP
  exact affine_coefficient_residue_removal_at_error U hC frequency hbound hbad
    p hp hm stride hs hS hρ hε hstride H (fun k => hside.trans (hsize k)) hrank
    (hrankBudget.trans hR) residue V hV hwidth

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem exists_affine_coefficient_ambient_residue_removal (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
        (residueProfileWidth stride V),
    ‖∑' z : Option K × I → ℤ, ((residueSmoothPMF residue stride _hs V hV hZ z).toReal : ℂ) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (fun k j => (z (k, j) : ℝ))‖ ≤ ε := by
  obtain ⟨A, hA, hremove⟩ := exists_affine_coefficient_residue_uniform_removal m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ P hP hn hd U C hC hCP frequency hbound hbad p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR residue V hV hwidth
  obtain ⟨hZ, hrem⟩ := hremove hP hn hd U hC hCP frequency hbound hbad p hp hm stride hs hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR residue V hV hwidth
  refine ⟨hZ, ?_⟩
  rw [residueSmoothPMF_expectation]
  exact hrem

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem exists_affine_coefficient_congruence_removal (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (fun k j => (z (k, j) : ℝ))‖ ≤ ε := by
  obtain ⟨A, hA, hremove⟩ := exists_affine_coefficient_ambient_residue_removal m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ P hP hn hd U C hC hCP frequency hbound hbad p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR G hG V hV hwidth
  have hh (r : G) := hremove hP hn hd U hC hCP frequency hbound hbad p hp hm stride hs hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR (columnResidueRepresentative stride r.val) V hV hwidth
  choose hZ hrem using hh
  exact selectedResidueSmoothPMF_bound_of_cells stride hs G hG V hV hZ _ hrem

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AnchoredCubeResidueAmbient
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

theorem exists_anchored_affine_cube_residue_uniform_removal (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    (anchor : Option K × I → ℤ)
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (_hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (_hL : 0 ≤ L) (_hC : 0 ≤ C) (_hLP : L ≤ Real.exp P) (_hCP : C ≤ Real.exp P)
    (_hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hbad : ∃ i, ¬∃ M : (Finset (Fin q) → U i) →ₗ[ℝ] ℝ,
      ∀ P, Homogeneous (i.val + 1) P →
        affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ))) (map (U i).subtype P) =
          M (VectorPolynomial.siteEvaluation
            (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) P))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (_hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (_htest : ∀ t v, ‖test t v‖ ≤ 1)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
        (residueProfileWidth stride V),
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride _hs V hV hZ z).toReal : ℂ) *
      layeredModeTestedPhase
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p Q (fun s => affineSite root difference s) test (fun k j => ((anchor + residueLatticeArray residue stride z) (k, j) : ℝ))‖ ≤ ε := by
  obtain ⟨A, hA, hbudget⟩ := exists_cube_residue_threshold_exp_budget m q
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ anchor J _ P hP hn hd U root difference hlin L C hL hC hLP hCP
    hsite frequency hbound hbad p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR Q hQ test htest residue V hV hwidth
  obtain ⟨hside, hrankBudget⟩ := hbudget (Fintype.card I) (Fintype.card (Option K × I))
    P C L S ρ ε hP hn hd hC hCP hL hLP hS hSP hρ hρP hε hεP
  exact anchored_affine_cube_residue_removal_at_error anchor U root difference hlin hL hC hsite frequency hbound hbad
    p hp hm stride hs hS hρ hε hstride H (fun k => hside.trans (hsize k)) hrank
    (hrankBudget.trans hR) Q hQ test htest residue V hV hwidth

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

theorem exists_anchored_affine_cube_ambient_residue_removal (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    (anchor : Option K × I → ℤ)
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (_hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (_hL : 0 ≤ L) (_hC : 0 ≤ C) (_hLP : L ≤ Real.exp P) (_hCP : C ≤ Real.exp P)
    (_hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hbad : ∃ i, ¬∃ M : (Finset (Fin q) → U i) →ₗ[ℝ] ℝ,
      ∀ P, Homogeneous (i.val + 1) P →
        affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ))) (map (U i).subtype P) =
          M (VectorPolynomial.siteEvaluation
            (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) P))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (_hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (_htest : ∀ t v, ‖test t v‖ ≤ 1)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
        (residueProfileWidth stride V),
    ‖∑' z : Option K × I → ℤ, ((residueSmoothPMF residue stride _hs V hV hZ z).toReal : ℂ) *
      layeredModeTestedPhase
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p Q (fun s => affineSite root difference s) test (fun k j => ((anchor + z) (k, j) : ℝ))‖ ≤ ε := by
  obtain ⟨A, hA, hremove⟩ := exists_anchored_affine_cube_residue_uniform_removal m q
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ anchor J _ P hP hn hd U root difference hlin L C hL hC hLP hCP
    hsite frequency hbound hbad p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR Q hQ test htest residue V hV hwidth
  obtain ⟨hZ, hrem⟩ := hremove anchor hP hn hd U root difference hlin hL hC hLP hCP
    hsite frequency hbound hbad p hp hm stride hs hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR Q hQ test htest residue V hV hwidth
  refine ⟨hZ, ?_⟩
  rw [residueSmoothPMF_expectation]
  exact hrem

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AnchoredCoefficientCongruenceRemoval
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem exists_anchored_affine_coefficient_congruence_removal (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    (origin : Option K → I → ℝ)
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (origin + fun k j => (z (k, j) : ℝ))‖ ≤ ε := by
  obtain ⟨A, hA, hremove⟩ := exists_anchored_affine_coefficient_ambient_residue_removal m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ origin J _ P hP hn hd U C hC hCP frequency hbound hbad p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR G hG V hV hwidth
  have hh (r : G) := hremove origin hP hn hd U hC hCP frequency hbound hbad p hp hm stride hs hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR (columnResidueRepresentative stride r.val) V hV hwidth
  choose hZ hrem using hh
  exact selectedResidueSmoothPMF_bound_of_cells stride hs G hG V hV hZ _ hrem

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.GeometricRetainedCommonCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

def geometricSiteBudget (m q : ℕ) (P : ℝ) : ℝ :=
  ((m : ℝ) + 1) * (P + 1) ^ (m + 1) + 2 ^ q

theorem geometricSiteBudget_nonneg (m q : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ geometricSiteBudget m q P := by
  unfold geometricSiteBudget
  positivity

theorem le_geometricSiteBudget (m q : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    P ≤ geometricSiteBudget m q P := by
  have hp : P + 1 ≤ (P + 1) ^ (m + 1) := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ P + 1) (show 1 ≤ m + 1 by omega)
  unfold geometricSiteBudget
  have hn : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ 2 ^ q := by positivity
  nlinarith

theorem degree_mul_le_geometricSiteBudget (m q : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    (m : ℝ) * (P + 1) ≤ geometricSiteBudget m q P := by
  have hp : P + 1 ≤ (P + 1) ^ (m + 1) := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ P + 1) (show 1 ≤ m + 1 by omega)
  calc
    _ ≤ ((m : ℝ) + 1) * (P + 1) ^ (m + 1) :=
      mul_le_mul (by linarith) hp (by linarith) (by positivity)
    _ ≤ geometricSiteBudget m q P := le_add_of_nonneg_right (by positivity)

theorem boundedCoefficientExponent_card_le_geometricSiteBudget {K : Type*} [Fintype K]
    (m q : ℕ) {h : ℕ} (hh : h ≤ m) {P : ℝ} (hP : 0 ≤ P)
    (hK : (Fintype.card K : ℝ) ≤ P) :
    (Fintype.card (BoundedCoefficientExponent K h) : ℝ) ≤ geometricSiteBudget m q P := by
  have hc : (Fintype.card (BoundedCoefficientExponent K h) : ℝ) ≤
      ((h : ℝ) + 1) * ((Fintype.card K : ℝ) + 1) ^ h := by
    exact_mod_cast boundedCoefficientExponent_card_le (K := K) h
  apply hc.trans
  calc
    _ ≤ ((m : ℝ) + 1) * (P + 1) ^ (m + 1) := by
      apply mul_le_mul (by exact_mod_cast Nat.add_le_add_right hh 1)
      · exact (pow_le_pow_left₀ (by positivity) (by linarith) h).trans
          (pow_le_pow_right₀ (by linarith) (by omega))
      · positivity
      · positivity
    _ ≤ geometricSiteBudget m q P := le_add_of_nonneg_right (by positivity)

theorem cubeSites_card_le_geometricSiteBudget (m q : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    (Fintype.card (Finset (Fin q)) : ℝ) ≤ geometricSiteBudget m q P := by
  simp only [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact le_add_of_nonneg_left (by positivity)

noncomputable def exponentialSiteHeight (m : ℕ) (P : ℝ) : ℕ := ⌈Real.exp P⌉₊ ^ m

theorem exponentialSiteHeight_pos (m : ℕ) (P : ℝ) : 0 < exponentialSiteHeight m P := by
  exact pow_pos (Nat.ceil_pos.mpr (Real.exp_pos _)) _

theorem exponentialSiteHeight_le (m : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    (exponentialSiteHeight m P : ℝ) ≤ Real.exp ((m : ℝ) * (P + 1)) := by
  have hceil : (⌈Real.exp P⌉₊ : ℝ) ≤ Real.exp (P + 1) := by
    calc
      _ ≤ Real.exp P + 1 := (Nat.ceil_lt_add_one (Real.exp_pos P).le).le
      _ ≤ Real.exp P * 2 := by linarith [Real.one_le_exp hP]
      _ ≤ Real.exp P * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos P).le
      _ = Real.exp (P + 1) := (Real.exp_add _ _).symm
  simpa only [exponentialSiteHeight, Nat.cast_pow, Real.exp_nat_mul] using
    pow_le_pow_left₀ (Nat.cast_nonneg _) hceil m

theorem boundedSiteMatrix_height_of_exp {K S : Type*} (m : ℕ) {h : ℕ} (hh : h ≤ m)
    (site : S → K → ℤ) {P : ℝ}
    (hsite : ∀ s k, |(site s k : ℝ)| ≤ Real.exp P)
    (s : S) (d : BoundedCoefficientExponent K h) :
    RationalHeightLE (boundedSiteMatrix h site s d : ℚ) (exponentialSiteHeight m P) := by
  have hceil : 1 ≤ ⌈Real.exp P⌉₊ := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hb : ∀ s k, (site s k).natAbs ≤ ⌈Real.exp P⌉₊ := by
    intro s k
    have he : ((site s k).natAbs : ℝ) ≤ (⌈Real.exp P⌉₊ : ℝ) := by
      simpa using (hsite s k).trans (Nat.le_ceil (Real.exp P))
    exact_mod_cast he
  exact (boundedSiteMatrix_height h site hceil hb s d).mono
    (Nat.pow_le_pow_right hceil hh)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Polynomial

theorem exists_geometricSiteBudget_absorption (m q a : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ P : ℝ, 0 ≤ P →
      (geometricSiteBudget m q P + a) ^ a ≤ (P + A) ^ A := by
  obtain ⟨A, hA, hb⟩ := exists_natPolynomial_eval_budget
    ((C (m + 1) * (X + 1) ^ (m + 1) + C (2 ^ q) + C a) ^ a)
  refine ⟨A, hA, ?_⟩
  intro P hP
  simpa [geometricSiteBudget, Polynomial.eval₂_pow] using hb P hP

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Polynomial

theorem exists_geometric_positive_cover_budget (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ P : ℝ, 0 ≤ P →
      (m : ℝ) * (geometricSiteBudget m q P + 2) ^ 36 ≤ (P + A) ^ A := by
  obtain ⟨A, hA, h⟩ := exists_natPolynomial_eval_budget
    (C m * (C (m + 1) * (X + 1) ^ (m + 1) + C (2 ^ q) + 2) ^ 36)
  refine ⟨A, hA, ?_⟩
  intro P hP
  simpa [geometricSiteBudget, Polynomial.eval₂_pow, Nat.cast_add] using h P hP

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

theorem exists_geometric_retained_common_cover (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K : Type*} [Fintype K]
    (root : K → ℤ) (difference : Fin q → K → ℤ)
    {P : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card K : ℝ) ≤ P)
    (_hsite : ∀ (s : Finset (Fin q)) k,
      |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ Real.exp P),
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hfrequency : ∀ j d, d.degree ≤ j.val + 1 → ∀ a,
      |(frequency j d a : ℝ)| ≤ Real.exp P)
    (_hretained : affineCubeModeFactors U root difference frequency),
    ∃ b : ∀ j, Matrix (Finset (Fin q)) (J j) ℤ,
      (∀ j s a, |(b j s a : ℝ)| ≤ Real.exp ((P + A) ^ A)) ∧
      ∀ (j : Fin m) (p : VectorPolynomial K ℝ (U j)),
        DegreeLE (1 : K → ℕ) (j.val + 1) p →
        CircleFourier.character
          (coefficientFunctional (fun d a => (frequency j d a : ℝ))
            (map (U j).subtype p) : CircleFourier.Circle) =
        subspaceArrayCharacter (U j) (b j)
          (QuotientAddGroup.mk' (subspaceArrayIntegerLattice (Finset (Fin q)) (U j))
            ((D : ℝ)⁻¹ • VectorPolynomial.siteEvaluation
              (fun s k => ((affineSite root difference s (some k) : ℤ) : ℝ)) p)) := by
  obtain ⟨A₀, _, hc⟩ := exists_retained_affine_common_cover m
  obtain ⟨A, hA, hb⟩ := exists_geometricSiteBudget_absorption m q A₀
  refine ⟨A, hA, ?_⟩
  intro K _ root difference P hP hK hsite
  have hbudget := hb P hP
  have hPP := le_geometricSiteBudget m q hP
  obtain ⟨D, hD, hDP, hrows⟩ := hc root difference
    (exponentialSiteHeight_pos m P)
    (fun j s d => boundedSiteMatrix_height_of_exp m (Nat.succ_le_of_lt j.isLt)
      (fun s k => affineSite root difference s (some k)) hsite s d)
    (geometricSiteBudget_nonneg m q hP)
    (fun j => boundedCoefficientExponent_card_le_geometricSiteBudget m q
      (Nat.succ_le_of_lt j.isLt) hP hK)
    (cubeSites_card_le_geometricSiteBudget m q hP)
    ((exponentialSiteHeight_le m hP).trans
      (Real.exp_le_exp.mpr (degree_mul_le_geometricSiteBudget m q hP)))
  refine ⟨D, hD, hDP.trans (Real.exp_le_exp.mpr hbudget), ?_⟩
  intro J _ U frequency hfrequency hretained
  obtain ⟨b, hbnd, hchar⟩ := hrows U frequency (Real.exp_pos P).le
    (Real.exp_le_exp.mpr hPP) hfrequency hretained
  exact ⟨b, fun j s a => (hbnd j s a).trans (Real.exp_le_exp.mpr hbudget), hchar⟩

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedAmbientDensity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

noncomputable def allocatedCoefficientAmbientDensity :
    (CoefficientAmbientIndex (LayerSamplerVariables G I n B) J → UnitAddCircle) → ℝ :=
  coefficientAmbientDensity U b o (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
    (allocatedLayerIntegerInterpolation B U b S)

theorem allocatedCoefficientAmbientDensity_eq (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (x : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :
    allocatedCoefficientAmbientDensity B U b o S (coefficientAmbientTorus U x) =
      allocatedCoefficientDensity B U b hb o hR hσ S x := by
  exact coefficientAmbientDensity_eq U b hb o _ _ _ _
    (fun j i d => (allocatedLayerIntegerInterpolation_spec B U b S hR hσ j i d).1)
    (allocatedLayerColumns_quarter_support B U b hR hσ S o hσ1 C hC hchart hsmall) x

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AnchoredCubeCongruenceRemoval
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

theorem exists_anchored_affine_cube_congruence_removal (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    (anchor : Option K × I → ℤ)
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (_hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (_hL : 0 ≤ L) (_hC : 0 ≤ C) (_hLP : L ≤ Real.exp P) (_hCP : C ≤ Real.exp P)
    (_hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hbad : ∃ i, ¬∃ M : (Finset (Fin q) → U i) →ₗ[ℝ] ℝ,
      ∀ P, Homogeneous (i.val + 1) P →
        affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ))) (map (U i).subtype P) =
          M (VectorPolynomial.siteEvaluation
            (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) P))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (_hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (_htest : ∀ t v, ‖test t v‖ ≤ 1)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
      layeredModeTestedPhase
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p Q (fun s => affineSite root difference s) test (fun k j => ((anchor + z) (k, j) : ℝ))‖ ≤ ε := by
  obtain ⟨A, hA, hremove⟩ := exists_anchored_affine_cube_ambient_residue_removal m q
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ anchor J _ P hP hn hd U root difference hlin L C hL hC hLP hCP
    hsite frequency hbound hbad p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR Q hQ test htest G hG V hV hwidth
  have hh (r : G) := hremove anchor hP hn hd U root difference hlin hL hC hLP hCP
    hsite frequency hbound hbad p hp hm stride hs hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR Q hQ test htest (columnResidueRepresentative stride r.val) V hV hwidth
  choose hZ hrem using hh
  exact selectedResidueSmoothPMF_bound_of_cells stride hs G hG V hV hZ _ hrem

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AnchoredCoefficientFourierNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem selectedResidueSmoothPMF_weighted_fourier_normalization {K I J : Type*}
    [Fintype K] [Fintype I] [Fintype J]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (w : (K × I → ℤ) → ℂ) (c : J → ℂ) (u : J → (K × I → ℤ) → ℂ)
    (keep : J → Prop) [DecidablePred keep] {C τ : ℝ}
    (hc : (∑ j, ‖c j‖) ≤ C) (hτ : 0 ≤ τ)
    (hkeep : ∀ j, keep j → ∀ x, u j x = 1)
    (hdiscard : ∀ j, ¬keep j →
      ‖∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) *
        (w x * u j x)‖ ≤ τ) :
    ‖(∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) *
        (w x * ∑ j, c j * u j x)) -
      (∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * w x) *
        (∑ j, if keep j then c j else 0)‖ ≤ C * τ := by
  have hproject := selectedResidueSmoothPMF_discard_error modulus G V hV hZ
    w c u keep hc hτ hdiscard
  have heq (x : K × I → ℤ) :
      (∑ j, if keep j then c j * u j x else 0) =
        ∑ j, if keep j then c j else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : keep j
    · simp only [hj, ite_true, hkeep j hj x, mul_one]
    · simp only [hj, ite_false]
  simp_rw [heq, ← mul_assoc] at hproject
  rw [tsum_mul_right] at hproject
  simpa only [mul_assoc] using hproject

theorem selectedResidueSmoothPMF_weighted_density_normalization {K I J : Type*}
    [Fintype K] [Fintype I] [Fintype J]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (w D : (K × I → ℤ) → ℂ) (c : J → ℂ) (u : J → (K × I → ℤ) → ℂ)
    (keep : J → Prop) [DecidablePred keep] {C τ η : ℝ}
    (hc : (∑ j, ‖c j‖) ≤ C) (hτ : 0 ≤ τ) (hη : 0 ≤ η)
    (hw : ∀ x ∈ rectangularWeightIndices 0 V 1, ‖w x‖ ≤ 1)
    (hkeep : ∀ j, keep j → ∀ x, u j x = 1)
    (hdiscard : ∀ j, ¬keep j →
      ‖∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) *
        (w x * u j x)‖ ≤ τ)
    (happrox : ∀ x ∈ rectangularWeightIndices 0 V 1,
      ‖D x - ∑ j, c j * u j x‖ ≤ η)
    (hmass : ‖(∑ j, if keep j then c j else 0) - 1‖ ≤ η) :
    ‖(∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) *
        (w x * D x)) -
      ∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * w x‖ ≤
        2 * η + C * τ := by
  have hproject := selectedResidueSmoothPMF_weighted_fourier_normalization
    modulus G V hV hZ w c u keep hc hτ hkeep hdiscard
  have h := selectedResidueSmoothPMF_projection_approximation modulus G V hV hZ
    w D (fun x => ∑ j, c j * u j x)
    (fun _ => ∑ j, if keep j then c j else 0) (fun _ => 1)
    hη hw happrox (fun _ _ => hmass) (by
      simpa only [← mul_assoc, tsum_mul_right] using hproject)
  simpa only [mul_one] using h

end Erdos3

end

section

namespace Erdos3

open Polynomial

noncomputable def fourierModeError (B ε : ℝ) : ℝ := ε / (B + 1)

theorem fourierModeError_pos {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    0 < fourierModeError B ε := div_pos hε (by linarith)

theorem fourierModeError_cost_le {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    B * fourierModeError B ε ≤ ε := by
  have h := mul_le_mul_of_nonneg_right (show B ≤ B + 1 by linarith) (fourierModeError_pos hB hε).le
  have he : (B + 1) * fourierModeError B ε = ε := by
    unfold fourierModeError
    field_simp
  exact h.trans_eq he

theorem fourierModeError_inv_le_exp {P B ε : ℝ} (hP : 0 ≤ P) (_hB : 0 ≤ B)
    (hBP : B ≤ Real.exp P) (hε : 0 < ε) (hεP : 1 / ε ≤ Real.exp P) :
    1 / fourierModeError B ε ≤ Real.exp (2 * P + 2) := by
  have hb : B + 1 ≤ Real.exp (P + 1) := by
    simpa only [add_comm B 1] using one_add_le_exp_succ hP hBP
  rw [fourierModeError, one_div, inv_div]
  calc
    _ = (B + 1) * (1 / ε) := by ring
    _ ≤ Real.exp (P + 1) * Real.exp P :=
      mul_le_mul hb hεP (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (2 * P + 1) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem exists_fourier_uniform_budget (A B : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ P : ℝ, 0 ≤ P →
      Real.exp ((2 * P + 2 + A) ^ A) ≤ Real.exp ((P + C) ^ C) ∧
      Real.exp ((2 * P + 2 + B) ^ B) ≤ Real.exp ((P + C) ^ C) := by
  obtain ⟨C, hC, hp⟩ := exists_natPolynomial_eval_budget
    (((2 * X + 2 + Polynomial.C A) ^ A) + ((2 * X + 2 + Polynomial.C B) ^ B))
  refine ⟨C, hC, ?_⟩
  intro P hP
  have hh : (2 * P + 2 + A) ^ A + (2 * P + 2 + B) ^ B ≤ (P + C) ^ C := by
    simpa [Polynomial.eval₂_pow] using hp P hP
  have ha : 0 ≤ (2 * P + 2 + A) ^ A := by positivity
  have hb : 0 ≤ (2 * P + 2 + B) ^ B := by positivity
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

theorem exists_affine_coefficient_amplitude_fourier_normalization (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (amplitude : (Option K × I → ℝ) → ℂ) (_hamp : ∀ x, ‖amplitude x‖ ≤ 1)
    {Lip : ℝ≥0} (_hLip : LipschitzWith Lip amplitude) (_hLipP : (Lip : ℝ) ≤ Real.exp P),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖(∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (amplitude (fun t => (z t : ℝ) / V t) * ∑ a, c a * layeredCoefficientCharacter
          (fun j => affineModeLift (coefficientFunctional (fun d t => (frequency a j d t : ℝ))))
          p (fun k j => (z (k, j) : ℝ)))) -
      (∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        amplitude (fun t => (z t : ℝ) / V t)) *
      (∑ a, if affineCoefficientModeTrivial U (frequency a) then c a else 0)‖ ≤ ε := by
  classical
  obtain ⟨A₀, _, hremove⟩ := exists_affine_coefficient_amplitude_congruence_removal m
  obtain ⟨A₁, _, hthreshold⟩ := exists_mode_residue_threshold_exp_budget m
  obtain ⟨A, hA, hbudget⟩ := exists_fourier_uniform_budget A₀ A₁
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U C hC hCP frequency hbound c B hB hBP hcoefficients
    p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth amplitude hamp Lip hLip hLipP
  let P' := 2 * P + 2
  let δ := fourierModeError B ε
  have hPP : P ≤ P' := by dsimp [P']; linarith
  have hEP : Real.exp P ≤ Real.exp P' := Real.exp_le_exp.mpr hPP
  have hδ : 0 < δ := fourierModeError_pos hB hε
  have hδP : 1 / δ ≤ Real.exp P' := fourierModeError_inv_le_exp hP hB hBP hε hεP
  obtain ⟨hb₀, hb₁⟩ := hbudget P hP
  obtain ⟨hside, _⟩ := hthreshold (Fintype.card I) (Fintype.card (Option K × I))
    P' C 1 S ρ δ (hP.trans hPP) (hn.trans hPP) (hd.trans hPP) hC (hCP.trans hEP)
    zero_le_one (Real.one_le_exp (hP.trans hPP)) hS (hSP.trans hEP) hρ (hρP.trans hEP) hδ hδP
  have hZ := selectedResidueSmoothWeight_pos_of_threshold m zero_le_one
    hS hρ hδ stride hs hstride H (fun j => hside.trans (hb₁.trans (hsize j))) G hG V hV hwidth
  refine ⟨hZ, ?_⟩
  have hdiscard (a : F) (hbad : ¬affineCoefficientModeTrivial U (frequency a)) :
      ‖∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (amplitude (fun t => (z t : ℝ) / V t) * layeredCoefficientCharacter
          (fun j => affineModeLift (coefficientFunctional (fun d t => (frequency a j d t : ℝ))))
          p (fun k j => (z (k, j) : ℝ)))‖ ≤ δ := by
    obtain ⟨_, hr⟩ := hremove (hP.trans hPP) (hn.trans hPP) (hd.trans hPP)
      U hC (hCP.trans hEP) (frequency a) (hbound a)
      ((not_affineCoefficientModeTrivial_iff U (frequency a)).mp hbad)
      p hp hm stride hs hS (hSP.trans hEP) hρ hδ (hρP.trans hEP) hδP hstride
      H (fun j => hb₀.trans (hsize j)) hrank (hb₀.trans hR) G hG V hV hwidth
      amplitude hamp hLip (hLipP.trans hEP)
    exact hr
  have hproj := selectedResidueSmoothPMF_weighted_fourier_normalization stride G V hV hZ
    (fun z => amplitude (fun t => (z t : ℝ) / V t)) c
    (fun a z => layeredCoefficientCharacter
      (fun j => affineModeLift (coefficientFunctional (fun d t => (frequency a j d t : ℝ))))
      p (fun k j => (z (k, j) : ℝ)))
    (fun a => affineCoefficientModeTrivial U (frequency a)) hcoefficients hδ.le
    (fun a ha z => layeredCoefficientCharacter_eq_one_of_trivial U (frequency a) ha p hp hm
      (fun k j => (z (k, j) : ℝ))) hdiscard
  exact hproj.trans (fourierModeError_cost_le hB hε)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

theorem exists_affine_coefficient_fourier_normalization (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖(∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (∑ a, c a * layeredCoefficientCharacter
          (fun j => affineModeLift (coefficientFunctional (fun d t => (frequency a j d t : ℝ))))
          p (fun k j => (z (k, j) : ℝ)))) -
      (∑ a, if affineCoefficientModeTrivial U (frequency a) then c a else 0)‖ ≤ ε := by
  classical
  obtain ⟨A₀, _, hremove⟩ := exists_affine_coefficient_congruence_removal m
  obtain ⟨A₁, _, hthreshold⟩ := exists_mode_residue_threshold_exp_budget m
  obtain ⟨A, hA, hbudget⟩ := exists_fourier_uniform_budget A₀ A₁
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U C hC hCP frequency hbound c B hB hBP hcoefficients
    p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
  let P' := 2 * P + 2
  let δ := fourierModeError B ε
  have hPP : P ≤ P' := by dsimp [P']; linarith
  have hEP : Real.exp P ≤ Real.exp P' := Real.exp_le_exp.mpr hPP
  have hδ : 0 < δ := fourierModeError_pos hB hε
  have hδP : 1 / δ ≤ Real.exp P' := fourierModeError_inv_le_exp hP hB hBP hε hεP
  obtain ⟨hb₀, hb₁⟩ := hbudget P hP
  obtain ⟨hside, _⟩ := hthreshold (Fintype.card I) (Fintype.card (Option K × I))
    P' C 1 S ρ δ (hP.trans hPP) (hn.trans hPP) (hd.trans hPP) hC (hCP.trans hEP)
    zero_le_one (Real.one_le_exp (hP.trans hPP)) hS (hSP.trans hEP) hρ (hρP.trans hEP) hδ hδP
  have hZ := selectedResidueSmoothWeight_pos_of_threshold m zero_le_one
    hS hρ hδ stride hs hstride H (fun j => hside.trans (hb₁.trans (hsize j))) G hG V hV hwidth
  refine ⟨hZ, ?_⟩
  have hdiscard (a : F) (hbad : ¬affineCoefficientModeTrivial U (frequency a)) :
      ‖∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        ((1 : ℂ) * layeredCoefficientCharacter
          (fun j => affineModeLift (coefficientFunctional (fun d t => (frequency a j d t : ℝ))))
          p (fun k j => (z (k, j) : ℝ)))‖ ≤ δ := by
    obtain ⟨_, hr⟩ := hremove (hP.trans hPP) (hn.trans hPP) (hd.trans hPP)
      U hC (hCP.trans hEP) (frequency a) (hbound a)
      ((not_affineCoefficientModeTrivial_iff U (frequency a)).mp hbad)
      p hp hm stride hs hS (hSP.trans hEP) hρ hδ (hρP.trans hEP) hδP hstride
      H (fun j => hb₀.trans (hsize j)) hrank (hb₀.trans hR) G hG V hV hwidth
    simpa only [one_mul] using hr
  have hproj := selectedResidueSmoothPMF_discard_error stride G V hV hZ (fun _ => 1) c
    (fun a z => layeredCoefficientCharacter
      (fun j => affineModeLift (coefficientFunctional (fun d t => (frequency a j d t : ℝ))))
      p (fun k j => (z (k, j) : ℝ)))
    (fun a => affineCoefficientModeTrivial U (frequency a)) hcoefficients hδ.le hdiscard
  have hkeep (b : Option K → I → ℝ) :
      (∑ a, if affineCoefficientModeTrivial U (frequency a) then
        c a * layeredCoefficientCharacter
          (fun j => affineModeLift (coefficientFunctional (fun d t => (frequency a j d t : ℝ)))) p b
        else 0) = ∑ a, if affineCoefficientModeTrivial U (frequency a) then c a else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : affineCoefficientModeTrivial U (frequency a)
    · simp only [ha, ite_true, layeredCoefficientCharacter_eq_one_of_trivial U (frequency a) ha p hp hm b,
        mul_one]
    · simp only [ha, ite_false]
  simp only [one_mul, hkeep, selectedResidueSmoothPMF_const] at hproj
  exact hproj.trans (fourierModeError_cost_le hB hε)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

theorem exists_anchored_affine_coefficient_fourier_normalization (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    (origin : Option K → I → ℝ)
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖(∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (∑ a, c a * layeredCoefficientCharacter
          (fun j => affineModeLift (coefficientFunctional (fun d t => (frequency a j d t : ℝ))))
          p (origin + fun k j => (z (k, j) : ℝ)))) -
      (∑ a, if affineCoefficientModeTrivial U (frequency a) then c a else 0)‖ ≤ ε := by
  classical
  obtain ⟨A₀, _, hremove⟩ := exists_anchored_affine_coefficient_congruence_removal m
  obtain ⟨A₁, _, hthreshold⟩ := exists_mode_residue_threshold_exp_budget m
  obtain ⟨A, hA, hbudget⟩ := exists_fourier_uniform_budget A₀ A₁
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ origin J _ F _ P hP hn hd U C hC hCP frequency hbound c B hB hBP hcoefficients
    p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
  let P' := 2 * P + 2
  let δ := fourierModeError B ε
  have hPP : P ≤ P' := by dsimp [P']; linarith
  have hEP : Real.exp P ≤ Real.exp P' := Real.exp_le_exp.mpr hPP
  have hδ : 0 < δ := fourierModeError_pos hB hε
  have hδP : 1 / δ ≤ Real.exp P' := fourierModeError_inv_le_exp hP hB hBP hε hεP
  obtain ⟨hb₀, hb₁⟩ := hbudget P hP
  obtain ⟨hside, _⟩ := hthreshold (Fintype.card I) (Fintype.card (Option K × I))
    P' C 1 S ρ δ (hP.trans hPP) (hn.trans hPP) (hd.trans hPP) hC (hCP.trans hEP)
    zero_le_one (Real.one_le_exp (hP.trans hPP)) hS (hSP.trans hEP) hρ (hρP.trans hEP) hδ hδP
  have hZ := selectedResidueSmoothWeight_pos_of_threshold m zero_le_one
    hS hρ hδ stride hs hstride H (fun j => hside.trans (hb₁.trans (hsize j))) G hG V hV hwidth
  refine ⟨hZ, ?_⟩
  have hdiscard (a : F) (hbad : ¬affineCoefficientModeTrivial U (frequency a)) :
      ‖∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        ((1 : ℂ) * layeredCoefficientCharacter
          (fun j => affineModeLift (coefficientFunctional (fun d t => (frequency a j d t : ℝ))))
          p (origin + fun k j => (z (k, j) : ℝ)))‖ ≤ δ := by
    obtain ⟨_, hr⟩ := hremove origin (hP.trans hPP) (hn.trans hPP) (hd.trans hPP)
      U hC (hCP.trans hEP) (frequency a) (hbound a)
      ((not_affineCoefficientModeTrivial_iff U (frequency a)).mp hbad)
      p hp hm stride hs hS (hSP.trans hEP) hρ hδ (hρP.trans hEP) hδP hstride
      H (fun j => hb₀.trans (hsize j)) hrank (hb₀.trans hR) G hG V hV hwidth
    simpa only [one_mul] using hr
  have hproj := selectedResidueSmoothPMF_discard_error stride G V hV hZ (fun _ => 1) c
    (fun a z => layeredCoefficientCharacter
      (fun j => affineModeLift (coefficientFunctional (fun d t => (frequency a j d t : ℝ))))
      p (origin + fun k j => (z (k, j) : ℝ)))
    (fun a => affineCoefficientModeTrivial U (frequency a)) hcoefficients hδ.le hdiscard
  have hkeep (b : Option K → I → ℝ) :
      (∑ a, if affineCoefficientModeTrivial U (frequency a) then
        c a * layeredCoefficientCharacter
          (fun j => affineModeLift (coefficientFunctional (fun d t => (frequency a j d t : ℝ)))) p b
        else 0) = ∑ a, if affineCoefficientModeTrivial U (frequency a) then c a else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : affineCoefficientModeTrivial U (frequency a)
    · simp only [ha, ite_true, layeredCoefficientCharacter_eq_one_of_trivial U (frequency a) ha p hp hm b,
        mul_one]
    · simp only [ha, ite_false]
  simp only [one_mul, hkeep, selectedResidueSmoothPMF_const] at hproj
  exact hproj.trans (fourierModeError_cost_le hB hε)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineCoveredSiteValues
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

noncomputable def affineCoveredSiteSample {I K : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) (D : ℕ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (x : Option K → I → ℝ) :
    ∀ j, SubspaceArrayTorus (Finset (Fin q)) (U j) := fun j =>
  QuotientAddGroup.mk' (subspaceArrayIntegerLattice (Finset (Fin q)) (U j))
    ((D : ℝ)⁻¹ • VectorPolynomial.siteEvaluation
      (fun s k => ((affineSite root difference s (some k) : ℤ) : ℝ))
      (substitute (affineParameterSubstitution x) (restrictCoefficients (U j) (p j) (hm j))))

theorem layeredCoefficientCharacter_of_site_factorization
    {I K : Type*} [Fintype K] {m q : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (D : ℕ) (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (b : ∀ j, Matrix (Finset (Fin q)) (J j) ℤ)
    (hchar : ∀ (j : Fin m) (v : VectorPolynomial K ℝ (U j)),
      DegreeLE (1 : K → ℕ) (j.val + 1) v →
      CircleFourier.character
        (coefficientFunctional (fun d a => (frequency j d a : ℝ))
          (map (U j).subtype v) : CircleFourier.Circle) =
      subspaceArrayCharacter (U j) (b j)
        (QuotientAddGroup.mk' (subspaceArrayIntegerLattice (Finset (Fin q)) (U j))
          ((D : ℝ)⁻¹ • VectorPolynomial.siteEvaluation
            (fun s k => ((affineSite root difference s (some k) : ℤ) : ℝ)) v)))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (x : Option K → I → ℝ) :
    layeredCoefficientCharacter
      (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ)))) p x =
      ∏ j, subspaceArrayCharacter (U j) (b j)
        (affineCoveredSiteSample U root difference D p hm x j) := by
  unfold layeredCoefficientCharacter
  rw [character_real_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [affineModeLift_substitute]
  have he := hchar j
    (substitute (affineParameterSubstitution x) (restrictCoefficients (U j) (p j) (hm j)))
    (degreeLE_substitute_affine _ (affineParameterSubstitution_degree x) _
      (degreeLE_restrictCoefficients (U j) (p j) (hm j) (hp j)))
  simpa only [map_substitute, map_restrictCoefficients, affineCoveredSiteSample] using he

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

theorem affine_site_substitution_eval {I K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W] {q : ℕ}
    (root : K → ℤ) (difference : Fin q → K → ℤ)
    (p : VectorPolynomial I ℝ W) (x : Option K → I → ℝ) :
    VectorPolynomial.siteEvaluation
      (fun s k => ((affineSite root difference s (some k) : ℤ) : ℝ))
      (substitute (affineParameterSubstitution x) p) =
      fun s => eval (integerSiteValue (affineSite root difference s) x) p := by
  funext s
  change eval _ (substitute _ p) = _
  rw [eval_substitute]
  apply congrArg (fun t : I → ℝ => eval t p)
  funext i
  rw [affineParameterSubstitution_eval]
  simp [integerSiteValue, Fintype.sum_option, affineSite, Finset.sum_apply,
    zsmul_eq_mul, mul_comm]

theorem affineCoveredSiteSample_eq_values {I K : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) (D : ℕ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (x : Option K → I → ℝ) (j : Fin m) :
    affineCoveredSiteSample U root difference D p hm x j =
      QuotientAddGroup.mk' (subspaceArrayIntegerLattice (Finset (Fin q)) (U j))
        ((D : ℝ)⁻¹ • fun s => eval (integerSiteValue (affineSite root difference s) x)
          (restrictCoefficients (U j) (p j) (hm j))) := by
  unfold affineCoveredSiteSample
  rw [affine_site_substitution_eval]

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FixedKernelGeometricCover
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial Polynomial
open scoped BigOperators Classical

theorem exists_fixed_kernel_retained_common_cover (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K₀ : Type*} [Fintype K₀] {q : ℕ}
    (root₀ : K₀ → ℤ) (difference₀ : Fin q → K₀ → ℤ)
    (a : ℤ) (_ha : a ≠ 0)
    (_hperiod : integerScalarLattice (Fin q) a ≤ (Matrix.of difference₀).mulVecLin.range)
    {H : ℕ} (_hH : 1 ≤ H)
    (_hE : ∀ (j : Fin m) s d, RationalHeightLE
      (boundedSiteMatrix (j.val + 1) (fun s k => affineSite root₀ difference₀ s (some k)) s d : ℚ) H)
    {P : ℝ} (_hP : 0 ≤ P)
    (_hD : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent K₀ (j.val + 1)) : ℝ) ≤ P)
    (_hS : (Fintype.card (Finset (Fin q)) : ℝ) ≤ P) (_hHP : (H : ℝ) ≤ Real.exp P),
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {K : Type*} [Fintype K] (root : K → ℤ) (difference : Fin q → K → ℤ) (e : K₀ → K)
    (_hroot : ∀ k, root (e k) = root₀ k) (_hdifference : ∀ i k, difference i (e k) = difference₀ i k)
    {J : Fin m → Type*} [∀ i, Fintype (J i)]
    (U : ∀ i, Submodule ℝ (J i → ℝ)) (frequency : ∀ i, (K →₀ ℕ) → J i → ℤ)
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (_hfrequency : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hretained : affineCubeModeFactors U root difference frequency),
    ∃ b : ∀ j, Matrix (Finset (Fin q)) (J j) ℤ,
      (∀ j s a, |(b j s a : ℝ)| ≤ Real.exp ((P + A) ^ A)) ∧
      ∀ (j : Fin m) (p : VectorPolynomial K ℝ (U j)), DegreeLE (1 : K → ℕ) (j.val + 1) p →
        CircleFourier.character
          (coefficientFunctional (fun d a => (frequency j d a : ℝ)) (map (U j).subtype p) : CircleFourier.Circle) =
        subspaceArrayCharacter (U j) (b j)
          (QuotientAddGroup.mk' (subspaceArrayIntegerLattice (Finset (Fin q)) (U j))
            ((D : ℝ)⁻¹ • VectorPolynomial.siteEvaluation
              (fun s k => ((affineSite root difference s (some k) : ℤ) : ℝ)) p)) := by
  obtain ⟨A₀, _, hcover⟩ := exists_fixed_kernel_polynomial_cover
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget (C (m + 1) * (X + C A₀) ^ A₀)
  refine ⟨A, hA, ?_⟩
  intro K₀ _ q root₀ difference₀ a ha hperiod H hH hE P hP hD hS hHP
  choose D hDpos hDP hrows using fun j : Fin m =>
    hcover root₀ (Matrix.of difference₀) a ha hperiod (j.val + 1) hH (hE j) hP (hD j) hS hHP
  have hB : 0 ≤ (P + A₀) ^ A₀ := by positivity
  have hbud : ((m : ℝ) + 1) * (P + A₀) ^ A₀ ≤ (P + A) ^ A := by
    simpa [Polynomial.eval₂_pow] using hbudget P hP
  have hprod : (((∏ j, D j) : ℕ) : ℝ) ≤ Real.exp ((m : ℝ) * (P + A₀) ^ A₀) := by
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _j : Fin m, Real.exp ((P + A₀) ^ A₀) :=
        Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => hDP j)
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  refine ⟨∏ j, D j, Finset.prod_pos (fun j _ => hDpos j),
    hprod.trans (Real.exp_le_exp.mpr (by nlinarith)), ?_⟩
  intro K _ root difference e hroot hdifference J _ U frequency C hC hCP hfrequency hretained
  choose M hM using fun j => affineCubeModeFactors_bounded U root difference frequency hretained j
  choose b hb hchar using fun j => hrows j root (Matrix.of difference) e hroot hdifference
    (U j) (frequency j) hC hCP (hfrequency j) (M j) (hM j)
  refine ⟨(fun j s a => (complementaryPeriod D j : ℤ) * b j s a), ?_, ?_⟩
  · intro j s a
    rw [Int.cast_mul, Int.cast_natCast, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ complementaryPeriod D j from Nat.cast_nonneg _)]
    calc
      _ ≤ (complementaryPeriod D j : ℝ) * Real.exp ((P + A₀) ^ A₀) :=
        mul_le_mul_of_nonneg_left (hb j s a) (Nat.cast_nonneg _)
      _ ≤ (((∏ i, D i) : ℕ) : ℝ) * Real.exp ((P + A₀) ^ A₀) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (complementaryPeriod_le_product D hDpos j))
          (Real.exp_pos _).le
      _ ≤ Real.exp ((m : ℝ) * (P + A₀) ^ A₀) * Real.exp ((P + A₀) ^ A₀) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
      _ = Real.exp (((m : ℝ) + 1) * (P + A₀) ^ A₀) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((P + A) ^ A) := Real.exp_le_exp.mpr hbud
  · intro j p hp
    exact (hchar j p hp).trans (subspaceArrayCharacter_common_period D hDpos j (U j) (b j)
      (VectorPolynomial.siteEvaluation (fun s k => ((affineSite root difference s (some k) : ℤ) : ℝ)) p)).symm

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

theorem exists_fixed_kernel_geometric_cover (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K₀ : Type*} [Fintype K₀]
    (root₀ : K₀ → ℤ) (difference₀ : Fin q → K₀ → ℤ)
    (a : ℤ) (_ha : a ≠ 0)
    (_hperiod : integerScalarLattice (Fin q) a ≤ (Matrix.of difference₀).mulVecLin.range)
    {P : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card K₀ : ℝ) ≤ P)
    (_hsite : ∀ (s : Finset (Fin q)) k,
      |((affineSite root₀ difference₀ s (some k) : ℤ) : ℝ)| ≤ Real.exp P),
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {K : Type*} [Fintype K] (root : K → ℤ) (difference : Fin q → K → ℤ) (e : K₀ → K)
    (_hroot : ∀ k, root (e k) = root₀ k) (_hdifference : ∀ i k, difference i (e k) = difference₀ i k)
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hfrequency : ∀ j d, d.degree ≤ j.val + 1 → ∀ a,
      |(frequency j d a : ℝ)| ≤ Real.exp P)
    (_hretained : affineCubeModeFactors U root difference frequency),
    ∃ b : ∀ j, Matrix (Finset (Fin q)) (J j) ℤ,
      (∀ j s a, |(b j s a : ℝ)| ≤ Real.exp ((P + A) ^ A)) ∧
      ∀ (j : Fin m) (p : VectorPolynomial K ℝ (U j)),
        DegreeLE (1 : K → ℕ) (j.val + 1) p →
        CircleFourier.character
          (coefficientFunctional (fun d a => (frequency j d a : ℝ))
            (map (U j).subtype p) : CircleFourier.Circle) =
        subspaceArrayCharacter (U j) (b j)
          (QuotientAddGroup.mk' (subspaceArrayIntegerLattice (Finset (Fin q)) (U j))
            ((D : ℝ)⁻¹ • VectorPolynomial.siteEvaluation
              (fun s k => ((affineSite root difference s (some k) : ℤ) : ℝ)) p)) := by
  obtain ⟨A₀, _, hc⟩ := exists_fixed_kernel_retained_common_cover m
  obtain ⟨A, hA, hb⟩ := exists_geometricSiteBudget_absorption m q A₀
  refine ⟨A, hA, ?_⟩
  intro K₀ _ root₀ difference₀ a ha hperiod P hP hK hsite
  have hbudget := hb P hP
  have hPP := le_geometricSiteBudget m q hP
  obtain ⟨D, hD, hDP, hrows⟩ := hc root₀ difference₀ a ha hperiod
    (exponentialSiteHeight_pos m P)
    (fun j s d => boundedSiteMatrix_height_of_exp m (Nat.succ_le_of_lt j.isLt)
      (fun s k => affineSite root₀ difference₀ s (some k)) hsite s d)
    (geometricSiteBudget_nonneg m q hP)
    (fun j => boundedCoefficientExponent_card_le_geometricSiteBudget m q
      (Nat.succ_le_of_lt j.isLt) hP hK)
    (cubeSites_card_le_geometricSiteBudget m q hP)
    ((exponentialSiteHeight_le m hP).trans
      (Real.exp_le_exp.mpr (degree_mul_le_geometricSiteBudget m q hP)))
  refine ⟨D, hD, hDP.trans (Real.exp_le_exp.mpr hbudget), ?_⟩
  intro K _ root difference e hroot hdifference J _ U frequency hfrequency hretained
  obtain ⟨b, hbnd, hchar⟩ := hrows root difference e hroot hdifference U frequency (Real.exp_pos P).le
    (Real.exp_le_exp.mpr hPP) hfrequency hretained
  exact ⟨b, fun j s a => (hbnd j s a).trans (Real.exp_le_exp.mpr hbudget), hchar⟩

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedAmbientLogBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedLayerMixedCap (R σ : Fin m → ℝ) (L : ℕ) (j : Fin m) : ℝ≥0 :=
  (allocatedLayerWidthFloor (G := G) B R σ L j)⁻¹^Fintype.card (I j) *
    (allocatedLayerCommonCap (G := G) B R σ L j)^(n j)

noncomputable def allocatedLayerMixedLip (R σ : Fin m → ℝ) (L : ℕ) (j : Fin m) : ℝ≥0 :=
  (allocatedLayerWidthFloor (G := G) B R σ L j)⁻¹^Fintype.card (I j) *
      (n j * allocatedLayerCommonLip (G := G) B R σ L j * (allocatedLayerCommonCap (G := G) B R σ L j)^(n j)) +
    (allocatedLayerCommonCap (G := G) B R σ L j)^(n j) *
      affineProductProfileLip (I j) (allocatedLayerWidthFloor (G := G) B R σ L j)

noncomputable def allocatedAmbientFactorCap (R σ : Fin m → ℝ) (L : ℕ) (V : Fin m → ℝ≥0) : ℝ≥0 :=
  1 + ∑ j, V j * allocatedLayerMixedCap (G := G) B R σ L j

noncomputable def allocatedAmbientLayerLip (R σ : Fin m → ℝ) (L : ℕ) (d : Fin m → ℕ)
    (C V : Fin m → ℝ≥0) (j : Fin m) : ℝ≥0 :=
  V j * (allocatedLayerMixedLip (G := G) B R σ L j * (C j * d j)) +
    (V j * allocatedLayerMixedCap (G := G) B R σ L j) * 8

noncomputable def allocatedAmbientFactorLip (R σ : Fin m → ℝ) (L : ℕ) (d : Fin m → ℕ)
    (C V : Fin m → ℝ≥0) : ℝ≥0 :=
  ∑ j, allocatedAmbientLayerLip (G := G) B R σ L d C V j

theorem allocatedAmbientFactorCap_one_le (R σ : Fin m → ℝ) (L : ℕ) (V : Fin m → ℝ≥0) :
    1 ≤ allocatedAmbientFactorCap (G := G) B R σ L V := le_add_of_nonneg_right (by positivity)

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

theorem allocatedLayerMixedInterpolation_bounds (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (j : Fin m) (d) :
    (∀ x, 0 ≤ mixedDensityInterpolation (fun i => allocatedLayerCenters B U b S j i d)
        (fun i => allocatedLayerWidths B U b S j i d) (fun i => allocatedLayerIntegerInterpolation B U b S j i d) x ∧
      mixedDensityInterpolation (fun i => allocatedLayerCenters B U b S j i d)
        (fun i => allocatedLayerWidths B U b S j i d) (fun i => allocatedLayerIntegerInterpolation B U b S j i d) x ≤
          allocatedLayerMixedCap (G := G) B R σ S.value j) ∧
    LipschitzWith (allocatedLayerMixedLip (G := G) B R σ S.value j)
      (mixedDensityInterpolation (fun i => allocatedLayerCenters B U b S j i d)
        (fun i => allocatedLayerWidths B U b S j i d) (fun i => allocatedLayerIntegerInterpolation B U b S j i d)) := by
  have h := mixedDensityInterpolation_bounds
    (fun i => allocatedLayerCenters B U b S j i d) (fun i => allocatedLayerWidths B U b S j i d)
    (fun i => allocatedLayerIntegerInterpolation B U b S j i d)
    (allocatedLayerWidthFloor_pos (G := G) B hR hσ S.positive j)
    (fun i => allocatedLayerWidths_floor B U b S hR hσ j i d)
    (allocatedLayerCommonCap_one_le (G := G) B R σ S.value j)
    (fun i => (allocatedLayerInterpolation_common_bounds B U b S hR hσ j i d).2)
    (fun i x => (allocatedLayerInterpolation_common_bounds B U b S hR hσ j i d).1 x)
  simpa only [allocatedLayerMixedCap, allocatedLayerMixedLip, NNReal.coe_mul, NNReal.coe_pow,
    NNReal.coe_inv, Fintype.card_fin] using h

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hC hV in
theorem allocatedAmbientFactor_bounds (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (s : CoefficientSlot (LayerSamplerVariables G I n B) m) :
    (∀ x, 0 ≤ coefficientAmbientFactor U b o (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
        (allocatedLayerIntegerInterpolation B U b S) s x ∧
      coefficientAmbientFactor U b o (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
        (allocatedLayerIntegerInterpolation B U b S) s x ≤
          allocatedAmbientFactorCap (G := G) B R σ S.value V) ∧
    LipschitzWith (allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V)
      (coefficientAmbientFactor U b o (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
        (allocatedLayerIntegerInterpolation B U b S) s) := by
  obtain ⟨hcap, hlip⟩ := allocatedLayerMixedInterpolation_bounds B U b S hR hσ s.1 s.2
  obtain ⟨ha, hl⟩ := canonicalAmbientTorusDensity_bounds (euclideanSubspace (U s.1)) (b s.1) (o s.1)
    _ _ _ hcap hlip (hC s.1) (hV s.1)
  have hcaple : V s.1 * allocatedLayerMixedCap (G := G) B R σ S.value s.1 ≤
      allocatedAmbientFactorCap (G := G) B R σ S.value V := by
    apply le_trans (Finset.single_le_sum
      (f := fun j => V j * allocatedLayerMixedCap (G := G) B R σ S.value j)
      (fun _ _ => zero_le) (Finset.mem_univ s.1))
    exact le_add_of_nonneg_left (by norm_num)
  have hliple : allocatedAmbientLayerLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V s.1 ≤
      allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V := by
    unfold allocatedAmbientFactorLip
    exact Finset.single_le_sum
      (f := fun j => allocatedAmbientLayerLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V j)
      (fun _ _ => zero_le) (Finset.mem_univ s.1)
  refine ⟨fun x => ⟨(ha x).1, (ha x).2.trans ?_⟩, hl.weaken hliple⟩
  exact_mod_cast hcaple

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

def allocatedMixedLog (m : ℕ) (P : ℝ) : ℝ :=
  (2*P+1)*(allocatedWidthLog m P + allocatedCommonLog m P)+3*P+1

theorem allocatedMixedLog_nonneg (m : ℕ) {P : ℝ} (hP : 0 ≤ P) : 0 ≤ allocatedMixedLog m P := by
  have hw := allocatedWidthLog_nonneg m hP
  have hc := allocatedCommonLog_nonneg m hP
  unfold allocatedMixedLog
  positivity

namespace VectorPolynomial

open scoped NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

theorem allocatedLayerMixed_exp_bounds (R σ : Fin m → ℝ) (L : ℕ) (hL : 0 < L) (j : Fin m)
    {P : ℝ} (hP : 0 ≤ P) (hR : 0 < R j) (hσ : 0 < σ j)
    (hRP : (R j)⁻¹ ≤ Real.exp P) (hσP : (σ j)⁻¹ ≤ Real.exp P)
    (hcount : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : (Fintype.card (I j) : ℝ) ≤ P) (hn : (n j : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (hLP : (L : ℝ) ≤ Real.exp P) :
    (allocatedLayerMixedCap (G := G) B R σ L j : ℝ) ≤ Real.exp (allocatedMixedLog m P) ∧
      (allocatedLayerMixedLip (G := G) B R σ L j : ℝ) ≤ Real.exp (allocatedMixedLog m P) := by
  obtain ⟨hc, hl⟩ := allocatedLayerCommonInterpolation_exp_bounds B R σ L j
    hP hR hσ hRP hσP hcount hn hAP hLP
  have hw := allocatedLayerWidthFloor_inv_exp B R σ L hL j hP hR hσ hRP hσP hcount hLP
  have h := mixedInterpolation_constants_exp_bounds (I := I j) (n j)
    hP (allocatedWidthLog_nonneg m hP) (allocatedCommonLog_nonneg m hP) hI hn hw hc hl hAP
  refine ⟨h.1.trans (Real.exp_le_exp.mpr ?_), h.2⟩
  have hw0 := allocatedWidthLog_nonneg m hP
  have hc0 := allocatedCommonLog_nonneg m hP
  have hp := mul_nonneg hP (add_nonneg hw0 hc0)
  unfold allocatedMixedLog
  nlinarith

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem ambientInterpolation_constants_exp_bounds (n : ℕ) {M J C V : ℝ≥0} {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hn : (n : ℝ) ≤ P)
    (hM : (M : ℝ) ≤ Real.exp Q) (hJ : (J : ℝ) ≤ Real.exp Q)
    (hC : (C : ℝ) ≤ Real.exp P) (hV : (V : ℝ) ≤ Real.exp P) :
    ((V*M : ℝ≥0) : ℝ) ≤ Real.exp (Q+P) ∧
      ((V*(J*(C*n))+(V*M)*8 : ℝ≥0) : ℝ) ≤ Real.exp (2*Q+4*P+9) := by
  have hnE : (n : ℝ) ≤ Real.exp P := hn.trans (by linarith [Real.add_one_le_exp P])
  have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  constructor
  · simp only [NNReal.coe_mul]
    calc
      _ ≤ Real.exp P * Real.exp Q := by gcongr
      _ = _ := by rw [← Real.exp_add, add_comm]
  · simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
    have hfirst : (V : ℝ) * (J * (C * n)) ≤ Real.exp (Q+3*P) := by
      calc
        _ ≤ Real.exp P * (Real.exp Q * (Real.exp P * Real.exp P)) := by gcongr
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hsecond : ((V : ℝ)*M)*8 ≤ Real.exp (Q+P+8) := by
      calc
        _ ≤ (Real.exp P * Real.exp Q) * Real.exp 8 := by gcongr
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    exact (add_le_exp_add_one (by positivity) (by positivity) hfirst hsecond).trans_eq
      (congrArg Real.exp (by ring))

def allocatedAmbientLog (m : ℕ) (P : ℝ) : ℝ :=
  P + P*(2*allocatedMixedLog m P+4*P+9)+1

theorem allocatedAmbientLog_nonneg (m : ℕ) {P : ℝ} (hP : 0 ≤ P) : 0 ≤ allocatedAmbientLog m P := by
  have h := allocatedMixedLog_nonneg m hP
  unfold allocatedAmbientLog
  positivity

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

theorem allocatedAmbientConstants_exp_bounds (R σ : Fin m → ℝ) (L : ℕ) (hL : 0 < L)
    (d : Fin m → ℕ) (C V : Fin m → ℝ≥0) {P : ℝ} (hP : 0 ≤ P) (hm : (m : ℝ) ≤ P)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hd : ∀ j, (d j : ℝ) ≤ P) (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hLP : (L : ℝ) ≤ Real.exp P) (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P)
    (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P) :
    (allocatedAmbientFactorCap (G := G) B R σ L V : ℝ) ≤ Real.exp (allocatedAmbientLog m P) ∧
      (allocatedAmbientFactorLip (G := G) B R σ L d C V : ℝ) ≤ Real.exp (allocatedAmbientLog m P) := by
  have hmix (j : Fin m) := allocatedLayerMixed_exp_bounds (G := G) B R σ L hL j hP (hR j) (hσ j)
    (hRP j) (hσP j) (hcount j) (hI j) (hn j) hAP hLP
  have hlocal (j : Fin m) := ambientInterpolation_constants_exp_bounds (d j) hP
    (allocatedMixedLog_nonneg m hP) (hd j) (hmix j).1 (hmix j).2 (hCP j) (hVP j)
  have hcard : (Fintype.card (Fin m) : ℝ) ≤ P := by simpa only [Fintype.card_fin] using hm
  have hQ := allocatedMixedLog_nonneg m hP
  have hcap := sum_le_exp_of_card_and_uniform_bound
    (fun j => ((V j * allocatedLayerMixedCap (G := G) B R σ L j : ℝ≥0) : ℝ))
    (by positivity : 0 ≤ allocatedMixedLog m P+P) hcard (fun j => (hlocal j).1)
  have hlip := sum_le_exp_of_card_and_uniform_bound
    (fun j => (allocatedAmbientLayerLip (G := G) B R σ L d C V j : ℝ))
    (by positivity : 0 ≤ 2*allocatedMixedLog m P+4*P+9) hcard (fun j => (hlocal j).2)
  constructor
  · simp only [allocatedAmbientFactorCap, NNReal.coe_add, NNReal.coe_one, NNReal.coe_sum]
    apply (one_add_le_exp_succ (by positivity) hcap).trans
    apply Real.exp_le_exp.mpr
    unfold allocatedAmbientLog
    nlinarith
  · simp only [allocatedAmbientFactorLip, NNReal.coe_sum]
    exact hlip.trans (Real.exp_le_exp.mpr (by unfold allocatedAmbientLog; linarith))

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.SectionRetainedFourier
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators Classical

noncomputable def affineCubeFourierSum {I K F : Type*} [Fintype K] [Fintype F] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (c : F → ℂ) (b : Option K → I → ℝ) : ℂ :=
  ∑ a, c a * layeredCoefficientCharacter
    (fun j => affineModeLift (coefficientFunctional (fun d t => (frequency a j d t : ℝ)))) p b

noncomputable def affineCubeFourierProjection {I K F : Type*} [Fintype K] [Fintype F] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (c : F → ℂ) (b : Option K → I → ℝ) : ℂ :=
  ∑ a, if affineCubeModeFactors U root difference (frequency a) then
    c a * layeredCoefficientCharacter
      (fun j => affineModeLift (coefficientFunctional (fun d t => (frequency a j d t : ℝ)))) p b else 0

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

theorem exists_affine_cube_fourier_projection (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (_hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (_hL : 0 ≤ L) (_hC : 0 ≤ C) (_hLP : L ≤ Real.exp P) (_hCP : C ≤ Real.exp P)
    (_hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (_hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (_htest : ∀ t v, ‖test t v‖ ≤ 1)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖(∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (layeredSiteWeight Q (fun s => affineSite root difference s) test (fun k j => (z (k, j) : ℝ)) *
          affineCubeFourierSum frequency p c (fun k j => (z (k, j) : ℝ)))) -
      (∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (layeredSiteWeight Q (fun s => affineSite root difference s) test (fun k j => (z (k, j) : ℝ)) *
          affineCubeFourierProjection U root difference frequency p c (fun k j => (z (k, j) : ℝ))))‖ ≤ ε := by
  obtain ⟨A₀, _, hremove⟩ := exists_affine_cube_congruence_removal m q
  obtain ⟨A₁, _, hthreshold⟩ := exists_cube_residue_threshold_exp_budget m q
  obtain ⟨A, hA, hbudget⟩ := exists_fourier_uniform_budget A₀ A₁
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U root difference hlin L C hL hC hLP hCP
    hsite frequency hbound c B hB hBP hcoefficients p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR Q hQ test htest G hG V hV hwidth
  classical
  let P' := 2 * P + 2
  let δ := fourierModeError B ε
  have hPP : P ≤ P' := by dsimp [P']; linarith
  have hEP : Real.exp P ≤ Real.exp P' := Real.exp_le_exp.mpr hPP
  have hδ : 0 < δ := fourierModeError_pos hB hε
  have hδP : 1 / δ ≤ Real.exp P' := fourierModeError_inv_le_exp hP hB hBP hε hεP
  obtain ⟨hb₀, hb₁⟩ := hbudget P hP
  obtain ⟨hside, _⟩ := hthreshold (Fintype.card I) (Fintype.card (Option K × I))
    P' C L S ρ δ (hP.trans hPP) (hn.trans hPP) (hd.trans hPP) hC (hCP.trans hEP)
    hL (hLP.trans hEP) hS (hSP.trans hEP) hρ (hρP.trans hEP) hδ hδP
  have hZ := selectedResidueSmoothWeight_pos_of_threshold m (cubeModePolynomialBudget_pos q hL).le
    hS hρ hδ stride hs hstride H (fun j => hside.trans (hb₁.trans (hsize j))) G hG V hV hwidth
  refine ⟨hZ, ?_⟩
  apply le_trans ?_ (fourierModeError_cost_le hB hε)
  unfold affineCubeFourierSum affineCubeFourierProjection
  apply selectedResidueSmoothPMF_discard_error stride G V hV hZ
    (fun z => layeredSiteWeight Q (fun s => affineSite root difference s) test (fun k j => (z (k, j) : ℝ)))
    c (fun a z => layeredCoefficientCharacter
      (fun j => affineModeLift (coefficientFunctional (fun d t => (frequency a j d t : ℝ))))
      p (fun k j => (z (k, j) : ℝ)))
    (fun a => affineCubeModeFactors U root difference (frequency a)) hcoefficients hδ.le
  intro a hbad
  obtain ⟨_, hr⟩ := hremove (hP.trans hPP) (hn.trans hPP) (hd.trans hPP)
    U root difference hlin hL hC (hLP.trans hEP) (hCP.trans hEP) hsite (frequency a) (hbound a)
    ((not_affineCubeModeFactors_iff U root difference (frequency a)).mp hbad)
    p hp hm stride hs hS (hSP.trans hEP) hρ hδ (hρP.trans hEP) hδP hstride
    H (fun j => hb₀.trans (hsize j)) hrank (hb₀.trans hR) Q hQ test htest G hG V hV hwidth
  simpa only [layeredModeTestedPhase_eq_weight_mul] using hr

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

theorem exists_anchored_affine_cube_fourier_projection (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    (anchor : Option K × I → ℤ)
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (_hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (_hL : 0 ≤ L) (_hC : 0 ≤ C) (_hLP : L ≤ Real.exp P) (_hCP : C ≤ Real.exp P)
    (_hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (_hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (_htest : ∀ t v, ‖test t v‖ ≤ 1)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖(∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (layeredSiteWeight Q (fun s => affineSite root difference s) test (fun k j => ((anchor + z) (k, j) : ℝ)) *
          affineCubeFourierSum frequency p c (fun k j => ((anchor + z) (k, j) : ℝ)))) -
      (∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (layeredSiteWeight Q (fun s => affineSite root difference s) test (fun k j => ((anchor + z) (k, j) : ℝ)) *
          affineCubeFourierProjection U root difference frequency p c (fun k j => ((anchor + z) (k, j) : ℝ))))‖ ≤ ε := by
  obtain ⟨A₀, _, hremove⟩ := exists_anchored_affine_cube_congruence_removal m q
  obtain ⟨A₁, _, hthreshold⟩ := exists_cube_residue_threshold_exp_budget m q
  obtain ⟨A, hA, hbudget⟩ := exists_fourier_uniform_budget A₀ A₁
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ anchor J _ F _ P hP hn hd U root difference hlin L C hL hC hLP hCP
    hsite frequency hbound c B hB hBP hcoefficients p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR Q hQ test htest G hG V hV hwidth
  classical
  let P' := 2 * P + 2
  let δ := fourierModeError B ε
  have hPP : P ≤ P' := by dsimp [P']; linarith
  have hEP : Real.exp P ≤ Real.exp P' := Real.exp_le_exp.mpr hPP
  have hδ : 0 < δ := fourierModeError_pos hB hε
  have hδP : 1 / δ ≤ Real.exp P' := fourierModeError_inv_le_exp hP hB hBP hε hεP
  obtain ⟨hb₀, hb₁⟩ := hbudget P hP
  obtain ⟨hside, _⟩ := hthreshold (Fintype.card I) (Fintype.card (Option K × I))
    P' C L S ρ δ (hP.trans hPP) (hn.trans hPP) (hd.trans hPP) hC (hCP.trans hEP)
    hL (hLP.trans hEP) hS (hSP.trans hEP) hρ (hρP.trans hEP) hδ hδP
  have hZ := selectedResidueSmoothWeight_pos_of_threshold m (cubeModePolynomialBudget_pos q hL).le
    hS hρ hδ stride hs hstride H (fun j => hside.trans (hb₁.trans (hsize j))) G hG V hV hwidth
  refine ⟨hZ, ?_⟩
  apply le_trans ?_ (fourierModeError_cost_le hB hε)
  unfold affineCubeFourierSum affineCubeFourierProjection
  apply selectedResidueSmoothPMF_discard_error stride G V hV hZ
    (fun z => layeredSiteWeight Q (fun s => affineSite root difference s) test (fun k j => ((anchor + z) (k, j) : ℝ)))
    c (fun a z => layeredCoefficientCharacter
      (fun j => affineModeLift (coefficientFunctional (fun d t => (frequency a j d t : ℝ))))
      p (fun k j => ((anchor + z) (k, j) : ℝ)))
    (fun a => affineCubeModeFactors U root difference (frequency a)) hcoefficients hδ.le
  intro a hbad
  obtain ⟨_, hr⟩ := hremove anchor (hP.trans hPP) (hn.trans hPP) (hd.trans hPP)
    U root difference hlin hL hC (hLP.trans hEP) (hCP.trans hEP) hsite (frequency a) (hbound a)
    ((not_affineCubeModeFactors_iff U root difference (frequency a)).mp hbad)
    p hp hm stride hs hS (hSP.trans hEP) hρ hδ (hρP.trans hEP) hδP hstride
    H (fun j => hb₀.trans (hsize j)) hrank (hb₀.trans hR) Q hQ test htest G hG V hV hwidth
  simpa only [layeredModeTestedPhase_eq_weight_mul] using hr

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators Classical

noncomputable def retainedSiteFourierSum {K F : Type*} [Fintype K] [Fintype F] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (b : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ) (c : F → ℂ)
    (x : ∀ j, SubspaceArrayTorus (Finset (Fin q)) (U j)) : ℂ :=
  ∑ a, if affineCubeModeFactors U root difference (frequency a) then
    c a * ∏ j, subspaceArrayCharacter (U j) (b a j) (x j) else 0

theorem retainedSiteFourierSum_norm_le {K F : Type*} [Fintype K] [Fintype F] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (b : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ) (c : F → ℂ)
    (x : ∀ j, SubspaceArrayTorus (Finset (Fin q)) (U j)) :
    ‖retainedSiteFourierSum U root difference frequency b c x‖ ≤ ∑ a, ‖c a‖ := by
  unfold retainedSiteFourierSum
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : affineCubeModeFactors U root difference (frequency a)
  · simp [ha, norm_prod, subspaceArrayCharacter_norm]
  · simp [ha]

theorem exists_geometric_site_fourier_projection (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K : Type*} [Fintype K]
    (root : K → ℤ) (difference : Fin q → K → ℤ)
    {P : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card K : ℝ) ≤ P)
    (_hsite : ∀ (s : Finset (Fin q)) k,
      |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ Real.exp P),
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hfrequency : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t,
      |(frequency a j d t : ℝ)| ≤ Real.exp P),
    ∃ b : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ,
      (∀ a j s t, |(b a j s t : ℝ)| ≤ Real.exp ((P + A) ^ A)) ∧
      ∀ {I : Type*} (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
        (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
        (hm : ∀ j d, coefficients (p j) d ∈ U j) (c : F → ℂ) (x : Option K → I → ℝ),
        affineCubeFourierProjection U root difference frequency p c x =
          retainedSiteFourierSum U root difference frequency b c
            (affineCoveredSiteSample U root difference D p hm x) := by
  obtain ⟨A, hA, hcover⟩ := exists_geometric_retained_common_cover m q
  refine ⟨A, hA, ?_⟩
  intro K _ root difference P hP hK hsite
  obtain ⟨D, hD, hDP, hrows⟩ := hcover root difference hP hK hsite
  refine ⟨D, hD, hDP, ?_⟩
  intro J _ F _ U frequency hfrequency
  choose b hb hchar using fun a : {a : F // affineCubeModeFactors U root difference (frequency a)} =>
    hrows U (frequency a) (hfrequency a) a.property
  let row : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ := fun a =>
    if ha : affineCubeModeFactors U root difference (frequency a) then b ⟨a, ha⟩ else fun _ => 0
  refine ⟨row, ?_, ?_⟩
  · intro a j s t
    by_cases ha : affineCubeModeFactors U root difference (frequency a)
    · simpa only [row, dite_eq_left ha] using hb ⟨a, ha⟩ j s t
    · simp [row, ha, (Real.exp_pos _).le]
  · intro I p hp hm c x
    unfold affineCubeFourierProjection retainedSiteFourierSum
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : affineCubeModeFactors U root difference (frequency a)
    · rw [ite_eq_left ha, ite_eq_left ha]
      congr 1
      simpa only [row, dite_eq_left ha] using
        layeredCoefficientCharacter_of_site_factorization U root difference D
          (frequency a) (b ⟨a, ha⟩) (hchar ⟨a, ha⟩) p hp hm x
    · simp only [ite_eq_right ha]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators Classical

theorem exists_fixed_kernel_site_fourier_projection (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K₀ : Type*} [Fintype K₀]
    (root₀ : K₀ → ℤ) (difference₀ : Fin q → K₀ → ℤ)
    (a : ℤ) (_ha : a ≠ 0)
    (_hperiod : integerScalarLattice (Fin q) a ≤ (Matrix.of difference₀).mulVecLin.range)
    {P : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card K₀ : ℝ) ≤ P)
    (_hsite : ∀ (s : Finset (Fin q)) k,
      |((affineSite root₀ difference₀ s (some k) : ℤ) : ℝ)| ≤ Real.exp P),
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {K : Type*} [Fintype K] (root : K → ℤ) (difference : Fin q → K → ℤ) (e : K₀ → K)
    (_hroot : ∀ k, root (e k) = root₀ k) (_hdifference : ∀ i k, difference i (e k) = difference₀ i k)
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hfrequency : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t,
      |(frequency a j d t : ℝ)| ≤ Real.exp P),
    ∃ b : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ,
      (∀ a j s t, |(b a j s t : ℝ)| ≤ Real.exp ((P + A) ^ A)) ∧
      ∀ {I : Type*} (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
        (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
        (hm : ∀ j d, coefficients (p j) d ∈ U j) (c : F → ℂ) (x : Option K → I → ℝ),
        affineCubeFourierProjection U root difference frequency p c x =
          retainedSiteFourierSum U root difference frequency b c
            (affineCoveredSiteSample U root difference D p hm x) := by
  obtain ⟨A, hA, hcover⟩ := exists_fixed_kernel_geometric_cover m q
  refine ⟨A, hA, ?_⟩
  intro K₀ _ root₀ difference₀ a ha hperiod P hP hK hsite
  obtain ⟨D, hD, hDP, hrows⟩ := hcover root₀ difference₀ a ha hperiod hP hK hsite
  refine ⟨D, hD, hDP, ?_⟩
  intro K _ root difference e hroot hdifference J _ F _ U frequency hfrequency
  choose b hb hchar using fun a : {a : F // affineCubeModeFactors U root difference (frequency a)} =>
    hrows root difference e hroot hdifference U (frequency a) (hfrequency a) a.property
  let row : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ := fun a =>
    if ha : affineCubeModeFactors U root difference (frequency a) then b ⟨a, ha⟩ else fun _ => 0
  refine ⟨row, ?_, ?_⟩
  · intro a j s t
    by_cases ha : affineCubeModeFactors U root difference (frequency a)
    · simpa only [row, dite_eq_left ha] using hb ⟨a, ha⟩ j s t
    · simp [row, ha, (Real.exp_pos _).le]
  · intro I p hp hm c x
    unfold affineCubeFourierProjection retainedSiteFourierSum
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : affineCubeModeFactors U root difference (frequency a)
    · rw [ite_eq_left ha, ite_eq_left ha]
      congr 1
      simpa only [row, dite_eq_left ha] using
        layeredCoefficientCharacter_of_site_factorization U root difference D
          (frequency a) (b ⟨a, ha⟩) (hchar ⟨a, ha⟩) p hp hm x
    · simp only [ite_eq_right ha]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators Matrix Classical

noncomputable def sectionSiteFrequency {K : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*}
    (T : ∀ j : Fin m, Matrix (BoundedCoefficientExponent K (j.val + 1)) (Finset (Fin q)) ℤ)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) : ∀ j, Matrix (Finset (Fin q)) (J j) ℤ :=
  fun j => (T j).transpose * Matrix.of (fun e a => frequency j e.val a)

theorem sectionSiteFrequency_bound {K : Type*} [Fintype K] {m q : ℕ} {J : Fin m → Type*}
    (T : ∀ j : Fin m, Matrix (BoundedCoefficientExponent K (j.val + 1)) (Finset (Fin q)) ℤ)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    {B C : ℝ} (hC : 0 ≤ C) (hT : ∀ j s, (∑ e, |(T j e s : ℝ)|) ≤ B)
    (hf : ∀ j e, e.degree ≤ j.val + 1 → ∀ a, |(frequency j e a : ℝ)| ≤ C)
    (j : Fin m) (s : Finset (Fin q)) (a : J j) :
    |(sectionSiteFrequency T frequency j s a : ℝ)| ≤ B * C :=
  integer_section_frequency_bound (T j) (Matrix.of (fun e a => frequency j e.val a))
    hC (hT j) (fun e a => hf j e.val e.property a) s a

theorem section_retained_fourier_sum {I K F : Type*} [Fintype K] [Fintype F] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) (d : ℕ) (hd : 0 < d)
    (T : ∀ j : Fin m, Matrix (BoundedCoefficientExponent K (j.val + 1)) (Finset (Fin q)) ℤ)
    (hT : ∀ j (x : BoundedCoefficientExponent K (j.val + 1) → U j),
      let E := boundedSiteMatrix (j.val + 1) (fun s k => affineSite root difference s (some k))
      matrixModuleAction (fun s e => (E s e : ℝ))
        (matrixModuleAction (fun e s => (T j e s : ℝ))
          (matrixModuleAction (fun s e => (E s e : ℝ)) x)) =
        (d : ℝ) • matrixModuleAction (fun s e => (E s e : ℝ)) x)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (x : Option K → I → ℝ) :
    affineCubeFourierProjection U root difference frequency p c x =
      retainedSiteFourierSum U root difference frequency (fun a => sectionSiteFrequency T (frequency a)) c
        (affineCoveredSiteSample U root difference d p hm x) := by
  unfold affineCubeFourierProjection retainedSiteFourierSum
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : affineCubeModeFactors U root difference (frequency a)
  · rw [ite_eq_left ha, ite_eq_left ha]
    congr 1
    apply layeredCoefficientCharacter_of_site_factorization U root difference d (frequency a)
      (sectionSiteFrequency T (frequency a)) _ p hp hm x
    intro j v hv
    obtain ⟨M, hM⟩ := affineCubeModeFactors_bounded U root difference (frequency a) ha j
    exact integer_section_polynomial_character (U j) (j.val + 1)
      (fun s k => affineSite root difference s (some k)) (T j) d hd (hT j) (frequency a j) M hM v hv
  · simp only [ite_eq_right ha]

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SigmaProductPeriodization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {A : Type*} [Fintype A] {D : A → Type*}

noncomputable def sigmaProductKernel (H : ∀ a, (D a → ℝ) → ℝ)
    (x : (Σ a, D a) → ℝ) : ℝ :=
  ∏ a, H a (fun i => x ⟨a, i⟩)

theorem sigmaProductKernel_small_box (H : ∀ a, (D a → ℝ) → ℝ)
    (hs : ∀ a x, H a x ≠ 0 → ∀ i, |x i| < 1 / 2)
    (x : (Σ a, D a) → ℝ) (hx : sigmaProductKernel H x ≠ 0) :
    ∀ i, |x i| < 1 / 2 := by
  classical
  intro ⟨a, i⟩
  apply hs a _ _ i
  exact Finset.prod_ne_zero_iff.mp hx a (Finset.mem_univ a)

theorem positiveIntegerPeriodization_eq_nonzero_shift {I : Type*}
    (H : (I → ℝ) → ℝ) (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1 / 2)
    (x : I → ℝ) (n : I → ℤ) (hn : H (fun i => x i + (n i : ℝ)) ≠ 0) :
    positiveIntegerPeriodization H x = H (fun i => x i + (n i : ℝ)) := by
  apply tsum_eq_single n
  intro m hm
  by_contra hnonzero
  exact hm (integer_shifts_small_box_injective x m n (hs _ hnonzero) (hs _ hn))

theorem positiveIntegerPeriodization_sigmaProductKernel
    (H : ∀ a, (D a → ℝ) → ℝ)
    (hs : ∀ a x, H a x ≠ 0 → ∀ i, |x i| < 1 / 2)
    (x : (Σ a, D a) → ℝ) :
    positiveIntegerPeriodization (sigmaProductKernel H) x =
      ∏ a, positiveIntegerPeriodization (H a) (fun i => x ⟨a, i⟩) := by
  classical
  by_cases hall : ∀ a, ∃ n : D a → ℤ,
      H a (fun i => x ⟨a, i⟩ + (n i : ℝ)) ≠ 0
  · choose n hn using hall
    let N : (Σ a, D a) → ℤ := fun i => n i.1 i.2
    have hN : sigmaProductKernel H (fun i => x i + (N i : ℝ)) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr (fun a _ => hn a)
    rw [positiveIntegerPeriodization_eq_nonzero_shift _
      (sigmaProductKernel_small_box H hs) x N hN]
    unfold sigmaProductKernel
    apply Finset.prod_congr rfl
    intro a _
    exact (positiveIntegerPeriodization_eq_nonzero_shift (H a) (hs a)
      (fun i => x ⟨a, i⟩) (n a) (hn a)).symm
  · push Not at hall
    obtain ⟨a, ha⟩ := hall
    have hleft : positiveIntegerPeriodization (sigmaProductKernel H) x = 0 := by
      have hz (n : (Σ a, D a) → ℤ) :
          sigmaProductKernel H (fun i => x i + (n i : ℝ)) = 0 := by
        unfold sigmaProductKernel
        exact Finset.prod_eq_zero (Finset.mem_univ a) (ha (fun i => n ⟨a, i⟩))
      simp only [positiveIntegerPeriodization, hz, tsum_zero]
    have hright : positiveIntegerPeriodization (H a) (fun i => x ⟨a, i⟩) = 0 := by
      simp only [positiveIntegerPeriodization, ha, tsum_zero]
    rw [hleft]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ a) hright

theorem smallBoxTorusKernel_sigmaProductKernel
    (H : ∀ a, (D a → ℝ) → ℝ)
    (hs : ∀ a x, H a x ≠ 0 → ∀ i, |x i| < 1 / 2)
    (z : (Σ a, D a) → UnitAddCircle) :
    smallBoxTorusKernel (sigmaProductKernel H) z =
      ∏ a, smallBoxTorusKernel (H a) (fun i => z ⟨a, i⟩) := by
  have hcoe (x : (Σ a, D a) → ℝ) :
      smallBoxTorusKernel (sigmaProductKernel H) (fun i => (x i : UnitAddCircle)) =
        ∏ a, smallBoxTorusKernel (H a) (fun i => (x ⟨a, i⟩ : UnitAddCircle)) := by
    simp only [smallBoxTorusKernel,
      realPeriodicTorusLift_coe _ (positiveIntegerPeriodization_periodic _)]
    exact positiveIntegerPeriodization_sigmaProductKernel H hs x
  simpa only [coe_centeredCircleLift] using hcoe (fun i => centeredCircleLift (z i))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedJointAmbientKernel
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped BigOperators NNReal

variable {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (c w : ∀ j : Fin m, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
variable (f : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → ℝ → ℝ)

noncomputable def coefficientJointAmbientKernel (v : CoefficientAmbientIndex K J → ℝ) : ℝ :=
  ∏ s : CoefficientSlot K m,
    canonicalAmbientKernel (euclideanSubspace (U s.1)) (b s.1) (o s.1)
      (fun i => c s.1 i s.2) (fun i => w s.1 i s.2) (fun i => f s.1 i s.2)
      (fun i => v ⟨s,i⟩)

theorem coefficientJointAmbientKernel_support (v : CoefficientAmbientIndex K J → ℝ)
    (hv : coefficientJointAmbientKernel U b o c w f v ≠ 0) :
    ∀ i, |v i| < 1/2 := by
  rintro ⟨s,i⟩
  exact canonicalAmbientKernel_support _ _ _ _ _ _ _
    ((Finset.prod_ne_zero_iff.mp hv) s (Finset.mem_univ s)) i

theorem coefficientJointAmbientKernel_bounds {B L : ℝ≥0} (hB : 1 ≤ B)
    (hcap : ∀ (s : CoefficientSlot K m) x,
      0 ≤ canonicalAmbientKernel (euclideanSubspace (U s.1)) (b s.1) (o s.1)
        (fun i => c s.1 i s.2) (fun i => w s.1 i s.2) (fun i => f s.1 i s.2) x ∧
      canonicalAmbientKernel (euclideanSubspace (U s.1)) (b s.1) (o s.1)
        (fun i => c s.1 i s.2) (fun i => w s.1 i s.2) (fun i => f s.1 i s.2) x ≤ B)
    (hlip : ∀ s : CoefficientSlot K m, LipschitzWith L
      (canonicalAmbientKernel (euclideanSubspace (U s.1)) (b s.1) (o s.1)
        (fun i => c s.1 i s.2) (fun i => w s.1 i s.2) (fun i => f s.1 i s.2))) :
    (∀ x, 0 ≤ coefficientJointAmbientKernel U b o c w f x ∧
      coefficientJointAmbientKernel U b o c w f x ≤ (B : ℝ)^Fintype.card (CoefficientSlot K m)) ∧
    LipschitzWith (Fintype.card (CoefficientSlot K m) * L * B^Fintype.card (CoefficientSlot K m))
      (coefficientJointAmbientKernel U b o c w f) := by
  let H := fun (s : CoefficientSlot K m) (x : CoefficientAmbientIndex K J → ℝ) =>
    canonicalAmbientKernel (euclideanSubspace (U s.1)) (b s.1) (o s.1)
      (fun i => c s.1 i s.2) (fun i => w s.1 i s.2) (fun i => f s.1 i s.2)
      (fun i => x ⟨s,i⟩)
  have hL : ∀ s, LipschitzWith L (H s) := by
    intro s
    apply LipschitzWith.of_dist_le_mul
    intro x y
    refine ((hlip s).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    exact dist_le_pi_dist x y ⟨s,i⟩
  obtain ⟨hbnd, hprod⟩ := bounded_lipschitz_real_prod H hB hL
    (fun s x => by rw [abs_of_nonneg (hcap s _).1]; exact (hcap s _).2)
  refine ⟨?_, hprod⟩
  intro x
  have h0 : 0 ≤ coefficientJointAmbientKernel U b o c w f x :=
    Finset.prod_nonneg (fun s _ => (hcap s _).1)
  exact ⟨h0, (le_abs_self _).trans (hbnd x)⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

noncomputable def allocatedCoefficientJointAmbientKernel
    (x : CoefficientAmbientIndex (LayerSamplerVariables G I n B) J → ℝ) : ℝ :=
  coefficientJointAmbientKernel U b o (allocatedLayerCenters B U b S)
    (allocatedLayerWidths B U b S) (allocatedLayerIntegerInterpolation B U b S) x

include hC hV in
theorem allocatedAmbientKernelFactor_bounds (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (s : CoefficientSlot (LayerSamplerVariables G I n B) m) :
    (∀ x, 0 ≤ canonicalAmbientKernel (euclideanSubspace (U s.1)) (b s.1) (o s.1)
        (fun i => allocatedLayerCenters B U b S s.1 i s.2)
        (fun i => allocatedLayerWidths B U b S s.1 i s.2)
        (fun i => allocatedLayerIntegerInterpolation B U b S s.1 i s.2) x ∧
      canonicalAmbientKernel (euclideanSubspace (U s.1)) (b s.1) (o s.1)
        (fun i => allocatedLayerCenters B U b S s.1 i s.2)
        (fun i => allocatedLayerWidths B U b S s.1 i s.2)
        (fun i => allocatedLayerIntegerInterpolation B U b S s.1 i s.2) x ≤
          allocatedAmbientFactorCap (G := G) B R σ S.value V) ∧
    LipschitzWith (allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V)
      (canonicalAmbientKernel (euclideanSubspace (U s.1)) (b s.1) (o s.1)
        (fun i => allocatedLayerCenters B U b S s.1 i s.2)
        (fun i => allocatedLayerWidths B U b S s.1 i s.2)
        (fun i => allocatedLayerIntegerInterpolation B U b S s.1 i s.2)) := by
  obtain ⟨hcap, hlip⟩ := allocatedLayerMixedInterpolation_bounds B U b S hR hσ s.1 s.2
  obtain ⟨ha, hl⟩ := canonicalAmbientKernel_bounds (euclideanSubspace (U s.1)) (b s.1) (o s.1)
    _ _ _ hcap hlip (hC s.1) (hV s.1)
  have hcaple : V s.1 * allocatedLayerMixedCap (G := G) B R σ S.value s.1 ≤
      allocatedAmbientFactorCap (G := G) B R σ S.value V := by
    apply le_trans (Finset.single_le_sum
      (f := fun j => V j * allocatedLayerMixedCap (G := G) B R σ S.value j)
      (fun _ _ => zero_le) (Finset.mem_univ s.1))
    exact le_add_of_nonneg_left (by norm_num)
  have hliple : allocatedAmbientLayerLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V s.1 ≤
      allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V := by
    unfold allocatedAmbientFactorLip
    exact Finset.single_le_sum
      (f := fun j => allocatedAmbientLayerLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V j)
      (fun _ _ => zero_le) (Finset.mem_univ s.1)
  refine ⟨fun x => ⟨(ha x).1, (ha x).2.trans ?_⟩, hl.weaken hliple⟩
  exact_mod_cast hcaple

include hC hV in
theorem allocatedCoefficientJointAmbientKernel_bounds
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) :
    let A := allocatedAmbientFactorCap (G := G) B R σ S.value V
    let L := allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V
    let N := Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    (∀ x, 0 ≤ allocatedCoefficientJointAmbientKernel B U b S o x ∧
      allocatedCoefficientJointAmbientKernel B U b S o x ≤ (A : ℝ)^N) ∧
    LipschitzWith (N * L * A^N) (allocatedCoefficientJointAmbientKernel B U b S o) := by
  have h := allocatedAmbientKernelFactor_bounds B U b S o C V hC hV hR hσ
  exact coefficientJointAmbientKernel_bounds U b o _ _ _
    (allocatedAmbientFactorCap_one_le (G := G) B R σ S.value V)
    (fun s x => (h s).1 x) (fun s => (h s).2)

theorem allocatedCoefficientJointAmbientKernel_support
    (x : CoefficientAmbientIndex (LayerSamplerVariables G I n B) J → ℝ)
    (hx : allocatedCoefficientJointAmbientKernel B U b S o x ≠ 0) :
    ∀ i, |x i| < 1/2 := coefficientJointAmbientKernel_support U b o _ _ _ x hx

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CanonicalCoefficientCoverLift
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule

variable {D : Type*} [Fintype D] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W)

noncomputable def normalizedLatticeRepresentative (x : W × (Fin n → ℤ)) : W :=
  x.1 - W.orthogonalProjectionOnto (standardLatticeIntegerLift W b hb x.2).val

theorem normalizedLatticeRepresentative_continuous :
    Continuous (normalizedLatticeRepresentative W b hb) := by
  have hc : Continuous (standardLatticeIntegerLift W b hb) := continuous_of_discreteTopology
  exact continuous_fst.sub (W.orthogonalProjectionOnto.continuous.comp
    (continuous_subtype_val.comp (hc.comp continuous_snd)))

theorem normalizedLatticeRepresentative_mk (x : W × (Fin n → ℤ)) :
    (QuotientAddGroup.mk (normalizedLatticeRepresentative W b hb x) :
      W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) =
      normalizedLatticeQuotient W b hb x :=
  (normalizedLatticeQuotient_linear_lift W b hb x).symm

noncomputable def normalizedCoverLift (d : ℕ) (x : W × (Fin n → ℤ)) :
    W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup :=
  QuotientAddGroup.mk ((d : ℝ)⁻¹ • normalizedLatticeRepresentative W b hb x)

theorem normalizedCoverLift_continuous (d : ℕ) :
    Continuous (normalizedCoverLift W b hb d) := by
  have hc : Continuous (fun _ : W × (Fin n → ℤ) => (d : ℝ)⁻¹) := continuous_const
  exact QuotientAddGroup.continuous_mk.comp
    (hc.smul (normalizedLatticeRepresentative_continuous W b hb))

theorem normalizedCoverLift_projection (d : ℕ) (hd : 0 < d) (x : W × (Fin n → ℤ)) :
    quotientIntegerCover (latticeSection (standardEuclideanLattice D) W).toAddSubgroup d
        (normalizedCoverLift W b hb d x) = normalizedLatticeQuotient W b hb x := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  change quotientIntegerCover _ d (QuotientAddGroup.mk' _
    ((d : ℝ)⁻¹ • normalizedLatticeRepresentative W b hb x)) = _
  rw [quotientIntegerCover_mk, smul_smul, mul_inv_cancel₀ hd0, one_smul]
  exact normalizedLatticeRepresentative_mk W b hb x

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module Submodule
open scoped Classical

variable {D R : Type*} [Fintype D] [Fintype R] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
variable [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
variable (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
variable [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem normalizedCoverLift_reference (d : ℕ) (hd : 0 < d)
    [Fintype (quotientIntegerCover (latticeSection (standardEuclideanLattice D) W).toAddSubgroup d).ker]
    {Ω : Set (EuclideanSpace ℝ D)} (hΩm : MeasurableSet Ω)
    (hΩ : Ω ⊆ standardLatticeSmallBox D) :
    finiteKernelLiftLaw
      (quotientIntegerCover (latticeSection (standardEuclideanLattice D) W).toAddSubgroup d)
      (normalizedChartReference W b Ω) (normalizedCoverLift W b hb d) =
    μ.restrict (quotientIntegerCover
      (latticeSection (standardEuclideanLattice D) W).toAddSubgroup d ⁻¹'
        normalizedChartRegion W b hb Ω) := by
  let Λ := latticeSection (standardEuclideanLattice D) W
  let : DiscreteTopology Λ.toAddSubgroup := latticeSection_discrete (standardEuclideanLattice D) W
  let : IsClosed (Λ.toAddSubgroup : Set W) := AddSubgroup.isClosed_of_discreteTopology
  let : CompactSpace (W ⧸ Λ.toAddSubgroup) := latticeQuotient_compact Λ
  let : BorelSpace (W ⧸ Λ.toAddSubgroup) := QuotientAddGroup.borelSpace
  let : IsFiniteMeasure (normalizedChartReference W b Ω) :=
    normalizedChartReference_finite W b hb μ hΩm hΩ
  apply finiteKernelLift_restrict _ (quotientIntegerCover_continuous _ d)
    (quotientIntegerCover_surjective _ d hd) μ μ
    (latticeCover_measurePreserving Λ μ d hd)
    (normalizedChartRegion_measurable W b hb hΩm hΩ) _ _
    (normalizedCoverLift_continuous W b hb d).measurable
  have he : (quotientIntegerCover Λ.toAddSubgroup d ∘ normalizedCoverLift W b hb d) =
      normalizedLatticeQuotient W b hb := by
    funext x
    exact normalizedCoverLift_projection W b hb d hd x
  rw [he]
  exact normalizedChartReference_map W b hb μ hΩm hΩ

theorem normalizedCoverResidues_reference
    (bW : Basis R ℤ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup)
    (d : ℕ) [NeZero d]
    {Ω : Set (EuclideanSpace ℝ D)} (hΩm : MeasurableSet Ω)
    (hΩ : Ω ⊆ standardLatticeSmallBox D) :
    ((normalizedChartReference W b Ω).prod
      (PMF.uniformOnFinite (R → ZMod d)).toMeasure).map
        (fun p => normalizedCoverLift W b hb d p.1 +
          (coverKernelBasisEquiv (latticeSection (standardEuclideanLattice D) W).toAddSubgroup
            bW d (Nat.pos_of_ne_zero (NeZero.ne d)) p.2).val) =
    μ.restrict (quotientIntegerCover
      (latticeSection (standardEuclideanLattice D) W).toAddSubgroup d ⁻¹'
        normalizedChartRegion W b hb Ω) := by
  let Λ := latticeSection (standardEuclideanLattice D) W
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let : Fintype (quotientIntegerCover Λ.toAddSubgroup d).ker :=
    Fintype.ofEquiv (R → ZMod d) (coverKernelBasisEquiv Λ.toAddSubgroup bW d hd).toEquiv
  let : DiscreteTopology Λ.toAddSubgroup := latticeSection_discrete (standardEuclideanLattice D) W
  let : IsClosed (Λ.toAddSubgroup : Set W) := AddSubgroup.isClosed_of_discreteTopology
  let : BorelSpace (W ⧸ Λ.toAddSubgroup) := QuotientAddGroup.borelSpace
  let : IsFiniteMeasure (normalizedChartReference W b Ω) :=
    normalizedChartReference_finite W b hb μ hΩm hΩ
  rw [finiteKernelLiftLaw_basisResidues Λ.toAddSubgroup bW d _ _
    (normalizedCoverLift_continuous W b hb d).measurable]
  exact normalizedCoverLift_reference W b hb μ d hd hΩm hΩ

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule

variable {K : Type*} [Fintype K] {m : ℕ} {J I : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

noncomputable def canonicalCoefficientCoverLift (d : ℕ)
    (x : CoefficientSamplerArrays (K := K) I n) : CoefficientTorus (K := K) U :=
  (euclideanCoefficientEquiv U).symm (fun j e =>
    normalizedCoverLift (euclideanSubspace (U j)) (b j) (hb j) d
      (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (x j) e)))

omit [Fintype K] in
theorem canonicalCoefficientCoverLift_projection (d : ℕ) (hd : 0 < d)
    (x : CoefficientSamplerArrays (K := K) I n) :
    quotientIntegerCover (coefficientIntegerLattice U) d
        (canonicalCoefficientCoverLift U b hb o d x) = canonicalCoefficientSample U b hb o x := by
  apply (euclideanCoefficientEquiv U).injective
  change euclideanCoefficientEquiv U (d • canonicalCoefficientCoverLift U b hb o d x) = _
  rw [map_nsmul, canonicalCoefficientCoverLift, AddEquiv.apply_symm_apply,
    canonicalCoefficientSample, AddEquiv.apply_symm_apply]
  funext j e
  exact normalizedCoverLift_projection (euclideanSubspace (U j)) (b j) (hb j) d hd _

theorem canonicalCoefficientCoverLift_measurable
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (d : ℕ) : Measurable (canonicalCoefficientCoverLift (K := K) U b hb o d) := by
  apply (euclideanCoefficientMeasurableEquiv U).symm.measurable.comp
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro e
  exact (normalizedCoverLift_continuous (euclideanSubspace (U j)) (b j) (hb j) d).measurable.comp
    ((orthonormalMixedChart (o j)).measurable.comp ((measurable_pi_apply e).comp
      ((mixedArrayRegroup _ _ _).measurable.comp (measurable_pi_apply j))))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineCoefficientCoverTilt
noncomputable section
namespace OAI

section

namespace Erdos3

open Polynomial

theorem exists_integer_cover_threshold (A₀ : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ P : ℝ, 0 ≤ P →
      Real.exp ((P + A₀) ^ A₀) ≤ Real.exp ((P + A) ^ A) ∧
      Real.exp P * Real.exp ((P + A₀) ^ A₀) ≤ Real.exp ((P + A) ^ A) := by
  obtain ⟨A, hA, hpoly⟩ := exists_natPolynomial_eval_budget (X + (X + C A₀) ^ A₀ + 1)
  refine ⟨A, hA, ?_⟩
  intro P hP
  have he : P + (P + A₀) ^ A₀ + 1 ≤ (P + A) ^ A := by
    simpa [Polynomial.eval₂_pow] using hpoly P hP
  constructor
  · apply Real.exp_le_exp.mpr
    linarith
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

theorem affineSampleCoefficientArray_smul {I K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (r : ℝ) (b : Option K → I → ℝ) :
    affineSampleCoefficientArray U (fun j => r • p j)
      (fun j => coefficients_smul_mem (U j) (p j) (hm j) r) b =
      r • affineSampleCoefficientArray U p hm b := by
  funext s
  apply Subtype.ext
  change (affineSampleCoefficientArray U (fun j => r • p j) _ b s).val =
    r • (affineSampleCoefficientArray U p hm b s).val
  rw [affineSampleCoefficientArray_val, affineSampleCoefficientArray_val]
  simp only [map_smul, Finsupp.smul_apply]

noncomputable def affineCoefficientCoverSample {I K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) (b : Option K → I → ℝ) : CoefficientTorus (K := K) U :=
  QuotientAddGroup.mk' (coefficientIntegerLattice U) ((q : ℝ)⁻¹ • affineSampleCoefficientArray U p hm b)

theorem affineCoefficientCoverSample_eq_scaled {I K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) (b : Option K → I → ℝ) :
    affineCoefficientCoverSample U p hm q b =
      affineSampleCoefficientTorus U (fun j => (q : ℝ)⁻¹ • p j)
        (fun j => coefficients_smul_mem (U j) (p j) (hm j) (q : ℝ)⁻¹) b := by
  rw [affineSampleCoefficientTorus, affineSampleCoefficientArray_smul]
  rfl

theorem affineCoefficientCoverSample_projection {I K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) (hq : 0 < q) (b : Option K → I → ℝ) :
    quotientIntegerCover (coefficientIntegerLattice U) q (affineCoefficientCoverSample U p hm q b) =
      affineSampleCoefficientTorus U p hm b := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [affineCoefficientCoverSample, quotientIntegerCover_mk,
    smul_smul, mul_inv_cancel₀ hq0, one_smul]
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

theorem exists_affine_coefficient_haar_comparison (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖(∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        coefficientTorusFourierSum U frequency c
          (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ)))) -
      (∫ x, coefficientTorusFourierSum U frequency c x ∂μ)‖ ≤ ε := by
  obtain ⟨A, hA, hnormalization⟩ := exists_affine_coefficient_fourier_normalization m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U _ _ μ _ _ C hC hCP frequency hbound c B hB hBP hcoefficients
    p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
  obtain ⟨hZ, hnorm⟩ := hnormalization hP hn hd U hC hCP frequency hbound c hB hBP hcoefficients
    p hp hm stride hs hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
  refine ⟨hZ, ?_⟩
  rw [coefficientTorusFourierSum_integral]
  simpa only [coefficientTorusFourierSum, coefficientTorusCharacter_sample U _ p hp hm] using hnorm

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

theorem exists_affine_coefficient_haar_approximation (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (f : CoefficientTorus (K := K) U → ℂ) (_hf : Integrable f μ)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ x, ‖f x - coefficientTorusFourierSum U frequency c x‖ ≤ η),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖(∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        f (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ)))) -
      (∫ x, f x ∂μ)‖ ≤ 2 * η + ε := by
  obtain ⟨A, hA, hcomparison⟩ := exists_affine_coefficient_haar_comparison m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U _ _ μ _ _ C hC hCP frequency hbound c B hB hBP hcoefficients
    p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth f hf η hη happrox
  obtain ⟨hZ, hcomp⟩ := hcomparison hP hn hd U μ hC hCP frequency hbound c hB hBP hcoefficients
    p hp hm stride hs hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
  refine ⟨hZ, ?_⟩
  let g := coefficientTorusFourierSum U frequency c
  let sample (z : Option K × I → ℤ) := affineSampleCoefficientTorus U p hm (fun k j => (z (k, j) : ℝ))
  let E (a : CoefficientTorus (K := K) U → ℂ) :=
    ∑' z, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) * a (sample z)
  have hfirst := selectedResidueSmoothPMF_approximation stride G V hV hZ
    (fun _ => 1) (fun z => f (sample z)) (fun z => g (sample z)) hη
    (fun _ _ => by simp) (fun z _ => happrox (sample z))
  simp only [one_mul] at hfirst
  have hlast := probability_integral_approximation μ g f
    (coefficientTorusFourierSum_integrable U frequency c μ) hf
    (fun x => by simpa only [norm_sub_rev] using happrox x)
  have htri := norm_sub_le_norm_sub_add_norm_sub (E f) (E g) (∫ x, f x ∂μ)
  have htri' := norm_sub_le_norm_sub_add_norm_sub (E g) (∫ x, g x ∂μ) (∫ x, f x ∂μ)
  change ‖E f - E g‖ ≤ η at hfirst
  change ‖E g - ∫ x, g x ∂μ‖ ≤ ε at hcomp
  change ‖E f - ∫ x, f x ∂μ‖ ≤ 2 * η + ε
  linarith

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

theorem exists_affine_coefficient_cover_haar_approximation (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) (_hq : 0 < q) (_hqP : (q : ℝ) ≤ Real.exp P)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (f : CoefficientTorus (K := K) U → ℂ) (_hf : Integrable f μ)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ x, ‖f x - coefficientTorusFourierSum U frequency c x‖ ≤ η),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖(∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        f (affineCoefficientCoverSample U p _hm q (fun k j => (z (k, j) : ℝ)))) -
      (∫ x, f x ∂μ)‖ ≤ 2 * η + ε := by
  obtain ⟨A₀, _, hcomparison⟩ := exists_affine_coefficient_haar_approximation m
  obtain ⟨A, hA, hbudget⟩ := exists_integer_cover_threshold A₀
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U _ _ μ _ _ C hC hCP frequency hbound c B hB hBP hcoefficients
    p hp hm q hq hqP stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth f hf η hη happrox
  have hb := hbudget P hP
  have hR0 : 0 ≤ R := (Real.exp_pos _).le.trans hR
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hscaledR : Real.exp ((P + A₀) ^ A₀) ≤ R / q := by
    apply (le_div_iff₀ hq0).mpr
    calc
      _ ≤ Real.exp P * Real.exp ((P + A₀) ^ A₀) := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hqP (Real.exp_pos ((P + A₀) ^ A₀)).le
      _ ≤ Real.exp ((P + A) ^ A) := hb.2
      _ ≤ R := hR
  obtain ⟨hZ, he⟩ := hcomparison hP hn hd U μ hC hCP frequency hbound c hB hBP hcoefficients
    (fun j => (q : ℝ)⁻¹ • p j) (fun j => (hp j).smul (q : ℝ)⁻¹)
    (fun j => coefficients_smul_mem (U j) (p j) (hm j) (q : ℝ)⁻¹)
    stride hs hS hSP hρ hε hρP hεP hstride H (fun k => hb.1.trans (hsize k))
    (fun j => (hrank j).div_nat hR0 q hq) hscaledR G hG V hV hwidth f hf hη happrox
  refine ⟨hZ, ?_⟩
  simpa only [affineCoefficientCoverSample_eq_scaled] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

theorem exists_affine_coefficient_density_mass (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (_hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (D : CoefficientTorus (K := K) U → ℝ) (_hD : Integrable D μ)
    (_hDmass : (∫ x, D x ∂μ) = 1)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ x, ‖(D x : ℂ) - coefficientTorusFourierSum U frequency c x‖ ≤ η),
    ∃ _hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    |selectedResidueDensityMass stride G V
      (fun z => D (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ)))) - 1| ≤
      2 * η + ε := by
  obtain ⟨A, hA, hcomparison⟩ := exists_affine_coefficient_haar_approximation m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U _ _ μ _ _ C hC hCP frequency hbound c B hB hBP hcoefficients
    p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth D hD hDmass η hη happrox
  obtain ⟨hZ, he⟩ := hcomparison hP hn hd U μ hC hCP frequency hbound c hB hBP hcoefficients
    p hp hm stride hs hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    (fun x => (D x : ℂ)) hD.ofReal hη happrox
  refine ⟨hZ, ?_⟩
  rw [integral_complex_ofReal, hDmass, Complex.ofReal_one] at he
  rw [← selectedResidueDensityMass_complex stride G V hV hZ
    (fun z => D (affineSampleCoefficientTorus U p hm (fun k j => (z (k, j) : ℝ)))),
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at he
  exact he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

theorem exists_affine_coefficient_cover_tilted_family_comparison (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (F : Bool → Type*) [∀ b, Fintype (F b)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : ∀ b, F b → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ b a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency b a j d t : ℝ)| ≤ C)
    (c : ∀ b, F b → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : ∀ b, (∑ a, ‖c b a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (cover : ℕ) (_hcover : 0 < cover) (_hcoverP : (cover : ℝ) ≤ Real.exp P)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (D : CoefficientTorus (K := K) U → ℝ) (_hD : Integrable D μ)
    (_hDmass : (∫ x, D x ∂μ) = 1) (_hD0 : ∀ x, 0 ≤ D x)
    (f : CoefficientTorus (K := K) U → ℂ) (_hf : AEStronglyMeasurable f μ)
    (_hfbound : ∀ x, ‖f x‖ ≤ 1)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ b x,
      ‖(D x : ℂ) * (if b then f x else 1) - coefficientTorusFourierSum U (frequency b) (c b) x‖ ≤ η)
    (_hsmall : 2 * η + ε ≤ 1 / 2),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ∃ hDpos : 0 < selectedResidueDensityMass stride G V
      (fun z => D (affineCoefficientCoverSample U p _hm cover (fun k j => (z (k, j) : ℝ)))),
    |selectedResidueDensityMass stride G V
      (fun z => D (affineCoefficientCoverSample U p _hm cover (fun k j => (z (k, j) : ℝ)))) - 1| ≤ 2 * η + ε ∧
    (1 / 2 ≤ selectedResidueDensityMass stride G V
      (fun z => D (affineCoefficientCoverSample U p _hm cover (fun k j => (z (k, j) : ℝ))))) ∧
    (selectedResidueDensityMass stride G V
      (fun z => D (affineCoefficientCoverSample U p _hm cover (fun k j => (z (k, j) : ℝ)))) ≤ 3 / 2) ∧
    ‖(∑' z, ((selectedResidueDensityPMF stride G V hV hZ
        (fun z => D (affineCoefficientCoverSample U p _hm cover (fun k j => (z (k, j) : ℝ))))
        (fun _z => _hD0 _) hDpos z).toReal : ℂ) *
          f (affineCoefficientCoverSample U p _hm cover (fun k j => (z (k, j) : ℝ)))) -
      (∫ x, (D x : ℂ) * f x ∂μ)‖ ≤ 4 * (2 * η + ε) := by
  obtain ⟨A, hA, hcomparison⟩ := exists_affine_coefficient_cover_haar_approximation m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U _ _ μ _ _ C hC hCP frequency hbound c B hB hBP hcoefficients
    p hp hm cover hcover hcoverP stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    D hD hDmass hD0 f hf hfbound η hη happrox hsmall
  let sample (z : Option K × I → ℤ) := affineCoefficientCoverSample U p hm cover (fun k j => (z (k, j) : ℝ))
  obtain ⟨hZ, he0⟩ := hcomparison hP hn hd U μ hC hCP (frequency false) (hbound false)
    (c false) hB hBP (hcoefficients false) p hp hm cover hcover hcoverP stride hs hS hSP hρ hε hρP hεP hstride
    H hsize hrank hR G hG V hV hwidth (fun x => (D x : ℂ)) hD.ofReal hη
    (fun x => by simpa using happrox false x)
  have hmass : |selectedResidueDensityMass stride G V (fun z => D (sample z)) - 1| ≤ 2 * η + ε := by
    rw [integral_complex_ofReal, hDmass, Complex.ofReal_one] at he0
    rw [← selectedResidueDensityMass_complex stride G V hV hZ (fun z => D (sample z)),
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at he0
    exact he0
  have hlower : 1 / 2 ≤ selectedResidueDensityMass stride G V (fun z => D (sample z)) := by
    have := (abs_le.mp hmass).1
    linarith
  have hupper : selectedResidueDensityMass stride G V (fun z => D (sample z)) ≤ 3 / 2 := by
    have := (abs_le.mp hmass).2
    linarith
  have hDpos : 0 < selectedResidueDensityMass stride G V (fun z => D (sample z)) := by linarith
  refine ⟨hZ, hDpos, hmass, hlower, hupper, ?_⟩
  obtain ⟨hZ', he1⟩ := hcomparison hP hn hd U μ hC hCP (frequency true) (hbound true)
    (c true) hB hBP (hcoefficients true) p hp hm cover hcover hcoverP stride hs hS hSP hρ hε hρP hεP hstride
    H hsize hrank hR G hG V hV hwidth (fun x => (D x : ℂ) * f x)
    (density_mul_integrable μ D hD f hf hfbound) hη
    (fun x => by simpa using happrox true x)
  have he := selectedResidueDensityPMF_error stride G V hV hZ
    (fun z => D (sample z)) (fun z => hD0 _) hDpos (fun z => f (sample z))
    hlower he1 hmass (norm_density_integral_le_one μ D hD hD0 hDmass f hfbound)
  convert he using 1; ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

theorem exists_affine_coefficient_tilted_comparison (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : Bool → F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ b a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency b a j d t : ℝ)| ≤ C)
    (c : Bool → F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : ∀ b, (∑ a, ‖c b a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (D : CoefficientTorus (K := K) U → ℝ) (_hD : Integrable D μ)
    (_hDmass : (∫ x, D x ∂μ) = 1) (_hD0 : ∀ x, 0 ≤ D x)
    (f : CoefficientTorus (K := K) U → ℂ) (_hf : AEStronglyMeasurable f μ)
    (_hfbound : ∀ x, ‖f x‖ ≤ 1)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ b x,
      ‖(D x : ℂ) * (if b then f x else 1) - coefficientTorusFourierSum U (frequency b) (c b) x‖ ≤ η)
    (_hsmall : 2 * η + ε ≤ 1 / 2),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ∃ hDpos : 0 < selectedResidueDensityMass stride G V
      (fun z => D (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ)))),
    |selectedResidueDensityMass stride G V
      (fun z => D (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ)))) - 1| ≤ 2 * η + ε ∧
    (1 / 2 ≤ selectedResidueDensityMass stride G V
      (fun z => D (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ))))) ∧
    (selectedResidueDensityMass stride G V
      (fun z => D (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ)))) ≤ 3 / 2) ∧
    ‖(∑' z, ((selectedResidueDensityPMF stride G V hV hZ
        (fun z => D (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ))))
        (fun _z => _hD0 _) hDpos z).toReal : ℂ) *
          f (affineSampleCoefficientTorus U p _hm (fun k j => (z (k, j) : ℝ)))) -
      (∫ x, (D x : ℂ) * f x ∂μ)‖ ≤ 4 * (2 * η + ε) := by
  obtain ⟨A, hA, hcomparison⟩ := exists_affine_coefficient_haar_approximation m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U _ _ μ _ _ C hC hCP frequency hbound c B hB hBP hcoefficients
    p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    D hD hDmass hD0 f hf hfbound η hη happrox hsmall
  let sample (z : Option K × I → ℤ) := affineSampleCoefficientTorus U p hm (fun k j => (z (k, j) : ℝ))
  obtain ⟨hZ, he0⟩ := hcomparison hP hn hd U μ hC hCP (frequency false) (hbound false)
    (c false) hB hBP (hcoefficients false) p hp hm stride hs hS hSP hρ hε hρP hεP hstride
    H hsize hrank hR G hG V hV hwidth (fun x => (D x : ℂ)) hD.ofReal hη
    (fun x => by simpa using happrox false x)
  have hmass : |selectedResidueDensityMass stride G V (fun z => D (sample z)) - 1| ≤ 2 * η + ε := by
    rw [integral_complex_ofReal, hDmass, Complex.ofReal_one] at he0
    rw [← selectedResidueDensityMass_complex stride G V hV hZ (fun z => D (sample z)),
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at he0
    exact he0
  have hlower : 1 / 2 ≤ selectedResidueDensityMass stride G V (fun z => D (sample z)) := by
    have := (abs_le.mp hmass).1
    linarith
  have hupper : selectedResidueDensityMass stride G V (fun z => D (sample z)) ≤ 3 / 2 := by
    have := (abs_le.mp hmass).2
    linarith
  have hDpos : 0 < selectedResidueDensityMass stride G V (fun z => D (sample z)) := by linarith
  refine ⟨hZ, hDpos, hmass, hlower, hupper, ?_⟩
  obtain ⟨hZ', he1⟩ := hcomparison hP hn hd U μ hC hCP (frequency true) (hbound true)
    (c true) hB hBP (hcoefficients true) p hp hm stride hs hS hSP hρ hε hρP hεP hstride
    H hsize hrank hR G hG V hV hwidth (fun x => (D x : ℂ) * f x)
    (density_mul_integrable μ D hD f hf hfbound) hη
    (fun x => by simpa using happrox true x)
  have he := selectedResidueDensityPMF_error stride G V hV hZ
    (fun z => D (sample z)) (fun z => hD0 _) hDpos (fun z => f (sample z))
    hlower he1 hmass (norm_density_integral_le_one μ D hD hD0 hDmass f hfbound)
  convert he using 1; ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

theorem exists_affine_coefficient_cover_tilted_comparison (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : Bool → F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ b a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency b a j d t : ℝ)| ≤ C)
    (c : Bool → F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : ∀ b, (∑ a, ‖c b a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) (_hq : 0 < q) (_hqP : (q : ℝ) ≤ Real.exp P)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (D : CoefficientTorus (K := K) U → ℝ) (_hD : Integrable D μ)
    (_hDmass : (∫ x, D x ∂μ) = 1) (_hD0 : ∀ x, 0 ≤ D x)
    (f : CoefficientTorus (K := K) U → ℂ) (_hf : AEStronglyMeasurable f μ)
    (_hfbound : ∀ x, ‖f x‖ ≤ 1)
    {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ b x,
      ‖(D x : ℂ) * (if b then f x else 1) - coefficientTorusFourierSum U (frequency b) (c b) x‖ ≤ η)
    (_hsmall : 2 * η + ε ≤ 1 / 2),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ∃ hDpos : 0 < selectedResidueDensityMass stride G V
      (fun z => D (affineCoefficientCoverSample U p _hm q (fun k j => (z (k, j) : ℝ)))),
    |selectedResidueDensityMass stride G V
      (fun z => D (affineCoefficientCoverSample U p _hm q (fun k j => (z (k, j) : ℝ)))) - 1| ≤ 2 * η + ε ∧
    (1 / 2 ≤ selectedResidueDensityMass stride G V
      (fun z => D (affineCoefficientCoverSample U p _hm q (fun k j => (z (k, j) : ℝ))))) ∧
    (selectedResidueDensityMass stride G V
      (fun z => D (affineCoefficientCoverSample U p _hm q (fun k j => (z (k, j) : ℝ)))) ≤ 3 / 2) ∧
    ‖(∑' z, ((selectedResidueDensityPMF stride G V hV hZ
        (fun z => D (affineCoefficientCoverSample U p _hm q (fun k j => (z (k, j) : ℝ))))
        (fun _z => _hD0 _) hDpos z).toReal : ℂ) *
          f (affineCoefficientCoverSample U p _hm q (fun k j => (z (k, j) : ℝ)))) -
      (∫ x, (D x : ℂ) * f x ∂μ)‖ ≤ 4 * (2 * η + ε) := by
  obtain ⟨A₀, _, hcomparison⟩ := exists_affine_coefficient_tilted_comparison m
  obtain ⟨A, hA, hbudget⟩ := exists_integer_cover_threshold A₀
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U _ _ μ _ _ C hC hCP frequency hbound c B hB hBP hcoefficients
    p hp hm q hq hqP stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    D hD hDmass hD0 f hf hfbound η hη happrox hsmall
  have hb := hbudget P hP
  have hR0 : 0 ≤ R := (Real.exp_pos _).le.trans hR
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hscaledR : Real.exp ((P + A₀) ^ A₀) ≤ R / q := by
    apply (le_div_iff₀ hq0).mpr
    calc
      _ ≤ Real.exp P * Real.exp ((P + A₀) ^ A₀) := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hqP (Real.exp_pos ((P + A₀) ^ A₀)).le
      _ ≤ Real.exp ((P + A) ^ A) := hb.2
      _ ≤ R := hR
  have he := hcomparison hP hn hd U μ hC hCP frequency hbound c hB hBP hcoefficients
    (fun j => (q : ℝ)⁻¹ • p j) (fun j => (hp j).smul (q : ℝ)⁻¹)
    (fun j => coefficients_smul_mem (U j) (p j) (hm j) (q : ℝ)⁻¹)
    stride hs hS hSP hρ hε hρP hεP hstride H (fun k => hb.1.trans (hsize k))
    (fun j => (hrank j).div_nat hR0 q hq) hscaledR G hG V hV hwidth
    D hD hDmass hD0 f hf hfbound hη happrox hsmall
  simpa only [affineCoefficientCoverSample_eq_scaled] using he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineCubePositiveComparison
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

theorem exists_affine_cube_approximated_projection (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (_hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (_hL : 0 ≤ L) (_hC : 0 ≤ C) (_hLP : L ≤ Real.exp P) (_hCP : C ≤ Real.exp P)
    (_hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (_hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (_htest : ∀ t v, ‖test t v‖ ≤ 1)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (f g : (Option K × I → ℤ) → ℂ) {η : ℝ} (_hη : 0 ≤ η)
    (_hf : ∀ z ∈ rectangularWeightIndices 0 V 1,
      ‖f z - affineCubeFourierSum frequency p c (fun k j => (z (k, j) : ℝ))‖ ≤ η)
    (_hg : ∀ z ∈ rectangularWeightIndices 0 V 1,
      ‖affineCubeFourierProjection U root difference frequency p c (fun k j => (z (k, j) : ℝ)) - g z‖ ≤ η),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖(∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (layeredSiteWeight Q (fun s => affineSite root difference s) test (fun k j => (z (k, j) : ℝ)) * f z)) -
      (∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
        (layeredSiteWeight Q (fun s => affineSite root difference s) test (fun k j => (z (k, j) : ℝ)) * g z))‖ ≤ 2 * η + ε := by
  obtain ⟨A, hA, hprojection⟩ := exists_affine_cube_fourier_projection m q
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U root difference hlin L C hL hC hLP hCP
    hsite frequency hbound c B hB hBP hcoefficients p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR Q hQ test htest G hG V hV hwidth f g η hη hf hg
  obtain ⟨hZ, hproj⟩ := hprojection hP hn hd U root difference hlin hL hC hLP hCP hsite
    frequency hbound c hB hBP hcoefficients p hp hm stride hs hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR Q hQ test htest G hG V hV hwidth
  refine ⟨hZ, ?_⟩
  exact selectedResidueSmoothPMF_projection_approximation stride G V hV hZ
    (fun z => layeredSiteWeight Q (fun s => affineSite root difference s) test (fun k j => (z (k, j) : ℝ)))
    f (fun z => affineCubeFourierSum frequency p c (fun k j => (z (k, j) : ℝ)))
    (fun z => affineCubeFourierProjection U root difference frequency p c (fun k j => (z (k, j) : ℝ)))
    g hη (fun z _ => layeredSiteWeight_norm_le Q _ test htest _) hf hg hproj

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped Classical

theorem affineCubeModeFactors_iff_bounded {K : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) :
    affineCubeModeFactors U root difference frequency ↔
      ∀ j, ∃ M : (Finset (Fin q) → U j) →ₗ[ℝ] ℝ,
        ∀ p : VectorPolynomial K ℝ (U j), DegreeLE (1 : K → ℕ) (j.val + 1) p →
          coefficientFunctional (fun d a => (frequency j d a : ℝ)) (map (U j).subtype p) =
            M (VectorPolynomial.siteEvaluation (fun s k => ((affineSite root difference s (some k) : ℤ) : ℝ)) p) := by
  constructor
  · exact affineCubeModeFactors_bounded U root difference frequency
  · intro h j
    obtain ⟨M, hM⟩ := h j
    refine ⟨M, ?_⟩
    let L := (coefficientFunctional (fun d a => (frequency j d a : ℝ))).comp (map (U j).subtype)
    have hh := (homogeneous_site_factorization_iff (j.val + 1)
      (fun s k => ((affineSite root difference s (some k) : ℤ) : ℝ)) L M).mpr hM
    change ∀ p, Homogeneous (j.val + 1) p → affineModeLift L p = _ at hh
    have he : (fun s (k : Option K) => k.elim (1 : ℝ)
        (fun k => ((affineSite root difference s (some k) : ℤ) : ℝ))) =
        (fun s => affineSite (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) s) := by
      funext s k
      cases k <;> simp [affineSite, Int.cast_sum]
    simpa only [L, affineModeLift_comp_map, LinearMap.comp_apply, he] using hh

theorem exists_affine_cube_residual {K : Type*} [Fintype K] (m q : ℕ)
    (root : K → ℤ) (difference : Fin q → K → ℤ) {H : ℕ} (hH : 1 ≤ H)
    (hsite : ∀ (s : Finset (Fin q)) k, (affineSite root difference s (some k)).natAbs ≤ H) :
    ∃ (d : Fin m → ℕ)
      (T : ∀ j : Fin m, Matrix (BoundedCoefficientExponent K (j.val + 1)) (Finset (Fin q)) ℤ),
      (∀ j, 0 < d j) ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ)),
        let R := coefficientSiteResidual U (fun s k => affineSite root difference s (some k)) d T
        (∀ x ∈ coefficientIntegerLattice U, R x ∈ coefficientIntegerLattice U) ∧
        ∀ frequency : ∀ j, (K →₀ ℕ) → J j → ℤ,
          (coefficientArrayFunctional U frequency).comp R = 0 ↔
            affineCubeModeFactors U root difference frequency := by
  let site := fun s k => affineSite root difference s (some k)
  have hex (j : Fin m) := exists_integer_site_residual (boundedSiteMatrix (j.val + 1) site)
    (Nat.one_le_pow _ _ hH) (boundedSiteMatrix_height (j.val + 1) site hH hsite)
  choose d T hd hT _hbound using hex
  refine ⟨d, T, hd, ?_⟩
  intro J _ U
  refine ⟨coefficientSiteResidual_preserves_lattice U site d T, ?_⟩
  intro frequency
  rw [coefficientSiteResidual_zero_iff U site d T hd (fun j x => hT j x),
    affineCubeModeFactors_iff_bounded]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators Classical

variable {K : Type*} [Fintype K] {m q : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
  (U : ∀ j, Submodule ℝ (J j → ℝ))
  (R : CoefficientArray (K := K) U →ₗ[ℝ] CoefficientArray (K := K) U)
  (hR : ∀ x ∈ coefficientIntegerLattice U, R x ∈ coefficientIntegerLattice U)
  [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]

theorem coefficientResidual_section_integrable
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (CoefficientTorus (K := K) U)) [IsFiniteMeasure μ]
    (f : CoefficientTorus (K := K) U → W) (hf : Continuous f)
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (x : CoefficientTorus (K := K) U) :
    Integrable (fun y => f (x + linearQuotientEndomorphism (coefficientIntegerLattice U) R hR y)) μ := by
  have hc := linearQuotientEndomorphism_continuous (coefficientIntegerLattice U) R hR
    R.continuous_of_finiteDimensional
  exact Integrable.of_bound (hf.comp (continuous_const.add hc)).aestronglyMeasurable B
    (ae_of_all μ (fun _ => hB _))

theorem coefficientResidualAverage_continuous
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (CoefficientTorus (K := K) U)) [IsFiniteMeasure μ]
    (f : CoefficientTorus (K := K) U → W) (hf : Continuous f)
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    Continuous (linearQuotientAverage (coefficientIntegerLattice U) R hR μ f) := by
  apply continuous_of_dominated
    (fun x => (coefficientResidual_section_integrable U R hR μ f hf hB x).aestronglyMeasurable)
    (fun _ => ae_of_all μ (fun _ => hB _)) (integrable_const B)
  exact ae_of_all μ (fun _ => hf.comp (continuous_id.add continuous_const))

theorem coefficientTorusFourierSum_residualAverage {F : Type*} [Fintype F]
    (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hfactor : ∀ frequency : ∀ j, (K →₀ ℕ) → J j → ℤ,
      (coefficientArrayFunctional U frequency).comp R = 0 ↔ affineCubeModeFactors U root difference frequency)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (x : CoefficientTorus (K := K) U) :
    linearQuotientAverage (coefficientIntegerLattice U) R hR μ (coefficientTorusFourierSum U frequency c) x =
      ∑ a, if affineCubeModeFactors U root difference (frequency a) then
        c a * coefficientTorusCharacter U (frequency a) x else 0 := by
  have hi (a : F) := coefficientResidual_section_integrable U R hR μ
    (coefficientTorusCharacter U (frequency a))
    (quotientLinearCharacter_continuous _ _ _ (coefficientArrayFunctional U (frequency a)).continuous_of_finiteDimensional)
    (fun x => (quotientLinearCharacter_norm _ _ _ x).le) x
  change (∫ y, ∑ a, c a * coefficientTorusCharacter U (frequency a)
    (x + linearQuotientEndomorphism (coefficientIntegerLattice U) R hR y) ∂μ) = _
  rw [integral_finsetSum _ (fun a _ => (hi a).const_mul (c a))]
  simp only [integral_const_mul]
  change (∑ a, c a * linearQuotientAverage (coefficientIntegerLattice U) R hR μ
    (quotientLinearCharacter (coefficientIntegerLattice U) (coefficientArrayFunctional U (frequency a))
      (coefficientArrayFunctional_integral U (frequency a))) x) = _
  simp only [linearQuotientAverage_character, hfactor, mul_ite, mul_zero]
  rfl

theorem affineCubeFourierProjection_eq_residualAverage {I F : Type*} [Fintype F]
    (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hfactor : ∀ frequency : ∀ j, (K →₀ ℕ) → J j → ℤ,
      (coefficientArrayFunctional U frequency).comp R = 0 ↔ affineCubeModeFactors U root difference frequency)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (b : Option K → I → ℝ) :
    affineCubeFourierProjection U root difference frequency p c b =
      linearQuotientAverage (coefficientIntegerLattice U) R hR μ (coefficientTorusFourierSum U frequency c)
        (affineSampleCoefficientTorus U p hm b) := by
  rw [coefficientTorusFourierSum_residualAverage U R hR root difference hfactor]
  simp only [coefficientTorusCharacter_sample U _ p hp hm b, affineCubeFourierProjection]

theorem coefficientTorusFourierProjection_approx_residualAverage {F : Type*} [Fintype F]
    (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hfactor : ∀ frequency : ∀ j, (K →₀ ℕ) → J j → ℤ,
      (coefficientArrayFunctional U frequency).comp R = 0 ↔ affineCubeModeFactors U root difference frequency)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (D : CoefficientTorus (K := K) U → ℝ) {η : ℝ}
    (happrox : ∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η)
    (x : CoefficientTorus (K := K) U)
    (hD : Integrable (fun y => D (x + linearQuotientEndomorphism (coefficientIntegerLattice U) R hR y)) μ) :
    ‖(∑ a, if affineCubeModeFactors U root difference (frequency a) then
        c a * coefficientTorusCharacter U (frequency a) x else 0) -
      ((linearQuotientAverage (coefficientIntegerLattice U) R hR μ D x : ℝ) : ℂ)‖ ≤ η := by
  rw [← coefficientTorusFourierSum_residualAverage U R hR root difference hfactor frequency c μ x]
  have hi : Integrable (fun y => coefficientTorusFourierSum U frequency c
      (x + linearQuotientEndomorphism (coefficientIntegerLattice U) R hR y)) μ := by
    apply integrable_finsetSum
    intro a _
    apply Integrable.const_mul
    exact coefficientResidual_section_integrable U R hR μ (coefficientTorusCharacter U (frequency a))
      (quotientLinearCharacter_continuous _ _ _ (coefficientArrayFunctional U (frequency a)).continuous_of_finiteDimensional)
      (fun x => (quotientLinearCharacter_norm _ _ _ x).le) x
  have he := linearQuotientAverage_approx (coefficientIntegerLattice U) R hR μ
    (coefficientTorusFourierSum U frequency c) (fun x => (D x : ℂ)) happrox x hi hD.ofReal
  simpa only [linearQuotientAverage, integral_complex_ofReal] using he

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators Classical

theorem exists_affine_cube_positive_density {K : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) {H : ℕ} (hH : 1 ≤ H)
    (hsite : ∀ (s : Finset (Fin q)) k, (affineSite root difference s (some k)).natAbs ≤ H)
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (D : CoefficientTorus (K := K) U → ℝ) (hD : Continuous D) {B : ℝ}
    (hcap : ∀ x, D x ∈ Set.Icc (0 : ℝ) B) (hmass : (∫ x, D x ∂μ) = 1) :
    ∃ g : CoefficientTorus (K := K) U → ℝ,
      Continuous g ∧ (∀ x, g x ∈ Set.Icc (0 : ℝ) B) ∧ Integrable g μ ∧ (∫ x, g x ∂μ) = 1 ∧
      ∀ {F : Type*} [Fintype F] (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
        {η : ℝ}, (∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η) →
        ∀ x, ‖(∑ a, if affineCubeModeFactors U root difference (frequency a) then
          c a * coefficientTorusCharacter U (frequency a) x else 0) - (g x : ℂ)‖ ≤ η := by
  obtain ⟨d, T, _, hR⟩ := exists_affine_cube_residual m q root difference hH hsite
  obtain ⟨hlattice, hfactor⟩ := hR U
  let R := coefficientSiteResidual U (fun s k => affineSite root difference s (some k)) d T
  let g := linearQuotientAverage (coefficientIntegerLattice U) R hlattice μ D
  have hRm := (linearQuotientEndomorphism_continuous (coefficientIntegerLattice U) R hlattice
    R.continuous_of_finiteDimensional).measurable
  have hb (x) : ‖D x‖ ≤ B := by rw [Real.norm_of_nonneg (hcap x).1]; exact (hcap x).2
  have hi : Integrable D μ := Integrable.of_bound hD.aestronglyMeasurable B (ae_of_all μ hb)
  have hp := linearQuotientAverage_probability (coefficientIntegerLattice U) R hlattice μ hRm D
    hD.measurable hi (fun x => (hcap x).1) hmass
  refine ⟨g, ?_, ?_, hp.2.1, hp.2.2, ?_⟩
  · exact coefficientResidualAverage_continuous U R hlattice μ D hD hb
  · intro x
    refine ⟨hp.1 x, ?_⟩
    have h := linearQuotientAverage_bound (coefficientIntegerLattice U) R hlattice μ D hb x
    rwa [Real.norm_of_nonneg (hp.1 x)] at h
  · intro F _ frequency c η happrox x
    exact coefficientTorusFourierProjection_approx_residualAverage U R hlattice root difference hfactor
      frequency c μ D happrox x (coefficientResidual_section_integrable U R hlattice μ D hD hb x)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory VectorPolynomial
open scoped BigOperators Classical

theorem exists_affine_cube_positive_comparison (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (_hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (_hL : 0 ≤ L) (_hC : 0 ≤ C) (_hLP : L ≤ Real.exp P) (_hCP : C ≤ Real.exp P)
    (_hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ C)
    (c : F → ℂ) {B : ℝ} (_hB : 0 ≤ B) (_hBP : B ≤ Real.exp P)
    (_hcoefficients : (∑ a, ‖c a‖) ≤ B)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (_hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (_htest : ∀ t v, ‖test t v‖ ≤ 1)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (D : CoefficientTorus (K := K) U → ℝ) (_hD : Continuous D) {B₀ η : ℝ}
    (_hcap : ∀ x, D x ∈ Set.Icc (0 : ℝ) B₀) (_hmass : (∫ x, D x ∂μ) = 1) (_hη : 0 ≤ η)
    (_happrox : ∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η),
    ∃ g : CoefficientTorus (K := K) U → ℝ,
      Continuous g ∧ (∀ x, g x ∈ Set.Icc (0 : ℝ) B₀) ∧ Integrable g μ ∧ (∫ x, g x ∂μ) = 1 ∧
      ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
        ‖(∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
            (layeredSiteWeight Q (fun s => affineSite root difference s) test (fun k j => (z (k, j) : ℝ)) *
              (D (affineSampleCoefficientTorus U p hm (fun k j => (z (k, j) : ℝ))) : ℂ))) -
          (∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
            (layeredSiteWeight Q (fun s => affineSite root difference s) test (fun k j => (z (k, j) : ℝ)) *
              (g (affineSampleCoefficientTorus U p hm (fun k j => (z (k, j) : ℝ))) : ℂ)))‖ ≤ 2 * η + ε := by
  obtain ⟨A, hA, hprojection⟩ := exists_affine_cube_approximated_projection m q
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hn hd U root difference hlin L C hL hC hLP hCP hsite
    frequency hbound c B hB hBP hcoefficients p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR Q hQ test htest G hG V hV hwidth _ _ μ _ _ D hD B₀ η hcap hmass hη happrox
  let H₀ := max 1 (Finset.univ.sup (fun sk : Finset (Fin q) × K =>
    (affineSite root difference sk.1 (some sk.2)).natAbs))
  have hH₀ : 1 ≤ H₀ := le_max_left _ _
  have hsite₀ (s : Finset (Fin q)) (k : K) : (affineSite root difference s (some k)).natAbs ≤ H₀ :=
    (Finset.le_sup (f := fun sk : Finset (Fin q) × K =>
      (affineSite root difference sk.1 (some sk.2)).natAbs) (Finset.mem_univ (s, k))).trans (le_max_right _ _)
  obtain ⟨g, hgm, hgc, hgi, hgmass, hg⟩ :=
    exists_affine_cube_positive_density U root difference hH₀ hsite₀ μ D hD hcap hmass
  refine ⟨g, hgm, hgc, hgi, hgmass, ?_⟩
  apply hprojection hP hn hd U root difference hlin hL hC hLP hCP hsite frequency hbound c
    hB hBP hcoefficients p hp hm stride hs hS hSP hρ hε hρP hεP hstride H hsize hrank hR
    Q hQ test htest G hG V hV hwidth
    (fun z => (D (affineSampleCoefficientTorus U p hm (fun k j => (z (k, j) : ℝ))) : ℂ))
    (fun z => (g (affineSampleCoefficientTorus U p hm (fun k j => (z (k, j) : ℝ))) : ℂ)) hη
  · intro z _
    have h := happrox (affineSampleCoefficientTorus U p hm (fun k j => (z (k, j) : ℝ)))
    simpa only [coefficientTorusFourierSum, coefficientTorusCharacter_sample U _ p hp hm,
      affineCubeFourierSum, norm_sub_rev] using h
  · intro z _
    have h := hg frequency c happrox (affineSampleCoefficientTorus U p hm (fun k j => (z (k, j) : ℝ)))
    simpa only [coefficientTorusCharacter_sample U _ p hp hm, affineCubeFourierProjection] using h

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.MaskedIntegerPeriodization
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators NNReal

variable {D : Type*} [Fintype D]

noncomputable def maskedIntegerPeriodization (q : ℕ) (mask : (D → ZMod q) → ℝ)
    (H : (D → ℝ) → ℝ) (x : D → ℝ) : ℝ :=
  ∑' n : D → ℤ, mask (fun i => (n i : ZMod q)) * H (fun i => x i + (n i : ℝ))

omit [Fintype D] in
private theorem masked_shift_nonzero (q : ℕ) (mask : (D → ZMod q) → ℝ)
    (H : (D → ℝ) → ℝ) (x : D → ℝ) (n : D → ℤ)
    (h : mask (fun i => (n i : ZMod q)) * H (fun i => x i + (n i : ℝ)) ≠ 0) :
    H (fun i => x i + (n i : ℝ)) ≠ 0 := (mul_ne_zero_iff.mp h).2

theorem maskedIntegerPeriodization_lipschitz (q : ℕ) (mask : (D → ZMod q) → ℝ)
    (hmask : ∀ r, mask r ∈ Set.Icc (0 : ℝ) 1)
    (H : (D → ℝ) → ℝ) {L : ℝ≥0} (hH : LipschitzWith L H)
    (h0 : ∀ x, 0 ≤ H x) (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1/2) :
    LipschitzWith L (maskedIntegerPeriodization q mask H) := by
  apply separated_tsum_lipschitz
  · intro n
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hH.dist_le_mul (x + fun i => (n i : ℝ)) (y + fun i => (n i : ℝ))
    rw [dist_add_right] at h
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (hmask _).1]
    calc
      _ ≤ 1 * |H (fun i => x i + (n i : ℝ)) - H (fun i => y i + (n i : ℝ))| :=
        mul_le_mul_of_nonneg_right (hmask _).2 (abs_nonneg _)
      _ ≤ L * dist x y := by simpa only [one_mul, Real.dist_eq, Pi.add_def] using h
  · intro n x
    exact mul_nonneg (hmask _).1 (h0 _)
  · intro x n k hn hk
    exact integer_shifts_small_box_injective x n k
      (hs _ (masked_shift_nonzero q mask H x n hn))
      (hs _ (masked_shift_nonzero q mask H x k hk))

omit [Fintype D] in
theorem maskedIntegerPeriodization_local (q : ℕ) (mask : (D → ZMod q) → ℝ)
    (H : (D → ℝ) → ℝ) (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1/2)
    (x : D → ℝ) (hx : ∀ i, |x i| < 1/2) (k : D → ℤ) :
    maskedIntegerPeriodization q mask H (fun i => x i + (k i : ℝ)) =
      mask (fun i => (-k i : ZMod q)) * H x := by
  unfold maskedIntegerPeriodization
  rw [tsum_eq_single (-k)]
  · simp
  · intro n hn
    by_contra hnonzero
    have hH := masked_shift_nonzero q mask H (fun i => x i + (k i : ℝ)) n hnonzero
    have he := integer_shifts_small_box_injective (fun i => x i + (k i : ℝ)) n (-k)
      (hs _ hH) (by simpa using hx)
    exact hn he

omit [Fintype D] in
theorem maskedIntegerPeriodization_range (q : ℕ) (mask : (D → ZMod q) → ℝ)
    (hmask : ∀ r, mask r ∈ Set.Icc (0 : ℝ) 1)
    (H : (D → ℝ) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hH : ∀ x, H x ∈ Set.Icc (0 : ℝ) B)
    (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1/2) (x : D → ℝ) :
    maskedIntegerPeriodization q mask H x ∈ Set.Icc (0 : ℝ) B := by
  refine ⟨tsum_nonneg (fun n => mul_nonneg (hmask _).1 (hH _).1), ?_⟩
  by_cases hx : ∃ n : D → ℤ, H (fun i => x i + (n i : ℝ)) ≠ 0
  · obtain ⟨n, hn⟩ := hx
    unfold maskedIntegerPeriodization
    rw [tsum_eq_single n]
    · exact (mul_le_of_le_one_left (hH _).1 (hmask _).2).trans (hH _).2
    · intro k hk
      have hz : H (fun i => x i + (k i : ℝ)) = 0 := by
        by_contra hh
        exact hk (integer_shifts_small_box_injective x k n (hs _ hh) (hs _ hn))
      rw [hz, mul_zero]
  · have hz : ∀ n : D → ℤ, H (fun i => x i + (n i : ℝ)) = 0 := by simpa using hx
    simpa only [maskedIntegerPeriodization, hz, mul_zero, tsum_zero] using hB

omit [Fintype D] in
theorem maskedIntegerPeriodization_periodic (q : ℕ) (mask : (D → ZMod q) → ℝ)
    (H : (D → ℝ) → ℝ) (x : D → ℝ) (k : D → ℤ) :
    maskedIntegerPeriodization q mask H (fun i => x i + q * (k i : ℝ)) =
      maskedIntegerPeriodization q mask H x := by
  unfold maskedIntegerPeriodization
  let v : D → ℤ := fun i => q * k i
  have h := (Equiv.addRight v).tsum_eq (fun n : D → ℤ =>
    mask (fun i => (n i : ZMod q)) * H (fun i => x i + (n i : ℝ)))
  convert h using 1
  apply tsum_congr
  intro n
  congr 1
  · congr 1
    funext i
    simp [v]
  · congr 1
    funext i
    simp [v]
    ring

noncomputable def maskedIntegerTorusKernel (q : ℕ) (mask : (D → ZMod q) → ℝ)
    (H : (D → ℝ) → ℝ) : (D → UnitAddCircle) → ℝ :=
  realPeriodicTorusLift (fun x => maskedIntegerPeriodization q mask H (fun i => q * x i))

omit [Fintype D] in
private theorem maskedIntegerPeriodization_rescale_periodic (q : ℕ)
    (mask : (D → ZMod q) → ℝ) (H : (D → ℝ) → ℝ)
    (x : D → ℝ) (k : D → ℤ) :
    maskedIntegerPeriodization q mask H (fun i => q * (x i + (k i : ℝ))) =
      maskedIntegerPeriodization q mask H (fun i => q * x i) := by
  simp_rw [mul_add]
  exact maskedIntegerPeriodization_periodic q mask H _ k

omit [Fintype D] in
theorem maskedIntegerTorusKernel_coe (q : ℕ) (mask : (D → ZMod q) → ℝ)
    (H : (D → ℝ) → ℝ) (x : D → ℝ) :
    maskedIntegerTorusKernel q mask H (fun i => (x i : UnitAddCircle)) =
      maskedIntegerPeriodization q mask H (fun i => q * x i) :=
  realPeriodicTorusLift_coe _ (maskedIntegerPeriodization_rescale_periodic q mask H) x

theorem maskedIntegerTorusKernel_lipschitz (q : ℕ) (mask : (D → ZMod q) → ℝ)
    (hmask : ∀ r, mask r ∈ Set.Icc (0 : ℝ) 1)
    (H : (D → ℝ) → ℝ) {L : ℝ≥0} (hH : LipschitzWith L H)
    (h0 : ∀ x, 0 ≤ H x) (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1/2) :
    LipschitzWith ((q : ℝ≥0) * L) (maskedIntegerTorusKernel q mask H) := by
  apply realPeriodicTorusLift_lipschitz _ _ (maskedIntegerPeriodization_rescale_periodic q mask H)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (maskedIntegerPeriodization_lipschitz q mask hmask H hH h0 hs).dist_le_mul
    ((q : ℝ) • x) ((q : ℝ) • y)
  rw [dist_smul₀] at h
  simpa only [Pi.smul_def, smul_eq_mul, Real.norm_natCast, NNReal.coe_mul,
    NNReal.coe_natCast, mul_assoc, mul_left_comm] using h

omit [Fintype D] in
theorem maskedIntegerTorusKernel_range (q : ℕ) (mask : (D → ZMod q) → ℝ)
    (hmask : ∀ r, mask r ∈ Set.Icc (0 : ℝ) 1)
    (H : (D → ℝ) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hH : ∀ x, H x ∈ Set.Icc (0 : ℝ) B)
    (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1/2) (x : D → UnitAddCircle) :
    maskedIntegerTorusKernel q mask H x ∈ Set.Icc (0 : ℝ) B :=
  realPeriodicTorusLift_range _ (fun y =>
    maskedIntegerPeriodization_range q mask hmask H hB hH hs (fun i => q * y i)) x

omit [Fintype D] in
theorem maskedIntegerPeriodization_le (q : ℕ) (mask : (D → ZMod q) → ℝ)
    (hmask : ∀ r, mask r ≤ 1) (H : (D → ℝ) → ℝ)
    (h0 : ∀ x, 0 ≤ H x) (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1/2)
    (x : D → ℝ) :
    maskedIntegerPeriodization q mask H x ≤ positiveIntegerPeriodization H x := by
  by_cases hx : ∃ n : D → ℤ, H (fun i => x i + (n i : ℝ)) ≠ 0
  · obtain ⟨n, hn⟩ := hx
    have hz (k : D → ℤ) (hk : k ≠ n) : H (fun i => x i + (k i : ℝ)) = 0 := by
      by_contra hh
      exact hk (integer_shifts_small_box_injective x k n (hs _ hh) (hs _ hn))
    unfold maskedIntegerPeriodization positiveIntegerPeriodization
    rw [tsum_eq_single n (fun k hk => by rw [hz k hk, mul_zero]), tsum_eq_single n hz]
    exact mul_le_of_le_one_left (h0 _) (hmask _)
  · have hz : ∀ n : D → ℤ, H (fun i => x i + (n i : ℝ)) = 0 := by simpa using hx
    simp only [maskedIntegerPeriodization, positiveIntegerPeriodization, hz, mul_zero, tsum_zero, le_refl]

omit [Fintype D] in
theorem maskedIntegerTorusKernel_one (q : ℕ) (H : (D → ℝ) → ℝ)
    (z : D → UnitAddCircle) :
    maskedIntegerTorusKernel q (fun _ => 1) H z = smallBoxTorusKernel H (q • z) := by
  let x : D → ℝ := fun i => centeredCircleLift (z i)
  have hx : (fun i => (x i : UnitAddCircle)) = z := funext (fun i => coe_centeredCircleLift _)
  have hqx : (fun i => (((q : ℝ) * x i : ℝ) : UnitAddCircle)) = q • z := by
    funext i
    simp only [← nsmul_eq_mul, AddCircle.coe_nsmul, x, coe_centeredCircleLift, Pi.smul_apply]
  rw [← hx, maskedIntegerTorusKernel_coe, hx, ← hqx]
  rw [smallBoxTorusKernel, realPeriodicTorusLift_coe _ (positiveIntegerPeriodization_periodic H)]
  simp only [maskedIntegerPeriodization, positiveIntegerPeriodization, one_mul]

omit [Fintype D] in
theorem maskedIntegerTorusKernel_le (q : ℕ) (mask : (D → ZMod q) → ℝ)
    (hmask : ∀ r, mask r ≤ 1) (H : (D → ℝ) → ℝ)
    (h0 : ∀ x, 0 ≤ H x) (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1/2)
    (z : D → UnitAddCircle) :
    maskedIntegerTorusKernel q mask H z ≤ smallBoxTorusKernel H (q • z) := by
  let x : D → ℝ := fun i => centeredCircleLift (z i)
  have hx : (fun i => (x i : UnitAddCircle)) = z := funext (fun i => coe_centeredCircleLift _)
  have hqx : (fun i => (((q : ℝ) * x i : ℝ) : UnitAddCircle)) = q • z := by
    funext i
    simp only [← nsmul_eq_mul, AddCircle.coe_nsmul, x, coe_centeredCircleLift, Pi.smul_apply]
  rw [← hx, maskedIntegerTorusKernel_coe, hx, ← hqx]
  rw [smallBoxTorusKernel, realPeriodicTorusLift_coe _ (positiveIntegerPeriodization_periodic H)]
  exact maskedIntegerPeriodization_le q mask hmask H h0 hs _

omit [Fintype D] in
theorem maskedIntegerTorusKernel_local (q : ℕ) (hq : 0 < q)
    (mask : (D → ZMod q) → ℝ) (H : (D → ℝ) → ℝ)
    (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1/2)
    (x : D → ℝ) (hx : ∀ i, |x i| < 1/2) (k : D → ℤ) :
    maskedIntegerTorusKernel q mask H
      (fun i => (((x i + (k i : ℝ)) / q : ℝ) : UnitAddCircle)) =
      mask (fun i => (-k i : ZMod q)) * H x := by
  rw [maskedIntegerTorusKernel_coe]
  have he : (fun i => (q : ℝ) * ((x i + (k i : ℝ)) / q)) =
      (fun i => x i + (k i : ℝ)) := by
    funext i
    field_simp
  rw [he]
  exact maskedIntegerPeriodization_local q mask H hs x hx k

theorem exists_masked_integer_fourier_approximation
    (q : ℕ) (mask : (D → ZMod q) → ℝ)
    (hmask : ∀ r, mask r ∈ Set.Icc (0 : ℝ) 1)
    (H : (D → ℝ) → ℝ) (L B : ℝ≥0) (hH : LipschitzWith L H)
    (hB : ∀ x, H x ∈ Set.Icc (0 : ℝ) B)
    (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1/2)
    {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P)
    (hD : (Fintype.card D : ℝ) ≤ P)
    (hLP : (q : ℝ) * L ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → D → ℤ) (c : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ a i, |(frequency a i : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4)) ∧
      (∑ a, ‖c a‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) * B ∧
      ∀ x : D → UnitAddCircle,
        ‖(maskedIntegerTorusKernel q mask H x : ℂ) -
          ∑ a, c a * ∏ i, CircleFourier.character (frequency a i • x i)‖ ≤ δ := by
  have hl : LipschitzWith ((q : ℝ≥0) * L)
      (fun x => (maskedIntegerTorusKernel q mask H x : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Complex.isometry_ofReal.dist_eq]
    exact (maskedIntegerTorusKernel_lipschitz q mask hmask H hH (fun x => (hB x).1) hs).dist_le_mul x y
  have hb (x : D → UnitAddCircle) : ‖(maskedIntegerTorusKernel q mask H x : ℂ)‖ ≤ B := by
    obtain ⟨h0, hcap⟩ := maskedIntegerTorusKernel_range q mask hmask H B.coe_nonneg hB hs x
    simpa only [Complex.norm_real, Real.norm_of_nonneg h0] using hcap
  exact exists_ambient_torus_fourier_approximation _ _ B hl hb hδ hP hD
    (by simpa only [NNReal.coe_mul, NNReal.coe_natCast] using hLP) hδP

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CoefficientAmbientBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem coefficientSlot_card_le {K : Type*} [Fintype K] (m : ℕ) :
    Fintype.card (CoefficientSlot K m) ≤ m * (m + 1) * (Fintype.card K + 1) ^ m := by
  simp only [CoefficientSlot, Fintype.card_sigma]
  calc
    _ ≤ ∑ _j : Fin m, (m + 1) * (Fintype.card K + 1) ^ m := by
      apply Finset.sum_le_sum
      intro j _
      apply (boundedCoefficientExponent_card_le (j.val + 1)).trans
      apply Nat.mul_le_mul (by omega)
      exact Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt j.isLt)
    _ = _ := by simp; ring

theorem exists_coefficient_tensor_mass_budget (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K : Type*} [Fintype K] {P B : ℝ},
      0 ≤ P → (Fintype.card K : ℝ) ≤ P → 0 ≤ B → B ≤ Real.exp P →
      B ^ Fintype.card (CoefficientSlot K m) ≤ Real.exp ((P + A) ^ A) := by
  open Polynomial in
    obtain ⟨A, hA, hb⟩ := exists_natPolynomial_eval_budget (C (m * (m + 1)) * (X + 1) ^ m * X)
  refine ⟨A, hA, ?_⟩
  intro K _ P B hP hK hB hBP
  have hc : (Fintype.card (CoefficientSlot K m) : ℝ) ≤
      (m : ℝ) * ((m : ℝ) + 1) * (P + 1) ^ m := by
    have h : (Fintype.card (CoefficientSlot K m) : ℝ) ≤
        (m : ℝ) * ((m : ℝ) + 1) * ((Fintype.card K : ℝ) + 1) ^ m := by
      exact_mod_cast coefficientSlot_card_le (K := K) m
    apply h.trans
    gcongr
  have he : (m : ℝ) * ((m : ℝ) + 1) * (P + 1) ^ m * P ≤ (P + A) ^ A := by
    simpa [Polynomial.eval₂_pow] using hb P hP
  calc
    _ ≤ (Real.exp P) ^ Fintype.card (CoefficientSlot K m) := pow_le_pow_left₀ hB hBP _
    _ = Real.exp ((Fintype.card (CoefficientSlot K m) : ℝ) * P) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp ((P + A) ^ A) := Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hc hP).trans he)

theorem finiteTensorCoefficientMass_le {D : Type*} [Fintype D] [DecidableEq D]
    {F : D → Type*} [∀ d, Fintype (F d)] (c : ∀ d, F d → ℂ) {B : ℝ}
    (hc : ∀ d, (∑ a, ‖c d a‖) ≤ B) :
    (∑ a : ∀ d, F d, ‖∏ d, c d (a d)‖) ≤ B ^ Fintype.card D := by
  rw [finiteTensorCoefficientMass]
  exact (Finset.prod_le_prod₀ (fun d _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    (fun d _ => hc d)).trans_eq (by simp)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem coefficientAmbientIndex_card_le {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {d : ℕ}
    (hd : ∀ j, Fintype.card (J j) ≤ d) :
    Fintype.card (CoefficientAmbientIndex K J) ≤
      m * (m + 1) * (Fintype.card K + 1)^m * d := by
  calc
    _ = ∑ s : CoefficientSlot K m, Fintype.card (J s.1) := Fintype.card_sigma
    _ ≤ ∑ _s : CoefficientSlot K m, d := Finset.sum_le_sum (fun s _ => hd s.1)
    _ = Fintype.card (CoefficientSlot K m) * d := by simp
    _ ≤ _ := Nat.mul_le_mul_right d (coefficientSlot_card_le (K := K) m)

theorem coefficientAmbientIndex_card_le_real {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {P : ℝ} (hP : 0 ≤ P)
    (hK : (Fintype.card K : ℝ) ≤ P) (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P) :
    (Fintype.card (CoefficientAmbientIndex K J) : ℝ) ≤
      (m : ℝ) * (m + 1) * (P + 1)^m * P := by
  have hs : (Fintype.card (CoefficientSlot K m) : ℝ) ≤ (m : ℝ) * (m + 1) * (P + 1)^m := by
    have h := Nat.cast_le (α := ℝ).mpr (coefficientSlot_card_le (K := K) m)
    push_cast at h
    exact h.trans (by gcongr)
  calc
    _ = ∑ s : CoefficientSlot K m, (Fintype.card (J s.1) : ℝ) := by
      rw [Fintype.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _s : CoefficientSlot K m, P := Finset.sum_le_sum (fun s _ => hJ s.1)
    _ = (Fintype.card (CoefficientSlot K m) : ℝ) * P := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hP

noncomputable def coefficientAmbientInputPolynomial (m : ℕ) : Polynomial ℕ :=
  Polynomial.C (m * (m + 1)) * (Polynomial.X + 1)^m * (Polynomial.X + 1) + Polynomial.X + 1

theorem coefficient_ambient_input_exp_bounds {m : ℕ} {K : Type*} [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {P A L Q : ℝ}
    (hP : 0 ≤ P) (hK : (Fintype.card K : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ Real.exp P) (hL : 0 ≤ L) (hLP : L ≤ Real.exp P)
    (hbudget : (m : ℝ) * (m + 1) * (P + 1)^m * (P + 1) + P + 1 ≤ Q) :
    P ≤ Q ∧ (Fintype.card (CoefficientAmbientIndex K J) : ℝ) ≤ Q ∧
      A^Fintype.card (CoefficientSlot K m) ≤ Real.exp Q ∧
      (Fintype.card (CoefficientSlot K m) : ℝ) * L * A^Fintype.card (CoefficientSlot K m) ≤
        Real.exp Q := by
  let T := (m : ℝ) * (m + 1) * (P + 1)^m
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hpoly' : T * (P + 1) + P + 1 ≤ Q := hbudget
  have hN : (Fintype.card (CoefficientSlot K m) : ℝ) ≤ T := by
    have h := Nat.cast_le (α := ℝ).mpr (coefficientSlot_card_le (K := K) m)
    push_cast at h
    exact h.trans (by dsimp [T]; gcongr)
  have hNP : (Fintype.card (CoefficientSlot K m) : ℝ) * P ≤ T * P :=
    mul_le_mul_of_nonneg_right hN hP
  have hcap : A^Fintype.card (CoefficientSlot K m) ≤
      Real.exp ((Fintype.card (CoefficientSlot K m) : ℝ) * P) := by
    simpa only [Real.exp_nat_mul] using pow_le_pow_left₀ hA hAP (Fintype.card (CoefficientSlot K m))
  have hNexp : (Fintype.card (CoefficientSlot K m) : ℝ) ≤ Real.exp T :=
    hN.trans (by linarith [Real.add_one_le_exp T])
  refine ⟨(by nlinarith), ?_, ?_, ?_⟩
  · exact (coefficientAmbientIndex_card_le_real hP hK hJ).trans (by dsimp [T] at hpoly'; nlinarith)
  · exact hcap.trans (Real.exp_le_exp.mpr (by nlinarith))
  · calc
      _ ≤ Real.exp T * Real.exp P * Real.exp ((Fintype.card (CoefficientSlot K m) : ℝ) * P) := by gcongr
      _ = Real.exp (T + P + (Fintype.card (CoefficientSlot K m) : ℝ) * P) := by
        rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem exists_coefficient_ambient_input_budget (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {K : Type*} [Fintype K] {J : Fin m → Type*} [∀ j, Fintype (J j)]
      {P A L : ℝ}, 0 ≤ P → (Fintype.card K : ℝ) ≤ P →
      (∀ j, (Fintype.card (J j) : ℝ) ≤ P) →
      0 ≤ A → A ≤ Real.exp P → 0 ≤ L → L ≤ Real.exp P →
      P ≤ (P + a)^a ∧
      (Fintype.card (CoefficientAmbientIndex K J) : ℝ) ≤ (P + a)^a ∧
      A^Fintype.card (CoefficientSlot K m) ≤ Real.exp ((P + a)^a) ∧
      (Fintype.card (CoefficientSlot K m) : ℝ) * L * A^Fintype.card (CoefficientSlot K m) ≤
        Real.exp ((P + a)^a) := by
  obtain ⟨a, ha, hpoly⟩ := exists_natPolynomial_eval_budget (coefficientAmbientInputPolynomial m)
  refine ⟨a, ha, ?_⟩
  intro K _ J _ P A L hP hK hJ hA hAP hL hLP
  apply coefficient_ambient_input_exp_bounds hP hK hJ hA hAP hL hLP
  simpa [coefficientAmbientInputPolynomial, Polynomial.eval₂_pow] using hpoly P hP

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CoefficientCoverKernel
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {K : Type*} {m : ℕ} {J : Fin m → Type*}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

noncomputable def coefficientAmbientHom :
    CoefficientTorus (K := K) U →+ (CoefficientAmbientIndex K J → UnitAddCircle) where
  toFun := coefficientAmbientTorus U
  map_zero' := by
    funext t
    simp [coefficientAmbientTorus]
  map_add' x y := by
    funext t
    simp [coefficientAmbientTorus, map_add]

theorem coefficientAmbientTorus_injective :
    Function.Injective (coefficientAmbientTorus (K := K) U) := by
  intro x y h
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) y
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  intro s i
  have he : ((a s).val i : UnitAddCircle) = ((b s).val i : UnitAddCircle) := congrFun h ⟨s, i⟩
  have hz : (((a s).val i - (b s).val i : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, he, sub_self]
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  exact ⟨z, by simpa using hz.symm⟩

variable [Fintype K] [∀ j, Fintype (J j)]

theorem coefficientCoverKernel_finite (d : ℕ) (hd : 0 < d) :
    Finite (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d).ker := by
  let T := {z : UnitAddCircle // d • z = 0}
  let : Fintype T := (AddCircle.finite_torsion (1 : ℝ) hd).fintype
  let f : (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d).ker →
      CoefficientAmbientIndex K J → T := fun x i =>
    ⟨coefficientAmbientHom U x.val i, by
      change (d • coefficientAmbientHom U x.val) i = 0
      rw [← map_nsmul]
      have hx : d • x.val = 0 := x.property
      rw [hx, map_zero]
      rfl⟩
  apply Finite.of_injective f
  intro x y hxy
  apply Subtype.ext
  apply coefficientAmbientTorus_injective U
  funext i
  exact congrArg Subtype.val (congrFun hxy i)

@[instance_reducible]
noncomputable def coefficientCoverKernelFintype (d : ℕ) (hd : 0 < d) :
    Fintype (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d).ker := by
  let : Finite (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d).ker :=
    coefficientCoverKernel_finite U d hd
  exact Fintype.ofFinite _

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedJointAmbientDensity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped BigOperators NNReal

variable {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (c w : ∀ j : Fin m, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
variable (f : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → ℝ → ℝ)

theorem coefficientJointAmbientKernel_periodization
    (x : CoefficientAmbientIndex K J → UnitAddCircle) :
    smallBoxTorusKernel (coefficientJointAmbientKernel U b o c w f) x =
      coefficientAmbientDensity U b o c w f x := by
  exact smallBoxTorusKernel_sigmaProductKernel
    (fun s : CoefficientSlot K m => canonicalAmbientKernel (euclideanSubspace (U s.1))
      (b s.1) (o s.1) (fun i => c s.1 i s.2) (fun i => w s.1 i s.2)
      (fun i => f s.1 i s.2))
    (fun s => canonicalAmbientKernel_support _ _ _ _ _ _) x

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (p : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)

theorem coefficientJointAmbientKernel_canonical
    (hf : ∀ j i d (k : ℤ), f j i d ((k : ℝ) / basisAxisScale (b j) i) =
      basisAxisScale (b j) i * (p j i d k).toReal)
    (hs : ∀ j d x, mixedCoefficientDensity (fun i => c j i d) (fun i => w j i d)
      (fun i => p j i d) x ≠ 0 → ∀ a,
        |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) x) a| ≤ 1/4)
    (x : CoefficientTorus (K := K) U) :
    smallBoxTorusKernel (coefficientJointAmbientKernel U b o c w f)
      (coefficientAmbientTorus U x) = canonicalCoefficientDensity U b hb o c w p x := by
  rw [coefficientJointAmbientKernel_periodization]
  exact coefficientAmbientDensity_eq U b hb o c w f p hf hs x

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

theorem allocatedCoefficientJointAmbientKernel_density
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (x : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :
    smallBoxTorusKernel (allocatedCoefficientJointAmbientKernel B U b S o)
      (coefficientAmbientTorus U x) = allocatedCoefficientDensity B U b hb o hR hσ S x := by
  change smallBoxTorusKernel (coefficientJointAmbientKernel U b o _ _ _)
    (coefficientAmbientTorus U x) = _
  rw [coefficientJointAmbientKernel_periodization]
  exact allocatedCoefficientAmbientDensity_eq B U b hb o S hR hσ hσ1 C hC hchart hsmall x

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CanonicalCoverLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

theorem coefficientCover_measurePreserving {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (q : ℕ) (hq : 0 < q) :
    MeasurePreserving (quotientIntegerCover (coefficientIntegerLattice U) q) μ μ := by
  have : μ.IsAddHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsAddLeftInvariant := inferInstance
      toIsOpenPosMeasure := isOpenPosMeasure_of_addLeftInvariant_of_compact
        (μ := μ) Set.univ isCompact_univ (by simp) }
  exact AddMonoidHom.measurePreserving
    (quotientIntegerCover_continuous (coefficientIntegerLattice U) q)
    (quotientIntegerCover_surjective (coefficientIntegerLattice U) q hq) rfl

theorem coefficientCover_integrable {K E : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [NormedAddCommGroup E]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (q : ℕ) (hq : 0 < q) (f : CoefficientTorus (K := K) U → E) (hf : Integrable f μ) :
    Integrable (fun x => f (quotientIntegerCover (coefficientIntegerLattice U) q x)) μ :=
  (coefficientCover_measurePreserving U μ q hq).integrable_comp_of_integrable hf

theorem coefficientCover_integral {K E : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (q : ℕ) (hq : 0 < q) (f : CoefficientTorus (K := K) U → E)
    (hf : AEStronglyMeasurable f μ) :
    (∫ x, f (quotientIntegerCover (coefficientIntegerLattice U) q x) ∂μ) = ∫ x, f x ∂μ := by
  have hp := coefficientCover_measurePreserving U μ q hq
  have hf' : AEStronglyMeasurable f (Measure.map (quotientIntegerCover (coefficientIntegerLattice U) q) μ) := by
    rwa [hp.map_eq]
  simpa only [hp.map_eq] using (integral_map hp.measurable.aemeasurable hf').symm

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open MeasureTheory

instance subspaceArrayIntegerLattice_closed {I D : Type*} (U : Submodule ℝ (D → ℝ)) :
    IsClosed (subspaceArrayIntegerLattice I U : Set (I → U)) := by
  change IsClosed {x : I → U | ∀ i a, ∃ n : ℤ, (x i).val a = n}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro a
  have hc : Continuous (fun x : I → U => (x i).val a) :=
    (continuous_apply a).comp (continuous_subtype_val.comp (continuous_apply i))
  have h : IsClosed {x : I → U | ∃ n : ℤ, (n : ℝ) = (x i).val a} :=
    Real.isClosedEmbedding_intCast.isClosed_range.preimage hc
  simpa only [eq_comm] using h

variable {D : Type*} [Fintype D] (U : Submodule ℝ (D → ℝ))
variable [MeasurableSpace (SubspaceArrayTorus Unit U)] [BorelSpace (SubspaceArrayTorus Unit U)]

noncomputable def euclideanSubspaceTorusMeasurableEquiv :
    (euclideanSubspace U ⧸
      (latticeSection (standardEuclideanLattice D) (euclideanSubspace U)).toAddSubgroup) ≃ᵐ
        SubspaceArrayTorus Unit U := by
  let : BorelSpace (euclideanSubspace U ⧸
      (latticeSection (standardEuclideanLattice D) (euclideanSubspace U)).toAddSubgroup) :=
    QuotientAddGroup.borelSpace
  exact (euclideanSubspaceTorusHomeomorph U).toMeasurableEquiv

variable (ν : Measure (euclideanSubspace U ⧸
  (latticeSection (standardEuclideanLattice D) (euclideanSubspace U)).toAddSubgroup))

noncomputable def euclideanSubspaceTorusMeasure : Measure (SubspaceArrayTorus Unit U) :=
  Measure.map (euclideanSubspaceTorusMeasurableEquiv U) ν

theorem euclideanSubspaceTorusMeasure_probability [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (euclideanSubspaceTorusMeasure U ν) := by
  unfold euclideanSubspaceTorusMeasure
  infer_instance

theorem euclideanSubspaceTorusMeasure_invariant [ν.IsAddLeftInvariant] :
    (euclideanSubspaceTorusMeasure U ν).IsAddLeftInvariant :=
  isAddLeftInvariant_map (euclideanSubspaceTorusEquiv U).toAddMonoidHom.toAddHom
    (euclideanSubspaceTorusMeasurableEquiv U).measurable (euclideanSubspaceTorusEquiv U).surjective

theorem euclideanSubspaceTorusMeasure_mass
    (f : (euclideanSubspace U ⧸
      (latticeSection (standardEuclideanLattice D) (euclideanSubspace U)).toAddSubgroup) → ℝ)
    (hf : Integrable f ν) (hm : (∫ x, f x ∂ν) = 1) :
    Integrable (fun y => f ((euclideanSubspaceTorusEquiv U).symm y))
        (euclideanSubspaceTorusMeasure U ν) ∧
      (∫ y, f ((euclideanSubspaceTorusEquiv U).symm y)
        ∂euclideanSubspaceTorusMeasure U ν) = 1 := by
  let e := euclideanSubspaceTorusMeasurableEquiv U
  change Integrable (fun y => f (e.symm y)) (Measure.map e ν) ∧
    (∫ y, f (e.symm y) ∂Measure.map e ν) = 1
  constructor
  · apply (integrable_map_equiv e _).mpr
    simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hf
  · rw [integral_map_equiv]
    simpa only [MeasurableEquiv.symm_apply_apply] using hm

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

theorem coefficientCover_density_integral {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (q : ℕ) (hq : 0 < q) (D : CoefficientTorus (K := K) U → ℝ)
    (hD : Integrable D μ) (hmass : (∫ x, D x ∂μ) = 1) :
    Integrable (fun x => D (quotientIntegerCover (coefficientIntegerLattice U) q x)) μ ∧
      (∫ x, D (quotientIntegerCover (coefficientIntegerLattice U) q x) ∂μ) = 1 :=
  ⟨coefficientCover_integrable U μ q hq D hD,
    (coefficientCover_integral U μ q hq D hD.aestronglyMeasurable).trans hmass⟩

theorem coefficientCover_density_sample {I K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) (hq : 0 < q) (D : CoefficientTorus (K := K) U → ℝ) (b : Option K → I → ℝ) :
    D (quotientIntegerCover (coefficientIntegerLattice U) q (affineCoefficientCoverSample U p hm q b)) =
      D (affineSampleCoefficientTorus U p hm b) := by
  rw [affineCoefficientCoverSample_projection U p hm q hq]

theorem coefficientCover_density_approximation {K F : Type*} [Fintype K] [Fintype F] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (q : ℕ) (D : CoefficientTorus (K := K) U → ℝ)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ) {η : ℝ}
    (happrox : ∀ x, ‖(D x : ℂ) - coefficientTorusFourierSum U frequency c x‖ ≤ η) :
    ∀ x, ‖(D (quotientIntegerCover (coefficientIntegerLattice U) q x) : ℂ) -
      coefficientTorusFourierSum U (fun a => dilateCoefficientFrequency q (frequency a)) c x‖ ≤ η := by
  intro x
  simpa only [coefficientTorusFourierSum_cover] using
    happrox (quotientIntegerCover (coefficientIntegerLattice U) q x)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical

theorem exists_covered_coefficient_density {K S : Type*} [Fintype K] [Fintype S] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (SiteTorus S U)] [BorelSpace (SiteTorus S U)]
    (site : S → K → ℤ) (q : ℕ) (hq : 0 < q)
    (T : ∀ j : Fin m, Matrix (BoundedCoefficientExponent K (j.val + 1)) S ℤ)
    (hT : ∀ j (x : BoundedCoefficientExponent K (j.val + 1) → U j),
      matrixModuleAction (fun s d => (boundedSiteMatrix (j.val + 1) site s d : ℝ))
        (matrixModuleAction (fun d s => (T j d s : ℝ))
          (matrixModuleAction (fun s d => (boundedSiteMatrix (j.val + 1) site s d : ℝ)) x)) =
        (q : ℝ) • matrixModuleAction (fun s d => (boundedSiteMatrix (j.val + 1) site s d : ℝ)) x)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (D : CoefficientTorus (K := K) U → ℝ) (hD : Continuous D) {B : ℝ}
    (hcap : ∀ x, D x ∈ Set.Icc (0 : ℝ) B) (hmass : (∫ x, D x ∂μ) = 1) :
    let E := coefficientSiteTorusMap U site
    let π := Set.rangeFactorization E
    let C := quotientIntegerCover (coefficientIntegerLattice U) q
    let R := coefficientSiteResidual U site (fun _ => q) T
    let hR := coefficientSiteResidual_preserves_lattice U site (fun _ => q) T
    ∃ g : Set.range E → ℝ, Continuous g ∧ (∀ y, g y ∈ Set.Icc (0 : ℝ) B) ∧
      Integrable g (μ.map π) ∧ (∫ y, g y ∂μ.map π) = 1 ∧
      (∀ x, g (π x) = linearQuotientAverage (coefficientIntegerLattice U) R hR μ D (C x)) ∧
      (realDensityMeasure μ (fun x => D (C x))).map π = realDensityMeasure (μ.map π) g := by
  intro E π C R hR
  have hE : Continuous E := coefficientSiteTorusMap_continuous U site
  have hπ : Measurable π := hE.rangeFactorization.measurable
  have hC : Continuous C := quotientIntegerCover_continuous _ q
  have hCp := coefficientCover_measurePreserving U μ q hq
  have hRc := linearQuotientEndomorphism_continuous _ R hR R.continuous_of_finiteDimensional
  have hb (x) : ‖D x‖ ≤ B := by rw [Real.norm_of_nonneg (hcap x).1]; exact (hcap x).2
  let f := linearQuotientAverage (coefficientIntegerLattice U) R hR μ D
  have hfc : Continuous f := BooleanCubeKernel.coefficientResidualAverage_continuous U R hR μ D hD hb
  have hi : Integrable D μ := Integrable.of_bound hD.aestronglyMeasurable B (ae_of_all μ hb)
  have hprob := linearQuotientAverage_probability _ R hR μ hRc.measurable D hD.measurable hi
    (fun x => (hcap x).1) hmass
  have hfiber (x y : CoefficientTorus (K := K) U) (hxy : E x = E y) : f (C x) = f (C y) := by
    exact linearQuotientAverage_cover_eq_of_map_eq (Y := SiteTorus S U)
      (coefficientIntegerLattice U) R hR μ q (coefficientSiteTorusMap U site)
      (coefficientSiteResidual_cover_on_kernel U site q T) D x y hxy
  obtain ⟨g, hgc, hg⟩ := exists_continuous_image_factor E hE (fun x => f (C x)) (hfc.comp hC)
    hfiber
  let _ : IsProbabilityMeasure (μ.map π) := inferInstance
  have hgb (y) : g y ∈ Set.Icc (0 : ℝ) B := by
    obtain ⟨x, hx⟩ := Set.rangeFactorization_surjective y
    rw [← hx, hg]
    refine ⟨hprob.1 _, ?_⟩
    have h := linearQuotientAverage_bound _ R hR μ D hb (C x)
    rwa [Real.norm_of_nonneg (hprob.1 _)] at h
  have hgi : Integrable g (μ.map π) := Integrable.of_bound hgc.aestronglyMeasurable B
    (ae_of_all _ (fun y => by rw [Real.norm_of_nonneg (hgb y).1]; exact (hgb y).2))
  have hgmass : (∫ y, g y ∂μ.map π) = 1 := by
    rw [integral_map hπ.aemeasurable hgc.aestronglyMeasurable]
    change (∫ x, g (Set.rangeFactorization E x) ∂μ) = 1
    simp_rw [hg]
    exact (coefficientCover_integral U μ q hq f hfc.aestronglyMeasurable).trans hprob.2.2
  refine ⟨g, hgc, hgb, hgi, hgmass, hg, ?_⟩
  have hLmass : (∫ x, D (C x) ∂μ) = 1 :=
    (coefficientCover_integral U μ q hq D hD.aestronglyMeasurable).trans hmass
  have hLi : Integrable (fun x => D (C x)) μ := coefficientCover_integrable U μ q hq D hi
  have he (x) : linearQuotientAverage (coefficientIntegerLattice U) R hR μ (fun x => D (C x)) x =
      g (π x) := by
    rw [hg]
    exact (linearQuotientAverage_cover _ R hR μ q hCp D x
      (BooleanCubeKernel.coefficientResidual_section_integrable U R hR μ D hD hb (C x)).aestronglyMeasurable).symm
  have hshift : haarShiftDensity μ (-⇑(linearQuotientEndomorphism (coefficientIntegerLattice U) R hR))
      (fun x => D (C x)) = fun x => g (π x) := by
    funext x
    simpa only [haarShiftDensity, densityMixture, Pi.neg_apply, sub_neg_eq_add, linearQuotientAverage] using he x
  have hlaw := haarShiftDensity_map_eq μ μ (-⇑(linearQuotientEndomorphism (coefficientIntegerLattice U) R hR))
    hRc.measurable.neg (fun x => D (C x)) (hD.comp hC).measurable hLi (fun x => (hcap _).1) hLmass π hπ
    (fun y x => by
      apply Subtype.ext
      change E (x + -linearQuotientEndomorphism _ R hR y) = E x
      rw [map_add, map_neg, coefficientSiteResidual_site_zero U site q T hT, neg_zero, add_zero])
  rw [hshift] at hlaw
  rw [← hlaw]
  exact measurePreserving_realDensity_map μ (μ.map π) π ⟨hπ, rfl⟩ g hgc.measurable hgi (fun y => (hgb y).1)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory

variable {K : Type*} [Fintype K] {m : ℕ} {J I : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := K) U)]
variable [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
variable (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

include ν in
theorem canonicalCoefficientCoverLaw
    (c w : ∀ j : Fin m, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
    (p : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)
    (hw : ∀ j i e, 0 < w j i e)
    (hs : ∀ j e x, mixedCoefficientDensity (fun i => c j i e) (fun i => w j i e)
      (fun i => p j i e) x ≠ 0 → normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (orthonormalMixedChart (o j) x) ∈ standardLatticeSmallBox (J j))
    (d : ℕ) (hd : 0 < d) :
    letI := coefficientCoverKernelFintype (K := K) U d hd
    finiteKernelLiftLaw (G := CoefficientTorus (K := K) U) (H := CoefficientTorus (K := K) U)
        (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d)
        (Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j)))
        (canonicalCoefficientCoverLift U b hb o d) =
      realDensityMeasure μ (fun y => canonicalCoefficientDensity U b hb o c w p
        (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d y)) := by
  let _ := coefficientCoverKernelFintype (K := K) U d hd
  let : ∀ j, IsProbabilityMeasure (mixedScalarArrayLaw (c j) (w j) (p j)) :=
    fun j => mixedScalarArrayLaw_probability _ _ (hw j) _
  let : IsProbabilityMeasure (Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j))) :=
    Measure.pi.instIsProbabilityMeasure _
  have hi := (canonicalCoefficientDensity_mass U b hb o c w p μ ν hw hs).1
  apply finiteKernelLift_density (G := CoefficientTorus (K := K) U) (H := CoefficientTorus (K := K) U)
    (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d)
    (quotientIntegerCover_continuous _ d) (quotientIntegerCover_surjective _ d hd)
    μ μ (coefficientCover_measurePreserving U μ d hd)
    (canonicalCoefficientDensity U b hb o c w p)
    (canonicalCoefficientDensity_measurable U b hb o c w p) hi
    (canonicalCoefficientDensity_nonneg U b hb o c w p hw)
    _ _ (canonicalCoefficientCoverLift_measurable U b hb o d)
  have he : quotientIntegerCover (coefficientIntegerLattice (K := K) U) d ∘
      canonicalCoefficientCoverLift U b hb o d = canonicalCoefficientSample U b hb o :=
    funext (canonicalCoefficientCoverLift_projection U b hb o d hd)
  rw [he]
  exact canonicalCoefficientDensity_law U b hb o c w p μ ν hw hs

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedMaskedCoefficientFourier
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hC hV in
theorem allocatedCoefficientAmbientDensity_bounds (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) :
    let A := allocatedAmbientFactorCap (G := G) B R σ S.value V
    let L := allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V
    let N := Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    (∀ x, 0 ≤ allocatedCoefficientAmbientDensity B U b o S x ∧
      allocatedCoefficientAmbientDensity B U b o S x ≤ (A : ℝ)^N) ∧
    LipschitzWith (N * L * A^N) (allocatedCoefficientAmbientDensity B U b o S) := by
  have h := allocatedAmbientFactor_bounds B U b S o C V hC hV hR hσ
  exact coefficientAmbientDensity_bounds U b o _ _ _
    (allocatedAmbientFactorCap_one_le (G := G) B R σ S.value V)
    (fun s x => (h s).1 x) (fun s => (h s).2)

include hC hV in
theorem exists_allocated_coefficient_fourier_approximation
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P)
    (hdim : (Fintype.card (CoefficientAmbientIndex (LayerSamplerVariables G I n B) J) : ℝ) ≤ P)
    (hLP : let A := allocatedAmbientFactorCap (G := G) B R σ S.value V
      let L := allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V
      let N := Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
      ((N * L * A^N : ℝ≥0) : ℝ) ≤ Real.exp P)
    (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → ∀ j : Fin m, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ) (a : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ t j d, d.degree ≤ j.val + 1 → ∀ i,
        |(frequency t j d i : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4)) ∧
      (∑ t, ‖a t‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) *
        (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ)^
          Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) ∧
      ∀ x, ‖(allocatedCoefficientDensity B U b hb o hR hσ S x : ℂ) -
        coefficientTorusFourierSum U frequency a x‖ ≤ δ := by
  have h := allocatedAmbientFactor_bounds B U b S o C V hC hV hR hσ
  exact exists_coefficient_ambient_fourier_approximation U b hb o _ _ _ _
    (fun j i d => (allocatedLayerIntegerInterpolation_spec B U b S hR hσ j i d).1)
    (allocatedLayerColumns_quarter_support B U b hR hσ S o hσ1 Cinv hCinv hchart hsmall)
    (allocatedAmbientFactorCap_one_le (G := G) B R σ S.value V)
    (fun s x => (h s).1 x) (fun s => (h s).2) hδ hP hdim hLP hδP

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped NNReal

noncomputable def coefficientAmbientBudgetExponent (m : ℕ) : ℕ :=
  (exists_natPolynomial_eval_budget (coefficientAmbientInputPolynomial m)).choose

theorem coefficientAmbientBudgetExponent_bound (m : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    (m : ℝ) * (m+1) * (P+1)^m * (P+1) + P + 1 ≤
      (P + coefficientAmbientBudgetExponent m)^coefficientAmbientBudgetExponent m := by
  simpa [coefficientAmbientInputPolynomial, coefficientAmbientBudgetExponent, Polynomial.eval₂_pow]
    using (exists_natPolynomial_eval_budget (coefficientAmbientInputPolynomial m)).choose_spec.2 P hP

noncomputable def allocatedFourierLogBudget (m : ℕ) (P : ℝ) : ℝ :=
  (P + allocatedAmbientLog m P + coefficientAmbientBudgetExponent m)^coefficientAmbientBudgetExponent m

theorem allocatedFourierLogBudget_nonneg (m : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ allocatedFourierLogBudget m P := by
  have h := allocatedAmbientLog_nonneg m hP
  unfold allocatedFourierLogBudget
  positivity

theorem exists_allocatedFourierLogBudget_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ P : ℝ, 0 ≤ P → allocatedFourierLogBudget m P ≤ (P+a)^a := by
  let e := coefficientAmbientBudgetExponent m
  let scalar : Polynomial ℕ := 7 * (Polynomial.C (layerTailDegree m+1) * (4 * (Polynomial.X+8)) + 8)
  let common : Polynomial ℕ := Polynomial.X + Polynomial.X * scalar + 1
  let width : Polynomial ℕ := Polynomial.C (m+4) * (Polynomial.X+8)
  let mixed : Polynomial ℕ := (2*Polynomial.X+1)*(width+common)+3*Polynomial.X+1
  let ambient : Polynomial ℕ := Polynomial.X + Polynomial.X*(2*mixed+4*Polynomial.X+9)+1
  let budget : Polynomial ℕ := (Polynomial.X+ambient+Polynomial.C e)^e
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget budget
  refine ⟨a, ha, ?_⟩
  intro P hP
  simpa [budget, ambient, mixed, width, common, scalar, e, allocatedFourierLogBudget,
    allocatedAmbientLog, allocatedMixedLog, allocatedWidthLog, allocatedCommonLog,
    allocatedScalarLog, integerInterpolationLogEnvelope, Polynomial.eval₂_pow] using hbound P hP

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

theorem allocatedCoefficient_fourier_input_budget
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (R σ : Fin m → ℝ) (L : ℕ) (hL : 0 < L) (C V : Fin m → ℝ≥0)
    {P : ℝ} (hP : 0 ≤ P) (hm : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (hLP : (L : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P) :
    let A := allocatedAmbientFactorCap (G := G) B R σ L V
    let F := allocatedAmbientFactorLip (G := G) B R σ L (fun j => Fintype.card (J j)) C V
    let N := Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    P ≤ allocatedFourierLogBudget m P ∧
      (Fintype.card (CoefficientAmbientIndex (LayerSamplerVariables G I n B) J) : ℝ) ≤ allocatedFourierLogBudget m P ∧
      (A : ℝ)^N ≤ Real.exp (allocatedFourierLogBudget m P) ∧
      (N : ℝ)*F*(A : ℝ)^N ≤ Real.exp (allocatedFourierLogBudget m P) := by
  let A := allocatedAmbientFactorCap (G := G) B R σ L V
  let F := allocatedAmbientFactorLip (G := G) B R σ L (fun j => Fintype.card (J j)) C V
  let T := P + allocatedAmbientLog m P
  have hPT : P ≤ T := le_add_of_nonneg_right (allocatedAmbientLog_nonneg m hP)
  have hT : 0 ≤ T := hP.trans hPT
  obtain ⟨ha, hf⟩ := allocatedAmbientConstants_exp_bounds B R σ L hL _ C V hP hm
    hR hσ hRP hσP hcount hI hn hJ hAP hLP hCP hVP
  have he : Real.exp (allocatedAmbientLog m P) ≤ Real.exp T :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_left hP)
  have h := coefficient_ambient_input_exp_bounds
    hT (hK.trans hPT) (fun j => (hJ j).trans hPT) A.coe_nonneg (ha.trans he) F.coe_nonneg (hf.trans he)
    (coefficientAmbientBudgetExponent_bound m hT)
  exact ⟨hPT.trans h.1, h.2.1, h.2.2.1, h.2.2.2⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedFourierOutputBudget (m : ℕ) (P : ℝ) : ℝ :=
  let Q := allocatedFourierLogBudget m P
  2*Q*(2*Q+2)^4+Q+(2*Q+2)^4

theorem allocatedFourierOutputBudget_dominates (m : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    let Q := allocatedFourierLogBudget m P
    2*Q*(2*Q+2)^4 ≤ allocatedFourierOutputBudget m P ∧
      (2*Q+2)^4 ≤ allocatedFourierOutputBudget m P ∧
      2*Q*(2*Q+2)^4+Q ≤ allocatedFourierOutputBudget m P := by
  have hQ := allocatedFourierLogBudget_nonneg m hP
  have hpow : 0 ≤ (2*allocatedFourierLogBudget m P+2)^4 := by positivity
  have hprod : 0 ≤ 2*allocatedFourierLogBudget m P*(2*allocatedFourierLogBudget m P+2)^4 := by positivity
  dsimp only [allocatedFourierOutputBudget]
  constructor
  · linarith
  constructor <;> linarith

theorem exists_allocatedFourierOutputBudget_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ P : ℝ, 0 ≤ P → allocatedFourierOutputBudget m P ≤ (P+a)^a := by
  obtain ⟨b, _, hb⟩ := exists_allocatedFourierLogBudget_bound m
  let q : Polynomial ℕ := (Polynomial.X + Polynomial.C b)^b
  let output : Polynomial ℕ := 2*q*(2*q+2)^4+q+(2*q+2)^4
  obtain ⟨a, ha, hout⟩ := exists_natPolynomial_eval_budget output
  refine ⟨a, ha, ?_⟩
  intro P hP
  have hQ := allocatedFourierLogBudget_nonneg m hP
  have hqb := hb P hP
  have hbound : 2*((P+b)^b)*(2*((P+b)^b)+2)^4+(P+b)^b+(2*((P+b)^b)+2)^4 ≤ (P+a)^a := by
    simpa [output, q, Polynomial.eval₂_pow] using hout P hP
  apply le_trans _ hbound
  dsimp only [allocatedFourierOutputBudget]
  gcongr

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedMaskedFourierBudget (m : ℕ) (P : ℝ) : ℝ :=
  let Q := allocatedFourierLogBudget m P
  P + (4 * Q + 2) ^ 4 + (4 * Q * (4 * Q + 2) ^ 4 + Q)

theorem allocatedMaskedFourierBudget_bounds (m : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    let Q := allocatedFourierLogBudget m P
    let Ps := allocatedMaskedFourierBudget m P
    0 ≤ Ps ∧ P ≤ Ps ∧ (4 * Q + 2) ^ 4 ≤ Ps ∧
      4 * Q * (4 * Q + 2) ^ 4 + Q ≤ Ps := by
  have hQ := allocatedFourierLogBudget_nonneg m hP
  have hF : 0 ≤ (4 * allocatedFourierLogBudget m P + 2) ^ 4 := by positivity
  have hM : 0 ≤ 4 * allocatedFourierLogBudget m P *
      (4 * allocatedFourierLogBudget m P + 2) ^ 4 + allocatedFourierLogBudget m P := by positivity
  dsimp only [allocatedMaskedFourierBudget]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem exists_allocatedMaskedFourierBudget_bound (m A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ P : ℝ, 0 ≤ P →
      allocatedMaskedFourierBudget m P ≤ (P + C) ^ C ∧
      (allocatedMaskedFourierBudget m P + A) ^ A ≤ (P + C) ^ C := by
  obtain ⟨b, _, hb⟩ := exists_allocatedFourierLogBudget_bound m
  let q : Polynomial ℕ := (Polynomial.X + Polynomial.C b) ^ b
  let f : Polynomial ℕ := Polynomial.X + (4 * q + 2) ^ 4 + (4 * q * (4 * q + 2) ^ 4 + q)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (f + (f + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro P hP
  let F : ℝ := P + (4 * (P + b) ^ b + 2) ^ 4 +
    (4 * (P + b) ^ b * (4 * (P + b) ^ b + 2) ^ 4 + (P + b) ^ b)
  have hF0 : 0 ≤ F := by dsimp only [F]; positivity
  have hPs0 := (allocatedMaskedFourierBudget_bounds m hP).1
  have hPs : allocatedMaskedFourierBudget m P ≤ F := by
    have hQ := allocatedFourierLogBudget_nonneg m hP
    have hQB := hb P hP
    dsimp only [allocatedMaskedFourierBudget, F]
    gcongr
  have hpow : (allocatedMaskedFourierBudget m P + A) ^ A ≤ (F + A) ^ A := by gcongr
  have hpow0 : 0 ≤ (F + A) ^ A := by positivity
  have htotal : F + (F + A) ^ A ≤ (P + C) ^ C := by
    simpa [F, f, q, Polynomial.eval₂_pow] using hbound P hP
  exact ⟨by linarith, by linarith⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hC hV in
theorem exists_allocated_coefficient_uniform_fourier
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    {P δ : ℝ} (hP : 0 ≤ P) (hm : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hLP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P) :
    let Q := allocatedFourierLogBudget m P
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → ∀ j : Fin m, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ) (a : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2*Q*(2*Q+2)^4) ∧
      (∀ t j d, d.degree ≤ j.val+1 → ∀ i, |(frequency t j d i : ℝ)| ≤ Real.exp ((2*Q+2)^4)) ∧
      (∑ t, ‖a t‖) ≤ Real.exp (2*Q*(2*Q+2)^4+Q) ∧
      ∀ x, ‖(allocatedCoefficientDensity B U b hb o hR hσ S x : ℂ) -
        coefficientTorusFourierSum U frequency a x‖ ≤ δ := by
  have hbudget := allocatedCoefficient_fourier_input_budget B (J := J) R σ S.value S.positive C V
    hP hm hK hR hσ hRP hσP hcount hI hn hJ hAP hLP hCP hVP
  have hLip :
      ((Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) *
        allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V *
        (allocatedAmbientFactorCap (G := G) B R σ S.value V)^
          Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) : ℝ≥0) : ℝ) ≤
      Real.exp (allocatedFourierLogBudget m P) := by
    simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast] using hbudget.2.2.2
  obtain ⟨F, inst, frequency, a, hcard, hfreq, hsum, herr⟩ :=
    exists_allocated_coefficient_fourier_approximation B U b hb o S C V hC hV
      hR hσ hσ1 Cinv hCinv hchart hsmall hδ (allocatedFourierLogBudget_nonneg m hP)
      hbudget.2.1 hLip (hδP.trans (Real.exp_le_exp.mpr hbudget.1))
  let _ := inst
  refine ⟨F, inst, frequency, a, hcard, hfreq, ?_, herr⟩
  exact hsum.trans ((mul_le_mul_of_nonneg_left hbudget.2.2.1 (Real.exp_nonneg _)).trans_eq
    (Real.exp_add _ _).symm)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedJetFourierBudget (m q A : ℕ) (P : ℝ) : ℝ :=
  q + (P + A) ^ A + allocatedFourierOutputBudget m P

theorem allocatedJetFourierBudget_nonneg (m q A : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ allocatedJetFourierBudget m q A P := by
  have hQ := allocatedFourierLogBudget_nonneg m hP
  unfold allocatedJetFourierBudget allocatedFourierOutputBudget
  positivity

theorem allocatedJetFourierBudget_dominates (m q A : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    let Q := allocatedFourierLogBudget m P
    (P + A) ^ A ≤ allocatedJetFourierBudget m q A P ∧
      (2 : ℝ) ^ q * (Real.exp ((P + A) ^ A) * Real.exp ((2 * Q + 2) ^ 4)) ≤
        Real.exp (allocatedJetFourierBudget m q A P) ∧
      Real.exp (2 * Q * (2 * Q + 2) ^ 4 + Q) ≤ Real.exp (allocatedJetFourierBudget m q A P) := by
  intro Q
  have hQ := allocatedFourierLogBudget_nonneg m hP
  have hF : 0 ≤ allocatedFourierOutputBudget m P := by
    unfold allocatedFourierOutputBudget
    positivity
  have hA : 0 ≤ (P + A) ^ A := pow_nonneg (by positivity) _
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hdom := allocatedFourierOutputBudget_dominates m hP
  have h2 : (2 : ℝ) ^ q ≤ Real.exp (q : ℝ) := by
    calc
      _ ≤ (Real.exp 1) ^ q := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) q
      _ = _ := by rw [← Real.exp_nat_mul, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · unfold allocatedJetFourierBudget
    linarith
  · calc
      _ ≤ Real.exp (q : ℝ) * (Real.exp ((P + A) ^ A) * Real.exp (allocatedFourierOutputBudget m P)) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdom.2.1) (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; unfold allocatedJetFourierBudget; ring
  · apply Real.exp_le_exp.mpr
    unfold allocatedJetFourierBudget
    exact hdom.2.2.trans (by linarith)

theorem exists_allocatedJetFourierBudget_bound (m q A : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ P : ℝ, 0 ≤ P → allocatedJetFourierBudget m q A P ≤ (P + B) ^ B := by
  obtain ⟨b, _, hb⟩ := exists_allocatedFourierOutputBudget_bound m
  obtain ⟨B, hB, hbound⟩ := exists_natPolynomial_eval_budget
    (Polynomial.C q + (Polynomial.X + Polynomial.C A) ^ A + (Polynomial.X + Polynomial.C b) ^ b)
  refine ⟨B, hB, ?_⟩
  intro P hP
  have hpoly : (q : ℝ) + (P + A) ^ A + (P + b) ^ b ≤ (P + B) ^ B := by
    simpa [Polynomial.eval₂_pow] using hbound P hP
  unfold allocatedJetFourierBudget
  linarith [hb P hP]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

def selectedScaleDimensionBudget (m : ℕ) (P : ℝ) : ℝ :=
  (m : ℝ) + geometricSiteBudget m 0 P

theorem selectedScaleDimensionBudget_nonneg (m : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ selectedScaleDimensionBudget m P :=
  add_nonneg (Nat.cast_nonneg _) (geometricSiteBudget_nonneg m 0 hP)

theorem le_selectedScaleDimensionBudget (m : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    P ≤ selectedScaleDimensionBudget m P :=
  (le_geometricSiteBudget m 0 hP).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem degree_le_selectedScaleDimensionBudget (m : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    (m : ℝ) ≤ selectedScaleDimensionBudget m P :=
  le_add_of_nonneg_right (geometricSiteBudget_nonneg m 0 hP)

theorem coefficientCount_le_selectedScaleDimensionBudget {K : Type*} [Fintype K]
    (m : ℕ) {h : ℕ} (hh : h ≤ m) {P : ℝ} (hP : 0 ≤ P) (hK : (Fintype.card K : ℝ) ≤ P) :
    (Fintype.card (BoundedCoefficientExponent K h) : ℝ) ≤ selectedScaleDimensionBudget m P :=
  (boundedCoefficientExponent_card_le_geometricSiteBudget m 0 hh hP hK).trans
    (le_add_of_nonneg_left (Nat.cast_nonneg _))

def selectedFourierInputBudget (m : ℕ) (P : ℝ) : ℝ :=
  allocatedScaleLog (selectedScaleDimensionBudget m P)

theorem selectedFourierInputBudget_nonneg (m : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ selectedFourierInputBudget m P :=
  allocatedScaleLog_nonneg (selectedScaleDimensionBudget_nonneg m hP)

theorem le_selectedFourierInputBudget (m : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    P ≤ selectedFourierInputBudget m P :=
  (le_selectedScaleDimensionBudget m hP).trans
    (le_allocatedScaleLog (selectedScaleDimensionBudget_nonneg m hP))

noncomputable def selectedFourierOutputBudget (m : ℕ) (P : ℝ) : ℝ :=
  allocatedFourierOutputBudget m (selectedFourierInputBudget m P)

theorem exists_selectedFourierOutputBudget_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ P : ℝ, 0 ≤ P → selectedFourierOutputBudget m P ≤ (P+a)^a := by
  obtain ⟨b, _, hb⟩ := exists_allocatedFourierOutputBudget_bound m
  let t : Polynomial ℕ := Polynomial.C m +
    (Polynomial.C (m+1) * (Polynomial.X+1)^(m+1) + 1)
  let q : Polynomial ℕ := (1+t^2)*(5*t+49)
  let budget : Polynomial ℕ := (q+Polynomial.C b)^b
  obtain ⟨a, ha, hbudget⟩ := exists_natPolynomial_eval_budget budget
  refine ⟨a, ha, ?_⟩
  intro P hP
  apply (hb _ (selectedFourierInputBudget_nonneg m hP)).trans
  simpa [budget, q, t, selectedFourierInputBudget, selectedScaleDimensionBudget,
    geometricSiteBudget, allocatedScaleLog, Polynomial.eval₂_pow] using hbudget P hP

noncomputable def selectedFourierExponent (m : ℕ) : ℕ :=
  (exists_selectedFourierOutputBudget_bound m).choose

theorem selectedFourierExponent_two_le (m : ℕ) : 2 ≤ selectedFourierExponent m :=
  (exists_selectedFourierOutputBudget_bound m).choose_spec.1

theorem selectedFourierOutputBudget_bound (m : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    selectedFourierOutputBudget m P ≤ (P+selectedFourierExponent m)^selectedFourierExponent m :=
  (exists_selectedFourierOutputBudget_bound m).choose_spec.2 P hP

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

noncomputable def allocatedMaskedCoefficientDensity (q : ℕ)
    (mask : (CoefficientAmbientIndex (LayerSamplerVariables G I n B) J → ZMod q) → ℝ)
    (x : CoefficientTorus (K := LayerSamplerVariables G I n B) U) : ℝ :=
  maskedIntegerTorusKernel q mask (allocatedCoefficientJointAmbientKernel B U b S o)
    (coefficientAmbientTorus U x)

variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hC hV in
theorem exists_allocated_masked_coefficient_fourier
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (q : ℕ) (mask : (CoefficientAmbientIndex (LayerSamplerVariables G I n B) J → ZMod q) → ℝ)
    (hmask : ∀ r, mask r ∈ Set.Icc (0 : ℝ) 1)
    {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P)
    (hdim : (Fintype.card (CoefficientAmbientIndex (LayerSamplerVariables G I n B) J) : ℝ) ≤ P)
    (hLP : let A := allocatedAmbientFactorCap (G := G) B R σ S.value V
      let L := allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V
      let N := Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
      (q : ℝ) * ((N * L * A^N : ℝ≥0) : ℝ) ≤ Real.exp P)
    (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → ∀ j : Fin m, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ)
      (a : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ t j d, d.degree ≤ j.val + 1 → ∀ i,
        |(frequency t j d i : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4)) ∧
      (∑ t, ‖a t‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) *
        (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ)^
          Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) ∧
      ∀ x, ‖(allocatedMaskedCoefficientDensity B U b o S q mask x : ℂ) -
        coefficientTorusFourierSum U frequency a x‖ ≤ δ := by
  have hk := allocatedCoefficientJointAmbientKernel_bounds B U b S o C V hC hV hR hσ
  obtain ⟨F,inst,frequency,a,hcard,hfreq,hsum,herr⟩ :=
    exists_masked_integer_fourier_approximation q mask hmask
      (allocatedCoefficientJointAmbientKernel B U b S o) _
      ((allocatedAmbientFactorCap (G := G) B R σ S.value V)^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)) hk.2
      (fun x => by simpa only [NNReal.coe_pow, Set.mem_Icc] using hk.1 x)
      (allocatedCoefficientJointAmbientKernel_support B U b S o) hδ hP hdim hLP hδP
  let _ := inst
  refine ⟨F,inst,fun t => coefficientSlotFrequency (fun s i => frequency t ⟨s,i⟩),
    a,hcard,?_,?_,?_⟩
  · intro t
    exact coefficientSlotFrequency_bound (fun s i => frequency t ⟨s,i⟩)
      (fun s i => hfreq t ⟨s,i⟩)
  · simpa only [NNReal.coe_pow] using hsum
  · intro x
    simpa only [allocatedMaskedCoefficientDensity, coefficientAmbientTorus_character,
      coefficientTorusFourierSum] using herr (coefficientAmbientTorus U x)

include hC hV in
theorem exists_allocated_masked_coefficient_uniform_fourier
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (q : ℕ) (mask : (CoefficientAmbientIndex (LayerSamplerVariables G I n B) J → ZMod q) → ℝ)
    (hmask : ∀ r, mask r ∈ Set.Icc (0 : ℝ) 1)
    {P δ : ℝ} (hP : 0 ≤ P) (hm : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hLP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hqP : (q : ℝ) ≤ Real.exp P) (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P) :
    let Q := allocatedFourierLogBudget m P
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → ∀ j : Fin m, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ)
      (a : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (4*Q*(4*Q+2)^4) ∧
      (∀ t j d, d.degree ≤ j.val+1 → ∀ i, |(frequency t j d i : ℝ)| ≤ Real.exp ((4*Q+2)^4)) ∧
      (∑ t, ‖a t‖) ≤ Real.exp (4*Q*(4*Q+2)^4+Q) ∧
      ∀ x, ‖(allocatedMaskedCoefficientDensity B U b o S q mask x : ℂ) -
        coefficientTorusFourierSum U frequency a x‖ ≤ δ := by
  let Q := allocatedFourierLogBudget m P
  have hbudget := allocatedCoefficient_fourier_input_budget B (J := J) R σ S.value S.positive C V
    hP hm hK hR hσ hRP hσP hcount hI hn hJ hAP hLP hCP hVP
  have hQ : 0 ≤ Q := allocatedFourierLogBudget_nonneg m hP
  have hP2 : P ≤ 2 * Q := hbudget.1.trans (by linarith)
  have hscaled : let A := allocatedAmbientFactorCap (G := G) B R σ S.value V
      let L := allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V
      let N := Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
      (q : ℝ) * ((N * L * A^N : ℝ≥0) : ℝ) ≤ Real.exp (2 * Q) := by
    have hLip := hbudget.2.2.2
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
    calc
      _ ≤ Real.exp Q * Real.exp Q := mul_le_mul
        (hqP.trans (Real.exp_le_exp.mpr hbudget.1)) hLip (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (2 * Q) := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨F,inst,frequency,a,hcard,hfreq,hsum,herr⟩ :=
    exists_allocated_masked_coefficient_fourier B U b o S C V hC hV hR hσ q mask hmask
      hδ (by positivity : 0 ≤ 2*Q) (hbudget.2.1.trans (by linarith)) hscaled
      (hδP.trans (Real.exp_le_exp.mpr hP2))
  let _ := inst
  have hfour : 2 * (2 * Q) = 4 * Q := by ring
  refine ⟨F,inst,frequency,a,?_,?_,?_,herr⟩
  · simpa only [hfour] using hcard
  · simpa only [hfour] using hfreq
  · have hh := hsum.trans (mul_le_mul_of_nonneg_left hbudget.2.2.1 (Real.exp_nonneg _))
    simpa only [hfour, ← Real.exp_add] using hh

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialCoefficientDensityMass
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

theorem exists_polynomial_coefficient_density_mass (m e : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {F : Type*} [Fintype F]
    {P : ℝ} (_hP : 0 ≤ P) (_hI : (Fintype.card I : ℝ) ≤ P)
    (_hK : (Fintype.card K : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hfreq : ∀ a j d, d.degree ≤ j.val+1 → ∀ t,
      |(frequency a j d t : ℝ)| ≤ Real.exp ((P+e)^e))
    (c : F → ℂ) (_hcoeff : (∑ a, ‖c a‖) ≤ Real.exp ((P+e)^e))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val+1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P)
    (_hρ : 0 < ρ) (_hε : 0 < ε) (_hρP : 1/ρ ≤ Real.exp P) (_hεP : 1/ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ H k)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) H R (U j) (p j))
    (_hR : Real.exp ((P+A)^A) ≤ R)
    (T : Finset (ColumnResiduePattern (Option K) I stride)) (_hT : T.Nonempty)
    (V : Option K × I → ℝ) (_hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (D : CoefficientTorus (K := K) U → ℝ) (_hD : Integrable D μ)
    (_hDmass : (∫ x, D x ∂μ) = 1) {η : ℝ} (_hη : 0 ≤ η)
    (_happrox : ∀ x, ‖(D x : ℂ) - coefficientTorusFourierSum U frequency c x‖ ≤ η),
    ∃ _hZ : 0 < ∑' x, selectedResidueSmoothWeight stride T V x,
      |selectedResidueDensityMass stride T V
        (fun z => D (affineSampleCoefficientTorus U p _hm (fun k j => (z (k,j) : ℝ)))) - 1| ≤
        2*η+ε := by
  obtain ⟨A₀, _, hmass⟩ := exists_affine_coefficient_density_mass m
  obtain ⟨A, hA, hthreshold⟩ := exists_polynomial_density_threshold e A₀
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ F _ P hP hI hK U _ _ μ _ _ frequency hfreq c hcoeff
    p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP hstride H hsize hrank hR
    T hT V hV hwidth D hD hDmass η hη happrox
  have hdom := polynomialDensityBudget_dominates e hP
  have hexp := Real.exp_le_exp.mpr hdom.1
  have hFourier := Real.exp_le_exp.mpr hdom.2.1
  have hlarge := Real.exp_le_exp.mpr (hthreshold P hP)
  exact hmass (polynomialDensityBudget_nonneg e hP) (hI.trans hdom.1)
    (coefficientSampleDomain_card_le_budget e hP hI hK) U μ
    (Real.exp_nonneg _) hFourier frequency hfreq c (Real.exp_nonneg _) hFourier hcoeff
    p hp hm stride hs hS (hSP.trans hexp) hρ hε (hρP.trans hexp) (hεP.trans hexp) hstride
    H (fun k => hlarge.trans (hsize k)) hrank (hlarge.trans hR) T hT V hV hwidth
    D hD hDmass hη happrox

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.SelectedDensityAmbientProductFourier
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {K F G : Type*} [Fintype K] [Fintype F] [Fintype G] {m : ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

theorem coefficientTorusCharacter_frequency_add
    (frequency₁ frequency₂ : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (x : CoefficientTorus (K := K) U) :
    coefficientTorusCharacter U (frequency₁ + frequency₂) x =
      coefficientTorusCharacter U frequency₁ x * coefficientTorusCharacter U frequency₂ x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) x
  simp only [coefficientTorusCharacter_mk]
  have hsum : coefficientArrayFunctional U (frequency₁ + frequency₂) y =
      coefficientArrayFunctional U frequency₁ y + coefficientArrayFunctional U frequency₂ y := by
    change (∑ s : CoefficientSlot K m, ∑ a,
      ((frequency₁ s.1 s.2.val a + frequency₂ s.1 s.2.val a : ℤ) : ℝ) * (y s).val a) =
      (∑ s : CoefficientSlot K m, ∑ a, (frequency₁ s.1 s.2.val a : ℝ) * (y s).val a) +
        ∑ s : CoefficientSlot K m, ∑ a, (frequency₂ s.1 s.2.val a : ℝ) * (y s).val a
    simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
  rw [hsum, AddCircle.coe_add, CircleFourier.character_add]

theorem coefficientTorusFourierSum_mul
    (frequency₁ : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c₁ : F → ℂ)
    (frequency₂ : G → ∀ j, (K →₀ ℕ) → J j → ℤ) (c₂ : G → ℂ)
    (x : CoefficientTorus (K := K) U) :
    coefficientTorusFourierSum U frequency₁ c₁ x * coefficientTorusFourierSum U frequency₂ c₂ x =
      coefficientTorusFourierSum U (fun a : F × G => frequency₁ a.1 + frequency₂ a.2)
        (fun a => c₁ a.1 * c₂ a.2) x := by
  simp only [coefficientTorusFourierSum, Fintype.sum_prod_type,
    coefficientTorusCharacter_frequency_add, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem coefficientFourierProduct_mass (c₁ : F → ℂ) (c₂ : G → ℂ) :
    (∑ a : F × G, ‖c₁ a.1 * c₂ a.2‖) = (∑ a, ‖c₁ a‖) * ∑ b, ‖c₂ b‖ := by
  simp only [Fintype.sum_prod_type, norm_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem coefficientFourierProduct_mass_le (c₁ : F → ℂ) (c₂ : G → ℂ)
    {C₁ C₂ : ℝ} (hc₁ : (∑ a, ‖c₁ a‖) ≤ C₁) (hc₂ : (∑ b, ‖c₂ b‖) ≤ C₂) :
    (∑ a : F × G, ‖c₁ a.1 * c₂ a.2‖) ≤ C₁ * C₂ := by
  rw [coefficientFourierProduct_mass]
  exact mul_le_mul hc₁ hc₂ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    ((Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hc₁)

omit [Fintype K] [Fintype F] [Fintype G] [∀ j, Fintype (J j)] in
theorem coefficientFourierProduct_frequency_bound
    (frequency₁ : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (frequency₂ : G → ∀ j, (K →₀ ℕ) → J j → ℤ) {M₁ M₂ : ℝ}
    (h₁ : ∀ a j d, d.degree ≤ j.val + 1 → ∀ i, |(frequency₁ a j d i : ℝ)| ≤ M₁)
    (h₂ : ∀ b j d, d.degree ≤ j.val + 1 → ∀ i, |(frequency₂ b j d i : ℝ)| ≤ M₂) :
    ∀ a : F × G, ∀ j d, d.degree ≤ j.val + 1 → ∀ i,
      |((frequency₁ a.1 + frequency₂ a.2) j d i : ℝ)| ≤ M₁ + M₂ := by
  intro a j d hd i
  simp only [Pi.add_apply, Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h₁ a.1 j d hd i) (h₂ a.2 j d hd i))

theorem coefficientFourierProduct_approximation
    (D : CoefficientTorus (K := K) U → ℝ) (f : CoefficientTorus (K := K) U → ℂ)
    (frequencyD : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (cD : F → ℂ)
    (frequencyF : G → ∀ j, (K →₀ ℕ) → J j → ℤ) (cF : G → ℂ)
    {ηD ηf : ℝ}
    (hD : ∀ x, ‖(D x : ℂ) - coefficientTorusFourierSum U frequencyD cD x‖ ≤ ηD)
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (happrox : ∀ x, ‖f x - coefficientTorusFourierSum U frequencyF cF x‖ ≤ ηf)
    (x : CoefficientTorus (K := K) U) :
    ‖(D x : ℂ) * f x -
      coefficientTorusFourierSum U (fun a : F × G => frequencyD a.1 + frequencyF a.2)
        (fun a => cD a.1 * cF a.2) x‖ ≤ ηD + (∑ a, ‖cD a‖) * ηf := by
  rw [← coefficientTorusFourierSum_mul]
  let PD := coefficientTorusFourierSum U frequencyD cD x
  let Pf := coefficientTorusFourierSum U frequencyF cF x
  have heq : (D x : ℂ) * f x - PD * Pf = ((D x : ℂ) - PD) * f x + PD * (f x - Pf) := by ring
  change ‖(D x : ℂ) * f x - PD * Pf‖ ≤ _
  rw [heq]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _)).trans_eq (mul_one _)).trans (hD x)
  · rw [norm_mul]
    exact mul_le_mul (coefficientTorusFourierSum_norm_le U frequencyD cD x) (happrox x)
      (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

theorem selectedLayerSamplerScale_input_bound (R σ : Fin m → ℝ)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (L₀ : ℕ)
    {P : ℝ} (hP : 0 ≤ P) (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hn : ∀ j, (n j : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (hL₀ : (L₀ : ℝ) ≤ Real.exp P) :
    ((selectedLayerSamplerScale (G := G) B U b R σ hR hσ L₀).value : ℝ) ≤
      Real.exp (selectedFourierInputBudget m P) := by
  have hPT := le_selectedScaleDimensionBudget m hP
  have he := Real.exp_le_exp.mpr hPT
  apply selectedLayerSamplerScale_exp_bound B U b R σ hR hσ L₀
    (selectedScaleDimensionBudget_nonneg m hP) (degree_le_selectedScaleDimensionBudget m hP)
    (fun j => (hn j).trans hPT) (fun j => (hRP j).trans he) (fun j => (hσP j).trans he)
    _ (hA.trans he) (hL₀.trans he)
  intro j
  exact coefficientCount_le_selectedScaleDimensionBudget m (by omega) hP hK

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hC hV in
theorem exists_selected_coefficient_uniform_fourier (R σ : Fin m → ℝ)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (hP : 0 ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P) :
    let S := selectedLayerSamplerScale (G := G) B U b R σ hR hσ L₀
    let E := (P+selectedFourierExponent m)^selectedFourierExponent m
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → ∀ j : Fin m, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ) (a : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp E ∧
      (∀ t j d, d.degree ≤ j.val+1 → ∀ i, |(frequency t j d i : ℝ)| ≤ Real.exp E) ∧
      (∑ t, ‖a t‖) ≤ Real.exp E ∧
      ∀ x, ‖(allocatedCoefficientDensity B U b hb o hR hσ S x : ℂ) -
        coefficientTorusFourierSum U frequency a x‖ ≤ δ := by
  let S := selectedLayerSamplerScale (G := G) B U b R σ hR hσ L₀
  have hT := selectedScaleDimensionBudget_nonneg m hP
  have hTQ := le_allocatedScaleLog hT
  have hQ := selectedFourierInputBudget_nonneg m hP
  have hPQ := le_selectedFourierInputBudget m hP
  have he := Real.exp_le_exp.mpr hPQ
  have hcount (j : Fin m) :
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤
        selectedFourierInputBudget m P :=
    (coefficientCount_le_selectedScaleDimensionBudget m (by omega) hP hK).trans hTQ
  have hLP := selectedLayerSamplerScale_input_bound B U b R σ hR hσ L₀ hP hK hn hRP hσP hAP hL₀P
  obtain ⟨F, inst, frequency, a, hcard, hfreq, hsum, herr⟩ :=
    exists_allocated_coefficient_uniform_fourier B U b hb o S C V hC hV
      hR hσ hσ1 Cinv hCinv hchart hsmall hQ
      ((degree_le_selectedScaleDimensionBudget m hP).trans hTQ) (hK.trans hPQ)
      (fun j => (hRP j).trans he) (fun j => (hσP j).trans he) hcount
      (fun j => (hI j).trans hPQ) (fun j => (hn j).trans hPQ) (fun j => (hJ j).trans hPQ)
      (hAP.trans he) hLP (fun j => (hCP j).trans he) (fun j => (hVP j).trans he) hδ (hδP.trans he)
  let _ := inst
  have hd := allocatedFourierOutputBudget_dominates m hQ
  have hout := selectedFourierOutputBudget_bound m hP
  refine ⟨F, inst, frequency, a, ?_, ?_, ?_, herr⟩
  · exact hcard.trans (Real.exp_le_exp.mpr (hd.1.trans hout))
  · intro t j d hdg i
    exact (hfreq t j d hdg i).trans (Real.exp_le_exp.mpr (hd.2.1.trans hout))
  · exact hsum.trans (Real.exp_le_exp.mpr (hd.2.2.trans hout))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hC hV in
theorem exists_selected_density_ambient_product_fourier (R σ : Fin m → ℝ)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (hP : 0 ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P)
    (cover : ℕ)
    (f : (CoefficientAmbientIndex (LayerSamplerVariables G I n B) J → UnitAddCircle) → ℂ)
    (Lf : ℝ≥0) (hf : LipschitzWith Lf f) (hfb : ∀ x, ‖f x‖ ≤ 1)
    {η Q : ℝ} (hη : 0 < η) (hQ : 0 ≤ Q)
    (hdim : (Fintype.card (CoefficientAmbientIndex (LayerSamplerVariables G I n B) J) : ℝ) ≤ Q)
    (hLf : (Lf : ℝ) ≤ Real.exp Q) (hηQ : η⁻¹ ≤ Real.exp Q) :
    let S := selectedLayerSamplerScale (G := G) B U b R σ hR hσ L₀
    let ED := (P + selectedFourierExponent m) ^ selectedFourierExponent m
    let EF := 2 * Q * (2 * Q + 2) ^ 4
    ∃ (T : Type) (inst : Fintype T), letI := inst
    ∃ (frequency : T → ∀ j : Fin m, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ)
      (a : T → ℂ),
      (Fintype.card T : ℝ) ≤ Real.exp ED * Real.exp EF ∧
      (∀ t j d, d.degree ≤ j.val + 1 → ∀ i,
        |(frequency t j d i : ℝ)| ≤ cover * Real.exp ED + Real.exp ((2 * Q + 2) ^ 4)) ∧
      (∑ t, ‖a t‖) ≤ Real.exp ED * Real.exp EF ∧
      ∀ x, ‖(allocatedCoefficientDensity B U b hb o hR hσ S
        (quotientIntegerCover (coefficientIntegerLattice U) cover x) : ℂ) *
          f (coefficientAmbientTorus U x) - coefficientTorusFourierSum U frequency a x‖ ≤
            δ + Real.exp ED * η := by
  dsimp only
  obtain ⟨FD, instD, frequencyD, cD, hcardD, hfreqD, hmassD, happD⟩ :=
    exists_selected_coefficient_uniform_fourier B U b hb o C V hC hV R σ hR hσ hσ1
      Cinv hCinv hchart hsmall L₀ hP hK hRP hσP hI hn hJ hAP hL₀P hCP hVP hδ hδP
  let _ := instD
  obtain ⟨FF, instF, frequencyF, cF, hcardF, hfreqF, hmassF, happF⟩ :=
    exists_ambient_torus_fourier_approximation f Lf 1 hf hfb hη hQ hdim hLf hηQ
  let _ := instF
  let fD := fun a => dilateCoefficientFrequency cover (frequencyD a)
  let fF := fun a => coefficientSlotFrequency (fun s i => frequencyF a ⟨s, i⟩)
  refine ⟨FD × FF, inferInstance, fun a => fD a.1 + fF a.2,
    fun a => cD a.1 * cF a.2, ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul hcardD hcardF (Nat.cast_nonneg _) (Real.exp_nonneg _)
  · intro a j d hd i
    change |((fD a.1 j d i + fF a.2 j d i : ℤ) : ℝ)| ≤ _
    rw [Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add
      (dilateCoefficientFrequency_bound cover (frequencyD a.1) (hfreqD a.1) j d hd i)
      (coefficientSlotFrequency_bound _ (fun s i => hfreqF a.2 ⟨s, i⟩) j d hd i))
  · apply coefficientFourierProduct_mass_le cD cF hmassD
    simpa only [NNReal.coe_one, mul_one] using hmassF
  · intro x
    have hD := coefficientCover_density_approximation U cover _ frequencyD cD happD
    have hF (y : CoefficientTorus (K := LayerSamplerVariables G I n B) U) : ‖f (coefficientAmbientTorus U y) - coefficientTorusFourierSum U fF cF y‖ ≤ η := by
      simpa only [coefficientAmbientTorus_character, coefficientTorusFourierSum, fF] using
        happF (coefficientAmbientTorus U y)
    exact (coefficientFourierProduct_approximation U _ (fun y => f (coefficientAmbientTorus U y))
      fD cD fF cF hD (fun y => hfb _) hF x).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hmassD hη.le))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CanonicalConstantDensityBound
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Module Submodule
open scoped BigOperators

noncomputable def earlyConstantDensityCap (a n : ℕ) (R V : ℝ) : ℝ :=
  V * (R / 4)⁻¹ ^ a * (8 * (probabilityProfileLipschitz : ℝ) / (R / 4)) ^ n

theorem earlyConstantDensityCap_nonneg (a n : ℕ) {R V : ℝ} (hR : 0 < R) (hV : 0 ≤ V) :
    0 ≤ earlyConstantDensityCap a n R V := by
  unfold earlyConstantDensityCap
  positivity

theorem canonicalMixedDensity_constant_cap {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
    (hb : span ℤ (Set.range b) = projectedIntegerLattice W) (o : OrthonormalBasis I ℝ W)
    {R V : ℝ} (hR : 0 < R) (hV : 0 ≤ V) (hv : mixedDensityCovolumeRatio W b ≤ V)
    (y : W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) :
    canonicalMixedDensity W b hb o (fun _ => 0) (fun _ => R / 4)
        (latticeConstantMass W b (fun _ => R / 4) (fun _ => div_pos hR (by norm_num))) y ≤
      earlyConstantDensityCap (Fintype.card I) n R V := by
  have hvolume : ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) ≤
      V * ∏ i, (basisAxisScale b i : ℝ) :=
    (div_le_iff₀ (Finset.prod_pos (fun i _ => basisAxisScale_cast_pos b i))).mp hv
  have hbound (x : W × (Fin n → ℤ)) :
      ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) *
        orthonormalMixedDensity o (fun _ => 0) (fun _ => R / 4)
          (latticeConstantMass W b (fun _ => R / 4) (fun _ => div_pos hR (by norm_num))) x ≤
        earlyConstantDensityCap (Fintype.card I) n R V := by
    change ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) *
      constantCoefficientDensity (fun _ : I => R / 4) (fun i => (basisAxisScale b i : ℝ))
        (fun _ => R / 4) (basisAxisScale_cast_pos b) (fun _ => div_pos hR (by norm_num))
        ((orthonormalMixedChart o).symm x) ≤ _
    have hc := constantCoefficientDensity_cap (fun _ : I => R / 4)
      (fun _ => div_pos hR (by norm_num)) (fun i => (basisAxisScale b i : ℝ))
      (fun _ => R / 4) (basisAxisScale_cast_pos b) (fun _ => div_pos hR (by norm_num))
      hV hvolume ((orthonormalMixedChart o).symm x)
    exact hc.trans_eq (by simp only [earlyConstantDensityCap, profileWidthFactor,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  exact normalizedQuotientDensity_bound W b hb (standardLatticeSmallBox_isOpen D).measurableSet
    (Set.Subset.rfl) _ (earlyConstantDensityCap_nonneg _ _ hR hV) hbound y

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CenteredAffineCoefficient
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {K V : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (p : ∀ j, VectorPolynomial V ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (p j) d ∈ U j)

noncomputable def centeredAffineCoefficientArray (center : ∀ j, U j) (frame : Option K → V → ℝ) :
    CoefficientArray (K := K) U :=
  affineSampleCoefficientArray U p hm frame - constantCoefficientArray U (fun s => center s.1)

noncomputable def centeredAffineCoefficientTorus (center : ∀ j, U j) (frame : Option K → V → ℝ) :
    CoefficientTorus (K := K) U :=
  QuotientAddGroup.mk' (coefficientIntegerLattice U) (centeredAffineCoefficientArray U p hm center frame)

theorem coefficientRowPolynomial_centered_affine_eval
    (hp : ∀ j, DegreeLE (1 : V → ℕ) (j.val + 1) (p j))
    (center : ∀ j, U j) (frame : Option K → V → ℝ) (j : Fin m) (i : J j) (x : K → ℝ) :
    MvPolynomial.eval x
        (coefficientRowPolynomial U (centeredAffineCoefficientArray U p hm center frame) j i) =
      eval (fun v => frame none v + ∑ k, frame (some k) v * x k) (p j) i - (center j).val i := by
  rw [centeredAffineCoefficientArray, coefficientRowPolynomial_sub, map_sub,
    coefficientRowPolynomial_constant, MvPolynomial.eval_C,
    coefficientRowPolynomial_affine_eval U p hp hm]

end Erdos3.VectorPolynomial

end

end OAI
end

