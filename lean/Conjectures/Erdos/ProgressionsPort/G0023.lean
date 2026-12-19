import Conjectures.Erdos.ProgressionsPort.G0019
import Conjectures.Erdos.ProgressionsPort.G0020

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.PrincipalCoefficientMarginal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators TensorProduct Classical

variable {σ R W Z : Type*} [CommRing R] [AddCommGroup W] [Module R W]
  [AddCommGroup Z] [Module R Z]

def Homogeneous (h : ℕ) (p : VectorPolynomial σ R W) : Prop :=
  ∀ d : σ →₀ ℕ, d.degree ≠ h → coefficients p d = 0

theorem homogeneous_tmul {P : MvPolynomial σ R} {h : ℕ} (hP : P.IsHomogeneous h) (w : W) :
    Homogeneous h (P ⊗ₜ[R] w) := by
  intro d hd
  rw [coefficients_tmul, hP.coeff_eq_zero hd, zero_smul]

theorem homogeneous_support_degree {p : VectorPolynomial σ R W} {h : ℕ}
    (hp : Homogeneous h p) {d : σ →₀ ℕ} (hd : d ∈ (coefficients p).support) : d.degree = h := by
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hd) (hp d hn)

theorem eq_of_homogeneous_tmul (f g : VectorPolynomial σ R W →ₗ[R] Z) (h : ℕ)
    (he : ∀ (P : MvPolynomial σ R), P.IsHomogeneous h → ∀ w, f (P ⊗ₜ[R] w) = g (P ⊗ₜ[R] w))
    {p : VectorPolynomial σ R W} (hp : Homogeneous h p) : f p = g p := by
  have hexp := sum_monomial_coefficients p
  conv_lhs => rw [← hexp]
  conv_rhs => rw [← hexp]
  simp only [Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  exact he (MvPolynomial.monomial d 1)
    (MvPolynomial.isHomogeneous_monomial 1 (homogeneous_support_degree hp hd)) (coefficients p d)

noncomputable def siteEvaluation {ι : Type*} (x : ι → σ → R) :
    VectorPolynomial σ R W →ₗ[R] (ι → W) := LinearMap.pi (fun i => eval (x i))

theorem siteEvaluation_tmul {ι : Type*} (x : ι → σ → R) (P : MvPolynomial σ R) (w : W) :
    siteEvaluation x (P ⊗ₜ[R] w) = fun i => MvPolynomial.eval (x i) P • w := rfl

noncomputable def siteFunctional {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → R) →ₗ[R] (W →ₗ[R] R)) : (ι → W) →ₗ[R] R :=
  ∑ i, (L (Pi.single i 1)).comp (LinearMap.proj i)

theorem siteFunctional_tmul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → R) →ₗ[R] (W →ₗ[R] R)) (z : ι → R) (w : W) :
    siteFunctional L (fun i => z i • w) = L z w := by
  have hz : z = ∑ i, z i • Pi.single i (1 : R) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [hz]
  simp only [siteFunctional, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

theorem curried_nonfactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → σ → R) (Λ : VectorPolynomial σ R W →ₗ[R] R) (h : ℕ)
    (hn : ¬ ∃ M : (ι → W) →ₗ[R] R, ∀ p, Homogeneous h p → Λ p = M (siteEvaluation x p)) :
    ¬ ∃ L : (ι → R) →ₗ[R] (W →ₗ[R] R),
      ∀ P, P.IsHomogeneous h → TensorProduct.curry Λ P = L (fun i => MvPolynomial.eval (x i) P) := by
  rintro ⟨L, hL⟩
  apply hn
  refine ⟨siteFunctional L, ?_⟩
  intro p hp
  apply eq_of_homogeneous_tmul Λ ((siteFunctional L).comp (siteEvaluation x)) h _ hp
  intro P hP w
  have he := congrArg (fun F : W →ₗ[R] R => F w) (hL P hP)
  rw [TensorProduct.curry_apply] at he
  change Λ (P ⊗ₜ[R] w) = siteFunctional L (siteEvaluation x (P ⊗ₜ[R] w))
  rw [siteEvaluation_tmul, siteFunctional_tmul]
  exact he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

variable {I R S W : Type*} [CommRing R] [CommRing S] [AddCommGroup W] [Module R W]

noncomputable def homogeneousPart (h : ℕ) :
    VectorPolynomial I R W →ₗ[R] VectorPolynomial I R W :=
  (MvPolynomial.homogeneousComponent h).rTensor W

theorem homogeneousPart_tmul (h : ℕ) (P : MvPolynomial I R) (w : W) :
    homogeneousPart h (P ⊗ₜ[R] w) = MvPolynomial.homogeneousComponent h P ⊗ₜ[R] w := rfl

theorem coefficients_homogeneousPart (h : ℕ) (p : VectorPolynomial I R W) (d : I →₀ ℕ) :
    coefficients (homogeneousPart h p) d = if d.degree = h then coefficients p d else 0 := by
  classical
  induction p using TensorProduct.inductionOn with
  | tmul P w =>
    rw [homogeneousPart_tmul, coefficients_tmul, MvPolynomial.coeff_homogeneousComponent,
      coefficients_tmul]
    split <;> simp_all
  | add p q hp hq =>
    simp only [map_add, Finsupp.add_apply, hp, hq]
    split <;> simp

theorem homogeneousPart_homogeneous (h : ℕ) (p : VectorPolynomial I R W) :
    Homogeneous h (homogeneousPart h p) := by
  intro d hd
  simp only [coefficients_homogeneousPart, ite_eq_right hd]

theorem homogeneousPart_eq_self {h : ℕ} {p : VectorPolynomial I R W} (hp : Homogeneous h p) :
    homogeneousPart h p = p := by
  apply coefficients.injective
  ext d
  rw [coefficients_homogeneousPart]
  split
  · rfl
  · exact (hp d ‹_›).symm

theorem sub_homogeneousPart_degreeLE {n : ℕ} {p : VectorPolynomial I R W}
    (hp : DegreeLE (1 : I → ℕ) (n + 1) p) :
    DegreeLE (1 : I → ℕ) n (p - homogeneousPart (n + 1) p) := by
  intro d hd
  have hd' : n < d.degree := by
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hd
  simp only [map_sub, Finsupp.sub_apply, coefficients_homogeneousPart]
  by_cases he : d.degree = n + 1
  · simp only [ite_eq_left he, sub_self]
  · have hh : n + 1 < Finsupp.weight (1 : I → ℕ) d := by
      have hh' : n + 1 < d.degree := by omega
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hh'
    simp only [ite_eq_right he, hp d hh, sub_zero]

theorem coordinate_homogeneousPart (f : W →+ S) (h : ℕ) (p : VectorPolynomial I R W) :
    coordinate f (homogeneousPart h p) = MvPolynomial.homogeneousComponent h (coordinate f p) := by
  classical
  ext d
  simp only [coeff_coordinate, coefficients_homogeneousPart, MvPolynomial.coeff_homogeneousComponent]
  split <;> simp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open MeasureTheory

theorem independentProductPMF_marginal {I J X : Type*} [Fintype I] [Fintype J]
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : I → PMF X) (e : J → I) (he : Function.Injective e) :
    (independentProductPMF p).map (fun (x : I → X) (j : J) => x (e j)) =
      independentProductPMF (fun j => p (e j)) := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map (fun (x : I → X) j => x (e j)) _ (by fun_prop)]
  simp only [independentProductPMF, Measure.toPMF_toMeasure]
  exact (finiteProductMarginal_measurePreserving (fun i => (p i).toMeasure) e he).map_eq

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators TensorProduct Classical

theorem linearFunctional_eq_coordinate_sum {J R : Type*} [Fintype J] [CommRing R]
    (L : (J → R) →ₗ[R] R) (w : J → R) :
    L w = ∑ j, L (Pi.single j 1) * w j := by
  have hw : w = ∑ j, w j • Pi.single j (1 : R) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

theorem realPolynomialMass_fin_prod_le {σ : Type*} {h : ℕ}
    (P : Fin h → MvPolynomial σ ℝ) {B : ℝ}
    (hP : ∀ i, realPolynomialMass (P i) ≤ B) :
    realPolynomialMass (∏ i, P i) ≤ B ^ h := by
  apply (realPolynomialMass_prod_le Finset.univ P).trans
  calc
    _ ≤ ∏ _i : Fin h, B := Finset.prod_le_prod₀
      (fun i _ => realPolynomialMass_nonneg (P i)) (fun i _ => hP i)
    _ = B ^ h := by simp

namespace VectorPolynomial

noncomputable def contractedRow {σ J R : Type*} [CommRing R]
    (Λ : VectorPolynomial σ R (J → R) →ₗ[R] R) (P : MvPolynomial σ R) : J → R :=
  fun j => Λ (P ⊗ₜ[R] Pi.single j 1)

theorem contractedRow_apply {σ J R : Type*} [Fintype J] [CommRing R]
    (Λ : VectorPolynomial σ R (J → R) →ₗ[R] R) (P : MvPolynomial σ R) (w : J → R) :
    ∑ j, contractedRow Λ P j * w j = Λ (P ⊗ₜ[R] w) :=
  (linearFunctional_eq_coordinate_sum (TensorProduct.curry Λ P) w).symm

def MonomialRowBound {σ J : Type*}
    (Λ : VectorPolynomial σ ℝ (J → ℝ) →ₗ[ℝ] ℝ) (h : ℕ) (C : ℝ) : Prop :=
  ∀ (d : σ →₀ ℕ), d.degree = h → ∀ j, |Λ (MvPolynomial.monomial d 1 ⊗ₜ[ℝ] Pi.single j 1)| ≤ C

theorem contractedRow_le_mass {σ J : Type*}
    (Λ : VectorPolynomial σ ℝ (J → ℝ) →ₗ[ℝ] ℝ) {P : MvPolynomial σ ℝ} {h : ℕ}
    (hP : P.IsHomogeneous h) {C : ℝ} (hΛ : MonomialRowBound Λ h C) (j : J) :
    |contractedRow Λ P j| ≤ C * realPolynomialMass P :=
  polynomialFunctional_homogeneous_le_mass ((TensorProduct.curry Λ).flip (Pi.single j 1))
    hP (fun d hd => hΛ d hd j)

theorem contractedRow_prod_bound {σ J : Type*}
    (Λ : VectorPolynomial σ ℝ (J → ℝ) →ₗ[ℝ] ℝ) {h : ℕ}
    (P : Fin h → MvPolynomial σ ℝ) (hP : ∀ i, (P i).IsHomogeneous 1)
    {B C : ℝ} (hmass : ∀ i, realPolynomialMass (P i) ≤ B)
    (hC : 0 ≤ C) (hΛ : MonomialRowBound Λ h C) (j : J) :
    |contractedRow Λ (∏ i, P i) j| ≤ C * B ^ h := by
  have hp : (∏ i, P i).IsHomogeneous h := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ P (fun _ => 1) (fun i _ => hP i)
  exact (contractedRow_le_mass Λ hp hΛ j).trans
    (mul_le_mul_of_nonneg_left (realPolynomialMass_fin_prod_le P hmass) hC)

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3

open MeasureTheory ProbabilityTheory

theorem dependentProductPMF_marginal {I J : Type*} [Fintype I] [Fintype J]
    {X : I → Type*} [∀ i, Countable (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)]
    (p : ∀ i, PMF (X i)) (e : J → I) (he : Function.Injective e) :
    (dependentProductPMF p).map (fun (x : ∀ i, X i) (j : J) => x (e j)) =
      dependentProductPMF (fun j => p (e j)) := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map (fun (x : ∀ i, X i) (j : J) => x (e j)) _ (by fun_prop)]
  simp only [dependentProductPMF, Measure.toPMF_toMeasure]
  have hind : iIndepFun (fun i (x : ∀ i, X i) => x i)
      (Measure.pi (fun i => (p i).toMeasure)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hsel := iIndepFun.precomp he hind
  have hm := hsel.map_fun_eq_pi_map (fun j => (measurable_pi_apply (e j)).aemeasurable)
  apply hm.trans
  congr 1
  funext j
  exact (measurePreserving_eval (fun i => (p i).toMeasure) (e j)).map_eq

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators TensorProduct Classical

noncomputable def coefficientFunctional {σ J R : Type*} [Fintype J] [CommRing R]
    (frequency : (σ →₀ ℕ) → J → R) : VectorPolynomial σ R (J → R) →ₗ[R] R :=
  (Finsupp.lsum R (fun d => ∑ j, frequency d j • LinearMap.proj j)).comp coefficients.toLinearMap

theorem coefficientFunctional_monomial {σ J R : Type*} [Fintype J] [CommRing R]
    (frequency : (σ →₀ ℕ) → J → R) (d : σ →₀ ℕ) (w : J → R) :
    coefficientFunctional frequency (monomial d w) = ∑ j, frequency d j * w j := by
  simp only [coefficientFunctional, LinearMap.comp_apply, LinearEquiv.coe_coe,
    coefficients_monomial, Finsupp.lsum_single, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

theorem coefficientFunctional_unit {σ J R : Type*} [Fintype J] [CommRing R]
    (frequency : (σ →₀ ℕ) → J → R) (d : σ →₀ ℕ) (j : J) :
    coefficientFunctional frequency (MvPolynomial.monomial d 1 ⊗ₜ[R] Pi.single j 1) = frequency d j := by
  change coefficientFunctional frequency (monomial d (Pi.single j 1)) = _
  rw [coefficientFunctional_monomial]
  simp [Pi.single_apply]

theorem coefficientFunctional_rowBound {σ J : Type*} [Fintype J]
    (frequency : (σ →₀ ℕ) → J → ℝ) {h : ℕ} {C : ℝ}
    (hfrequency : ∀ d, d.degree = h → ∀ j, |frequency d j| ≤ C) :
    MonomialRowBound (coefficientFunctional frequency) h C := by
  intro d hd j
  rw [coefficientFunctional_unit]
  exact hfrequency d hd j

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

abbrev BoundedCoefficientExponent (K : Type*) (h : ℕ) :=
  {d : K →₀ ℕ // d.degree ≤ h}

noncomputable instance boundedCoefficientExponentFintype (K : Type*) [Fintype K] (h : ℕ) :
    Fintype (BoundedCoefficientExponent K h) := (Finsupp.finite_of_degree_le h).fintype

abbrev CoefficientSlot (K : Type*) (m : ℕ) :=
  Σ j : Fin m, BoundedCoefficientExponent K (j.val + 1)

abbrev CoefficientArray {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) := ∀ s : CoefficientSlot K m, U s.1

noncomputable def coefficientArrayFunctional {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) : CoefficientArray (K := K) U →ₗ[ℝ] ℝ where
  toFun x := ∑ s, ∑ a, (frequency s.1 s.2.val a : ℝ) * (x s).val a
  map_add' x y := by
    simp only [Pi.add_apply, Submodule.coe_add, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_left_comm]

theorem coefficientArrayFunctional_single {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (s : CoefficientSlot K m) (w : U s.1) :
    coefficientArrayFunctional U frequency (Pi.single s w) =
      ∑ a, (frequency s.1 s.2.val a : ℝ) * w.val a := by
  classical
  change (∑ t : CoefficientSlot K m, ∑ a, (frequency t.1 t.2.val a : ℝ) *
    ((Pi.single s w : CoefficientArray (K := K) U) t).val a) = _
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    simp [Pi.single_eq_of_ne hts]
  · simp

theorem coefficientArrayFunctional_eq_zero_iff {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) :
    coefficientArrayFunctional U frequency = 0 ↔
      ∀ (s : CoefficientSlot K m) (w : U s.1), ∑ a, (frequency s.1 s.2.val a : ℝ) * w.val a = 0 := by
  constructor
  · intro hz s w
    have he := DFunLike.congr_fun hz (Pi.single s w)
    simpa only [coefficientArrayFunctional_single, LinearMap.zero_apply] using he
  · intro hz
    apply LinearMap.ext
    intro x
    change (∑ s, ∑ a, (frequency s.1 s.2.val a : ℝ) * (x s).val a) = 0
    exact Finset.sum_eq_zero (fun s _ => hz s (x s))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

theorem exists_homogeneous_monomial_nonzero {K W : Type*}
    [AddCommGroup W] [Module ℝ W]
    (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) {h : ℕ}
    (hnonzero : ∃ p, Homogeneous h p ∧ L p ≠ 0) :
    ∃ d : K →₀ ℕ, d.degree = h ∧ ∃ w : W, L (monomial d w) ≠ 0 := by
  obtain ⟨p, hp, hLp⟩ := hnonzero
  by_contra hn
  push Not at hn
  apply hLp
  rw [← sum_monomial_coefficients p, Finsupp.sum, map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  exact hn d (homogeneous_support_degree hp hd) (coefficients p d)

theorem homogeneous_empty_factorization_iff {K W : Type*}
    [AddCommGroup W] [Module ℝ W]
    (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) (h : ℕ) (site : Empty → K → ℝ) :
    (∃ M : (Empty → W) →ₗ[ℝ] ℝ,
      ∀ p, Homogeneous h p → L p = M (siteEvaluation site p)) ↔
      ∀ p, Homogeneous h p → L p = 0 := by
  constructor
  · rintro ⟨M, hM⟩ p hp
    have he := hM p hp
    rwa [Subsingleton.elim (siteEvaluation site p) 0, map_zero] at he
  · intro hz
    exact ⟨0, fun p hp => by simpa using hz p hp⟩

theorem exists_restricted_coefficient_nonzero {K J : Type*} [Fintype J]
    (W : Submodule ℝ (J → ℝ)) (frequency : (K →₀ ℕ) → J → ℤ) {h : ℕ}
    (hnonzero : ∃ p, Homogeneous h p ∧
      coefficientFunctional (fun d j => (frequency d j : ℝ)) (map W.subtype p) ≠ 0) :
    ∃ d : K →₀ ℕ, d.degree = h ∧ ∃ w : W,
      (∑ j, (frequency d j : ℝ) * w.val j) ≠ 0 := by
  obtain ⟨d, hd, w, hw⟩ := exists_homogeneous_monomial_nonzero
    ((coefficientFunctional (fun d j => (frequency d j : ℝ))).comp (map W.subtype)) hnonzero
  refine ⟨d, hd, w, ?_⟩
  simpa only [LinearMap.comp_apply, map_monomial, Submodule.subtype_apply,
    coefficientFunctional_monomial] using hw

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem boundedCoefficientExponent_card_le {K : Type*} [Fintype K] (h : ℕ) :
    Fintype.card (BoundedCoefficientExponent K h) ≤
      (h + 1) * (Fintype.card K + 1) ^ h := by
  classical
  let code : BoundedCoefficientExponent K h → (Σ n : Fin (h + 1), Fin n.val → K) := fun d =>
    ⟨⟨d.val.toMultiset.toList.length, by
      rw [Multiset.length_toList, Finsupp.card_toMultiset]
      exact Nat.lt_succ_of_le d.property⟩, d.val.toMultiset.toList.get⟩
  have hinj : Function.Injective code := by
    intro d e he
    have hl := congrArg (fun z : Σ n : Fin (h + 1), Fin n.val → K => List.ofFn z.2) he
    change List.ofFn d.val.toMultiset.toList.get = List.ofFn e.val.toMultiset.toList.get at hl
    rw [List.ofFn_get, List.ofFn_get] at hl
    have hm := congrArg (fun l : List K => (l : Multiset K)) hl
    rw [Multiset.coe_toList, Multiset.coe_toList] at hm
    apply Subtype.ext
    ext k
    have hk := congrArg (fun l : Multiset K => l.count k) hm
    simpa only [Finsupp.count_toMultiset] using hk
  have hc := Fintype.card_le_of_injective code hinj
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin] at hc
  calc
    _ ≤ ∑ n : Fin (h + 1), Fintype.card K ^ n.val := hc
    _ ≤ ∑ _n : Fin (h + 1), (Fintype.card K + 1) ^ h := by
      apply Finset.sum_le_sum
      intro n _
      exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ n.isLt))
    _ = _ := by simp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped TensorProduct Classical

def integerCubeWitnessBound (q : ℕ) (H D : ℝ) : ℝ :=
  integerFormMassBound q H D ((q.factorial : ℝ) * D ^ q)
    ((q : ℝ) * (((q.factorial : ℝ) * D ^ (q - 1)) * (1 + H)))

theorem integerCubeWitnessBound_nonneg (q : ℕ) {H D : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D) :
    0 ≤ integerCubeWitnessBound q H D := by
  unfold integerCubeWitnessBound integerFormMassBound
  positivity

theorem integer_coefficient_le_mass {σ : Type*} (P : MvPolynomial σ ℤ) (d : σ →₀ ℕ) :
    |((P.coeff d : ℤ) : ℝ)| ≤ realPolynomialMass (map (Int.castRingHom ℝ) P) := by
  simpa only [coeff_map, Int.coe_castRingHom] using
    realPolynomialMass_coeff_le (map (Int.castRingHom ℝ) P) d

theorem exists_integral_vector_mode_witness {α K W : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup W] [Module ℝ W]
    (root : K → ℤ) (difference : α → K → ℤ) (selection : α → K)
    (hdet : (integerDifferencePivot difference selection).det ≠ 0)
    {H D : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hroot : ∀ k, |(root k : ℝ)| ≤ H) (hdiff : ∀ i k, |(difference i k : ℝ)| ≤ D)
    (Λ : VectorPolynomial (Option K) ℝ W →ₗ[ℝ] ℝ) (h : ℕ)
    (hnonfactor : ¬ ∃ M : (Finset α → W) →ₗ[ℝ] ℝ,
      ∀ p, VectorPolynomial.Homogeneous h p → Λ p = M (VectorPolynomial.siteEvaluation
        (fun s => affineSite (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) s) p)) :
    ∃ forms : List (MvPolynomial (Option K) ℤ), forms.length = h ∧
      (∀ P ∈ forms, P.IsHomogeneous 1 ∧
        realPolynomialMass (map (Int.castRingHom ℝ) P) ≤ integerCubeWitnessBound (Fintype.card α) H D) ∧
      (∀ s : Finset α, ∃ P ∈ forms, eval (affineSite root difference s) P = 0) ∧
      ∃ w : W, Λ ((map (Int.castRingHom ℝ) forms.prod) ⊗ₜ[ℝ] w) ≠ 0 := by
  have hn := VectorPolynomial.curried_nonfactor
    (fun s => affineSite (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) s) Λ h hnonfactor
  obtain ⟨forms, hlen, hforms, hz, hΛ⟩ := exists_bounded_integer_vanishing_product
    root difference selection hdet hH hD hroot hdiff (TensorProduct.curry Λ) h hn
  refine ⟨forms, hlen, hforms, hz, ?_⟩
  by_contra hnone
  apply hΛ
  ext w
  change Λ ((map (Int.castRingHom ℝ) forms.prod) ⊗ₜ[ℝ] w) = 0
  by_contra hw
  exact hnone ⟨w, hw⟩

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators

theorem productBlockExponent_degree {K : Type*} {h : ℕ} (principal : Fin h → K) :
    (productBlockExponent principal).degree = h := by
  simp [productBlockExponent, map_sum, Finsupp.degree_single]

theorem canonicalPrincipalExponent_degree {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (d : D) (b : B d) :
    (canonicalPrincipalExponent (G := G) h d b).degree = h d :=
  productBlockExponent_degree _

def constantCoefficientSlot (K : Type*) (h : ℕ) : BoundedCoefficientExponent K h :=
  ⟨0, by simp⟩

noncomputable def principalCoefficientSlot {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (d : D) (b : B d) :
    BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d) :=
  ⟨canonicalPrincipalExponent h d b, (canonicalPrincipalExponent_degree h d b).le⟩

theorem principalCoefficientSlot_injective {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (d : D) (hd : 0 < h d) :
    Function.Injective (principalCoefficientSlot (G := G) (B := B) h d) := by
  intro b b' he
  exact canonicalPrincipalExponent_injective h d hd (congrArg Subtype.val he)

noncomputable def principalCoefficientSlots {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (d : D) [Fintype (B d)] :
    Finset (BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d)) := by
  classical
  exact Finset.univ.image (principalCoefficientSlot h d)

theorem mem_principalCoefficientSlots {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (d : D) [Fintype (B d)] (e) :
    e ∈ principalCoefficientSlots (G := G) (B := B) h d ↔
      ∃ b, principalCoefficientSlot h d b = e := by
  classical
  simp [principalCoefficientSlots]

theorem principalCoefficientSlots_card {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (d : D) [Fintype (B d)] (hd : 0 < h d) :
    (principalCoefficientSlots (G := G) (B := B) h d).card = Fintype.card (B d) := by
  classical
  exact (Finset.card_image_of_injective _ (principalCoefficientSlot_injective h d hd)).trans
    (Finset.card_univ)

theorem constantCoefficientSlot_not_principal {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (d : D) [Fintype (B d)] (hd : 0 < h d) :
    constantCoefficientSlot (SamplerTupleIndex G B h) (h d) ∉ principalCoefficientSlots h d := by
  intro he
  obtain ⟨b, hb⟩ := (mem_principalCoefficientSlots h d _).mp he
  exact canonicalPrincipalExponent_ne_zero h d hd b (congrArg Subtype.val hb)

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial

noncomputable def principalCoefficientChoice {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (d : D) :
    Option (B d) → BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d)
  | none => constantCoefficientSlot _ _
  | some b => principalCoefficientSlot h d b

theorem principalCoefficientChoice_injective {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (d : D) (hd : 0 < h d) :
    Function.Injective (principalCoefficientChoice (G := G) (B := B) h d) := by
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b =>
      exact False.elim (canonicalPrincipalExponent_ne_zero h d hd b
        (congrArg Subtype.val hxy).symm)
  | some b =>
    cases y with
    | none =>
      exact False.elim (canonicalPrincipalExponent_ne_zero h d hd b
        (congrArg Subtype.val hxy))
    | some b' =>
      exact congrArg some (principalCoefficientSlot_injective h d hd hxy)

theorem principalCoefficientMarginal {D G : Type*} [Fintype D] [Fintype G]
    {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ) (d : D) (hd : 0 < h d)
    (p : BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d) → PMF ℤ) :
    (independentProductPMF p).map (fun a r => a (principalCoefficientChoice h d r)) =
      independentProductPMF (fun r => p (principalCoefficientChoice h d r)) :=
  independentProductPMF_marginal p _ (principalCoefficientChoice_injective h d hd)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialKernelValues
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

variable {σ R S V : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]

noncomputable def eval₂ (x : σ → S) : VectorPolynomial σ R V →ₗ[R] V :=
  TensorProduct.lift ((Algebra.lsmul R R V).toLinearMap.comp (MvPolynomial.aeval x).toLinearMap)

@[simp] theorem eval₂_tmul (x : σ → S) (p : MvPolynomial σ R) (v : V) :
    eval₂ x (p ⊗ₜ[R] v) = MvPolynomial.aeval x p • v := rfl

@[simp] theorem eval₂_monomial (x : σ → S) (α : σ →₀ ℕ) (v : V) :
    eval₂ x (monomial (R := R) α v) = (α.prod fun i n => x i ^ n) • v := by
  simp [monomial, MvPolynomial.aeval_monomial]

theorem eval₂_algebraMap (x : σ → R) (p : VectorPolynomial σ R V) :
    eval₂ (fun i => algebraMap R S (x i)) p = eval x p := by
  have heval (q : MvPolynomial σ R) :
      MvPolynomial.aeval (fun i => algebraMap R S (x i)) q =
        algebraMap R S (MvPolynomial.aeval x q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  induction p using TensorProduct.inductionOn with
  | tmul q v => simp only [eval₂_tmul, eval_tmul, heval, IsScalarTower.algebraMap_smul]
  | add p q hp hq => simp only [map_add, hp, hq]

theorem coordinate_eval₂ (f : V →ₗ[S] S) (x : σ → S) (p : VectorPolynomial σ R V) :
    f (eval₂ x p) = MvPolynomial.eval x (coordinate f.toAddMonoidHom p) := by
  classical
  rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, coordinate_sum, coordinate_monomial,
    eval₂_monomial, MvPolynomial.eval_monomial, map_smul, smul_eq_mul, mul_comm]
  rfl

theorem eval₂_ofCoordinates {ι : Type*} [Fintype ι] (e : Module.Basis ι S V)
    (p : ι → MvPolynomial σ S) (x : σ → S) :
    eval₂ x (ofCoordinates (R := R) e p) =
      e.equivFun.symm (fun i => MvPolynomial.eval x (p i)) := by
  apply e.equivFun.injective
  funext i
  rw [e.equivFun.apply_symm_apply]
  change e.coord i (eval₂ x (ofCoordinates (R := R) e p)) = _
  rw [coordinate_eval₂]
  exact congrArg (MvPolynomial.eval x) (coordinate_ofCoordinates e p i)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

noncomputable def integerRowLinear {J : Type*} [Fintype J] (a : J → ℤ) :
    (J → ℝ) →ₗ[ℝ] ℝ := ∑ j, (a j : ℝ) • LinearMap.proj j

theorem integerRowLinear_apply {J : Type*} [Fintype J] (a : J → ℤ) (w : J → ℝ) :
    integerRowLinear a w = ∑ j, (a j : ℝ) * w j := by
  simp [integerRowLinear]

noncomputable def integerRowPolynomial {I J : Type*} [Fintype J]
    (a : J → ℤ) (p : VectorPolynomial I ℝ (J → ℝ)) : MvPolynomial I ℝ :=
  coordinate (integerRowLinear a).toAddMonoidHom p

theorem integerRowPolynomial_coeff {I J : Type*} [Fintype J]
    (a : J → ℤ) (p : VectorPolynomial I ℝ (J → ℝ)) (α : I →₀ ℕ) :
    (integerRowPolynomial a p).coeff α = ∑ j, (a j : ℝ) * coefficients p α j := by
  simp only [integerRowPolynomial, coeff_coordinate, LinearMap.toAddMonoidHom_coe,
    integerRowLinear_apply]

theorem integerRowPolynomial_eval {I J : Type*} [Fintype J]
    (a : J → ℤ) (p : VectorPolynomial I ℝ (J → ℝ)) (w : I → ℝ) :
    MvPolynomial.eval w (integerRowPolynomial a p) = ∑ j, (a j : ℝ) * eval w p j := by
  have he : eval₂ w p = eval w p := by
    simpa using (eval₂_algebraMap (S := ℝ) w p)
  rw [integerRowPolynomial, ← coordinate_eval₂, he, integerRowLinear_apply]

theorem integerRowPolynomial_homogeneous {I J : Type*} [Fintype J]
    (a : J → ℤ) (p : VectorPolynomial I ℝ (J → ℝ)) {h : ℕ} (hp : Homogeneous h p) :
    (integerRowPolynomial a p).IsHomogeneous h := by
  intro α hα
  by_contra hn
  have hd : α.degree ≠ h := by simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hn
  apply hα
  simp only [integerRowPolynomial_coeff, hp α hd, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero]

theorem integerRowPolynomial_nat_mul {I J : Type*} [Fintype J]
    (a : J → ℤ) (p : VectorPolynomial I ℝ (J → ℝ)) (t : ℕ) :
    integerRowPolynomial (fun j => (t : ℤ) * a j) p =
      MvPolynomial.C (t : ℝ) * integerRowPolynomial a p := by
  ext α
  rw [MvPolynomial.coeff_C_mul]
  simp only [integerRowPolynomial_coeff, Int.cast_mul, Int.cast_natCast, Finset.mul_sum, mul_assoc]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open Module VectorPolynomial

variable {X D E : Type*}

noncomputable def integralBasisPolynomialCoordinates
    (U : Submodule ℝ (D → ℝ)) (b : Basis E ℝ U)
    (p : VectorPolynomial X ℝ (D → ℝ))
    (hmem : ∀ α, coefficients p α ∈ U) : E → MvPolynomial X ℝ :=
  fun e => coordinate (b.coord e).toAddMonoidHom (restrictCoefficients U p hmem)

theorem integralBasisPolynomialCoordinates_weightedDegree
    (U : Submodule ℝ (D → ℝ)) (b : Basis E ℝ U)
    (p : VectorPolynomial X ℝ (D → ℝ))
    (hmem : ∀ α, coefficients p α ∈ U)
    {w : X → ℕ} {d : ℕ} (hp : DegreeLE w d p) (e : E) :
    (integralBasisPolynomialCoordinates U b p hmem e).weightedTotalDegree w ≤ d := by
  apply (scalar_weightedDegree_le_iff w d _).mpr
  intro α hα
  change (b.coord e) (coefficients (restrictCoefficients U p hmem) α) = 0
  have hz : coefficients (restrictCoefficients U p hmem) α = 0 := by
    apply Subtype.ext
    exact (coefficients_restrictCoefficients U p hmem α).trans (hp α hα)
  rw [hz, map_zero]

theorem integralBasisPolynomialCoordinates_totalDegree
    (U : Submodule ℝ (D → ℝ)) (b : Basis E ℝ U)
    (p : VectorPolynomial X ℝ (D → ℝ))
    (hmem : ∀ α, coefficients p α ∈ U)
    {d : ℕ} (hp : DegreeLE (1 : X → ℕ) d p) (e : E) :
    (integralBasisPolynomialCoordinates U b p hmem e).totalDegree ≤ d := by
  simpa only [MvPolynomial.weightedTotalDegree_one] using
    integralBasisPolynomialCoordinates_weightedDegree U b p hmem hp e

theorem eval_integralBasisPolynomialCoordinates [Fintype E]
    (U : Submodule ℝ (D → ℝ)) (b : Basis E ℝ U)
    (M : D → E → ℤ) (hb : ∀ i e, (b e).val i = (M i e : ℝ))
    (p : VectorPolynomial X ℝ (D → ℝ))
    (hmem : ∀ α, coefficients p α ∈ U) (x : X → ℝ) (i : D) :
    eval x p i = ∑ e, (M i e : ℝ) *
      MvPolynomial.eval x (integralBasisPolynomialCoordinates U b p hmem e) := by
  classical
  let q := restrictCoefficients U p hmem
  have heval : eval₂ x q = eval x q := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      (eval₂_algebraMap (S := ℝ) x q)
  have hcoord (e : E) : (b.repr (eval x q)) e =
      MvPolynomial.eval x (integralBasisPolynomialCoordinates U b p hmem e) := by
    change (b.coord e) (eval x q) = _
    rw [← heval]
    exact coordinate_eval₂ (b.coord e) x q
  have hsum := congrArg (fun v : U => v.val i) (b.sum_repr (eval x q))
  have hpval : (eval x q).val i = eval x p i :=
    congrArg (fun v : D → ℝ => v i) (eval_restrictCoefficients U p hmem x)
  rw [hpval] at hsum
  rw [← hsum]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul, hb, hcoord, mul_comm]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators TensorProduct

variable {σ R V : Type*} [Fintype σ]
  [CommRing R] [AddCommGroup V] [Module R V]

noncomputable def linearPolynomial : (σ → V) →ₗ[R] VectorPolynomial σ R V where
  toFun a := ∑ i, monomial (Finsupp.single i 1) (a i)
  map_add' a b := by
    simp only [Pi.add_apply, monomial, TensorProduct.tmul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, monomial, TensorProduct.tmul_smul, Finset.smul_sum, RingHom.id_apply]

@[simp] theorem linearPolynomial_apply (a : σ → V) :
    linearPolynomial (R := R) a = ∑ i, monomial (Finsupp.single i 1) (a i) := rfl

theorem coefficients_linearPolynomial_single (a : σ → V) (i : σ) :
    coefficients (linearPolynomial (R := R) a) (Finsupp.single i 1) = a i := by
  rw [linearPolynomial_apply, map_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · rw [coefficients_monomial, Finsupp.single_eq_same]
  · intro j _ hji
    rw [coefficients_monomial, Finsupp.single_eq_of_ne]
    exact fun h => hji ((Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0)) h.symm)
  · simp

theorem coefficients_linearPolynomial_of_ne (a : σ → V) (α : σ →₀ ℕ)
    (hα : ∀ i, Finsupp.single i 1 ≠ α) : coefficients (linearPolynomial (R := R) a) α = 0 := by
  rw [linearPolynomial_apply, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [coefficients_monomial, Finsupp.single_eq_of_ne (Ne.symm (hα i))]

@[simp] theorem coefficients_linearPolynomial_zero (a : σ → V) :
    coefficients (linearPolynomial (R := R) a) 0 = 0 := by
  apply coefficients_linearPolynomial_of_ne
  intro i h
  have hi := congrArg (fun α : σ →₀ ℕ => α i) h
  simp only [Finsupp.single_eq_same, Finsupp.zero_apply, Nat.one_ne_zero] at hi

theorem eval₂_linearPolynomial {S : Type*} [CommRing S] [Algebra R S]
    [Module S V] [IsScalarTower R S V] (a : σ → V) (t : σ → S) :
    eval₂ t (linearPolynomial (R := R) a) = ∑ i, t i • a i := by
  simp [linearPolynomial_apply, eval₂_monomial]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {σ R S V : Type*} [Finite σ] [CommRing R] [Field S] [Algebra R S]
  [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]

theorem eq_zero_of_eval₂_eq_zero_on_grid
    (length : σ → ℕ) (x : ∀ i, Fin (length i) → S)
    (hinj : ∀ i, Function.Injective (x i))
    {d : ℕ} {p : VectorPolynomial σ R V}
    (hp : DegreeLE (fun _ => 1) d p) (hlen : ∀ i, d < length i)
    (heval : ∀ j : ∀ i, Fin (length i), eval₂ (fun i => x i (j i)) p = 0) :
    p = 0 := by
  classical
  let e := Module.Free.chooseBasis S V
  have hcoord (k : Module.Free.ChooseBasisIndex S V) :
      coordinate (e.coord k).toAddMonoidHom p = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _
      (fun i => Finset.univ.image (x i))
    · intro i
      rw [Finset.card_image_of_injective _ (hinj i), Finset.card_univ,
        Fintype.card_fin]
      exact lt_of_le_of_lt
        ((MvPolynomial.degreeOf_le_totalDegree _ _).trans
          ((degreeLE_one_iff_basis_totalDegree e d p).mp hp k)) (hlen i)
    · intro y hy
      have hy' : ∀ i, ∃ j, x i j = y i := by
        intro i
        simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hy i
      choose j hj using hy'
      have hx : (fun i => x i (j i)) = y := funext hj
      rw [← hx, ← coordinate_eval₂, heval, map_zero]
  apply coefficients.injective
  ext α
  simp only [map_zero, Finsupp.zero_apply]
  apply e.repr.injective
  ext k
  have hk := congrArg (fun polynomial : MvPolynomial σ S => polynomial.coeff α) (hcoord k)
  simpa only [coeff_coordinate, AddMonoidAlgebra.coeff_zero, map_zero,
    Finsupp.zero_apply, LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply] using hk

theorem eq_of_eval₂_eq_on_grid
    (length : σ → ℕ) (x : ∀ i, Fin (length i) → S)
    (hinj : ∀ i, Function.Injective (x i))
    {d : ℕ} {p q : VectorPolynomial σ R V}
    (hp : DegreeLE (fun _ => 1) d p) (hq : DegreeLE (fun _ => 1) d q)
    (hlen : ∀ i, d < length i)
    (heval : ∀ j : ∀ i, Fin (length i),
      eval₂ (fun i => x i (j i)) p = eval₂ (fun i => x i (j i)) q) :
    p = q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval₂_eq_zero_on_grid length x hinj
  · intro α hα
    simp only [map_sub, Finsupp.sub_apply, hp α hα, hq α hα, sub_self]
  · exact hlen
  · intro j
    rw [map_sub, heval j, sub_self]

end Erdos3.VectorPolynomial

end

section

open scoped Matrix

namespace Erdos3

noncomputable def realMatrixPolynomialMap {ι κ σ : Type*} [Fintype κ]
    (A : Matrix ι κ ℚ) :
    VectorPolynomial σ ℚ (κ → ℝ) →ₗ[ℚ] VectorPolynomial σ ℚ (ι → ℝ) :=
  VectorPolynomial.map ((Matrix.mulVecLin (fun i j => (A i j : ℝ))).restrictScalars ℚ)

@[simp] theorem coefficients_realMatrixPolynomialMap {ι κ σ : Type*} [Fintype κ]
    (A : Matrix ι κ ℚ) (v : VectorPolynomial σ ℚ (κ → ℝ)) (α : σ →₀ ℕ) :
    VectorPolynomial.coefficients (realMatrixPolynomialMap A v) α =
      (fun i j => (A i j : ℝ)) *ᵥ VectorPolynomial.coefficients v α := by
  rw [realMatrixPolynomialMap, VectorPolynomial.coefficients_map]
  rfl

theorem degreeLE_realMatrixPolynomialMap {ι κ σ : Type*} [Fintype κ]
    (A : Matrix ι κ ℚ) {w : σ → ℕ} {d : ℕ} {v : VectorPolynomial σ ℚ (κ → ℝ)}
    (hv : VectorPolynomial.DegreeLE w d v) :
    VectorPolynomial.DegreeLE w d (realMatrixPolynomialMap A v) :=
  hv.map _

end Erdos3

end

section

namespace Erdos3

open scoped Matrix
open VectorPolynomial

variable {η κ σ : Type*} [Fintype κ] {ρ : η → Type*}

theorem real_jointMatrix_ker (A : ∀ i, Matrix (ρ i) κ ℚ) :
    LinearMap.ker (Matrix.mulVecLin (fun i j => (jointMatrix A i j : ℝ))) =
      ⨅ i, LinearMap.ker (Matrix.mulVecLin (fun j k => (A i j k : ℝ))) := by
  ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker,
    funext_iff, Pi.zero_apply]
  exact ⟨fun h i j => h ⟨i, j⟩, fun h ij => h ij.1 ij.2⟩

theorem realMatrixPolynomialMap_eq_zero_iff (A : Matrix η κ ℚ)
    (v : VectorPolynomial σ ℚ (κ → ℝ)) :
    realMatrixPolynomialMap A v = 0 ↔
      ∀ α, (fun i j => (A i j : ℝ)) *ᵥ coefficients v α = 0 := by
  constructor
  · intro h α
    have he := congrArg (fun q => coefficients q α) h
    simpa only [coefficients_realMatrixPolynomialMap, map_zero, Finsupp.zero_apply] using he
  · intro h
    apply coefficients.injective
    ext α i
    simpa only [coefficients_realMatrixPolynomialMap, map_zero, Finsupp.zero_apply, Pi.zero_apply]
      using congrFun (h α) i

theorem realMatrixPolynomialMap_joint_eq_zero_iff (A : ∀ i, Matrix (ρ i) κ ℚ)
    (v : VectorPolynomial σ ℚ (κ → ℝ)) :
    realMatrixPolynomialMap (jointMatrix A) v = 0 ↔
      ∀ i, realMatrixPolynomialMap (A i) v = 0 := by
  simp only [realMatrixPolynomialMap_eq_zero_iff]
  constructor
  · intro h i α
    funext j
    exact congrFun (h α) ⟨i, j⟩
  · intro h α
    funext ij
    exact congrFun (h ij.1 α) ij.2

end Erdos3

end

section

namespace Erdos3

namespace VectorPolynomial

theorem eval₂_mem_of_coefficients {σ R S V : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup V]
    [Module R V] [Module S V] [IsScalarTower R S V]
    (U : Submodule S V) (p : VectorPolynomial σ R V)
    (hp : ∀ α, coefficients p α ∈ U) (x : σ → S) : eval₂ x p ∈ U := by
  classical
  rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, eval₂_monomial]
  exact U.sum_mem (fun α _ => U.smul_mem _ (hp α))

end VectorPolynomial

open scoped Matrix
open VectorPolynomial

theorem realMatrixPolynomialMap_eval₂_eq_zero {ι κ σ : Type*} [Fintype κ]
    (A : Matrix ι κ ℚ) (v : VectorPolynomial σ ℚ (κ → ℝ))
    (hv : realMatrixPolynomialMap A v = 0) (x : σ → ℝ) :
    (fun i j => (A i j : ℝ)) *ᵥ eval₂ x v = 0 :=
  eval₂_mem_of_coefficients (LinearMap.ker (Matrix.mulVecLin (fun i j => (A i j : ℝ))))
    v ((realMatrixPolynomialMap_eq_zero_iff A v).mp hv) x

theorem eval₂_mem_real_joint_kernel {η κ σ : Type*} [Fintype κ] {ρ : η → Type*}
    (A : ∀ i, Matrix (ρ i) κ ℚ) (v : VectorPolynomial σ ℚ (κ → ℝ))
    (hv : realMatrixPolynomialMap (jointMatrix A) v = 0) (x : σ → ℝ) :
    eval₂ x v ∈ ⨅ i, LinearMap.ker (Matrix.mulVecLin (fun j k => (A i j k : ℝ))) := by
  simp only [Submodule.mem_iInf]
  intro i
  exact realMatrixPolynomialMap_eval₂_eq_zero (A i) v
    ((realMatrixPolynomialMap_joint_eq_zero_iff A v).mp hv i) x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ExtendedPolynomialValues
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

variable {σ R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

@[simp] theorem lie_monomial (α β : σ →₀ ℕ) (a b : L) :
    ⁅monomial (R := R) α a, monomial (R := R) β b⁆ = monomial (R := R) (α + β) ⁅a, b⁆ := by
  simp only [monomial, LieAlgebra.ExtendScalars.bracket_tmul,
    MvPolynomial.monomial_mul_monomial, one_mul]

noncomputable def evalLie (x : σ → R) : VectorPolynomial σ R L →ₗ⁅R⁆ L where
  toLinearMap := eval x
  map_lie' {p q} := by
    change eval x ⁅p, q⁆ = ⁅eval x p, eval x q⁆
    induction p using TensorProduct.inductionOn with
    | tmul a v =>
      induction q using TensorProduct.inductionOn with
      | tmul b w =>
        simp only [LieAlgebra.ExtendScalars.bracket_tmul, eval_tmul, map_mul,
          smul_lie, lie_smul, smul_smul, mul_comm]
      | add p q hp hq => rw [LieRing.lie_add, map_add, hp, hq, map_add, LieRing.lie_add]
    | add p q hp hq => rw [LieRing.add_lie, map_add, hp, hq, map_add, LieRing.add_lie]

@[simp] theorem evalLie_apply (x : σ → R) (p : VectorPolynomial σ R L) :
    evalLie x p = eval x p := rfl

section Rational

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem eval_lieBCH (x : σ → ℚ) (s : ℕ) (p q : VectorPolynomial σ ℚ L) :
    eval x (lieBCH s p q) = lieBCH s (eval x p) (eval x q) :=
  map_lieBCH (evalLie x) s p q

theorem lowerCentralSeries_eq_bot {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) :
    LieModule.lowerCentralSeries ℚ (VectorPolynomial σ ℚ L) (VectorPolynomial σ ℚ L) s = ⊥ := by
  have hpoly : LieModule.lowerCentralSeries (MvPolynomial σ ℚ)
      (VectorPolynomial σ ℚ L) (VectorPolynomial σ ℚ L) s = ⊥ := by
    rw [LieSubmodule.lowerCentralSeries_tensor_eq_baseChange, hnil, LieSubmodule.baseChange_bot]
  apply SetLike.coe_injective
  change (LieModule.lowerCentralSeries ℚ (VectorPolynomial σ ℚ L)
    (VectorPolynomial σ ℚ L) s : Set (VectorPolynomial σ ℚ L)) = {0}
  rw [LieModule.coe_lowerCentralSeries_eq_int,
    ← LieModule.coe_lowerCentralSeries_eq_int (MvPolynomial σ ℚ)
      (VectorPolynomial σ ℚ L) (VectorPolynomial σ ℚ L) s, hpoly]
  rfl

end Rational
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {σ R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

noncomputable def outsideDownsetIdeal (J : Set (σ →₀ ℕ)) (hJ : IsLowerSet J) :
    LieIdeal R (VectorPolynomial σ R L) :=
  { coefficientSupport Jᶜ with
    lie_mem := by
      classical
      intro p q hq
      change ∀ a, a ∉ Jᶜ → coefficients q a = 0 at hq
      have hq' : ∀ a ∈ J, coefficients q a = 0 := by
        simpa only [Set.mem_compl_iff, not_not] using hq
      rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
      simp only [Finsupp.sum]
      rw [sum_lie_sum]
      apply (coefficientSupport Jᶜ).sum_mem
      intro a _
      apply (coefficientSupport Jᶜ).sum_mem
      intro b hb
      rw [lie_monomial]
      apply monomial_mem_coefficientSupport
      intro hab
      have hle : b ≤ a + b := by
        intro i
        simp only [Finsupp.add_apply]
        omega
      exact (Finsupp.mem_support_iff.mp hb) (hq' b (hJ hle hab)) }

@[simp] theorem mem_outsideDownsetIdeal (J : Set (σ →₀ ℕ)) (hJ : IsLowerSet J)
    (p : VectorPolynomial σ R L) :
    p ∈ outsideDownsetIdeal (R := R) (L := L) J hJ ↔ ∀ a ∈ J, coefficients p a = 0 := by
  change (∀ a, a ∉ Jᶜ → coefficients p a = 0) ↔ _
  simp only [Set.mem_compl_iff, not_not]

theorem outsideDownsetIdeal_union (J K : Set (σ →₀ ℕ))
    (hJ : IsLowerSet J) (hK : IsLowerSet K) :
    outsideDownsetIdeal (R := R) (L := L) (J ∪ K) (hJ.union hK) =
      outsideDownsetIdeal J hJ ⊓ outsideDownsetIdeal K hK := by
  ext p
  simp only [LieSubmodule.mem_inf, mem_outsideDownsetIdeal, Set.mem_union, or_imp,
    forall_and]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

variable {σ R S L : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [LieRing L] [LieAlgebra R L] [LieAlgebra S L] [IsScalarTower R S L]

noncomputable def eval₂Lie (x : σ → S) : VectorPolynomial σ R L →ₗ⁅R⁆ L where
  toLinearMap := eval₂ x
  map_lie' {p q} := by
    change eval₂ x ⁅p, q⁆ = ⁅eval₂ x p, eval₂ x q⁆
    induction p using TensorProduct.inductionOn with
    | tmul a v =>
      induction q using TensorProduct.inductionOn with
      | tmul b w =>
        simp only [LieAlgebra.ExtendScalars.bracket_tmul, eval₂_tmul, map_mul,
          smul_lie, lie_smul, smul_smul, mul_comm]
      | add p q hp hq => rw [LieRing.lie_add, map_add, hp, hq, map_add, LieRing.lie_add]
    | add p q hp hq => rw [LieRing.add_lie, map_add, hp, hq, map_add, LieRing.add_lie]

@[simp] theorem eval₂Lie_apply (x : σ → S) (p : VectorPolynomial σ R L) :
    eval₂Lie (R := R) (L := L) x p = eval₂ x p := rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module

section Values

variable {σ K V : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]

theorem eq_zero_of_eval_zero (p : VectorPolynomial σ K V) (hp : ∀ x : σ → K, eval x p = 0) : p = 0 := by
  let b := Module.Free.chooseBasis K V
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  have hc : coordinate (b.coord i).toAddMonoidHom p = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero, ← coordinate_eval₂]
    have he : eval₂ x p = 0 := by
      simpa using (eval₂_algebraMap (S := K) x p).trans (hp x)
    rw [he, map_zero]
  have h := congrArg (fun polynomial : MvPolynomial σ K => polynomial.coeff α) hc
  simp only [coeff_coordinate, AddMonoidAlgebra.coeff_zero] at h
  change b.repr (coefficients p α) i = 0 at h
  simpa only [map_zero, Finsupp.zero_apply] using h

theorem eval_mem_iff_coefficients (U : Submodule K V) (p : VectorPolynomial σ K V) :
    (∀ x : σ → K, eval x p ∈ U) ↔ ∀ α, coefficients p α ∈ U := by
  constructor
  · intro hp
    have hz : map U.mkQ p = 0 := by
      apply eq_zero_of_eval_zero
      intro x
      rw [eval_map]
      exact (Submodule.Quotient.mk_eq_zero U).mpr (hp x)
    intro α
    apply (Submodule.Quotient.mk_eq_zero U).mp
    change U.mkQ (coefficients p α) = 0
    have hc := congrArg (fun q : VectorPolynomial σ K (V ⧸ U) => coefficients q α) hz
    simpa only [coefficients_map, map_zero, Finsupp.zero_apply] using hc
  · intro hp x
    classical
    rw [← sum_monomial_coefficients p]
    simp only [Finsupp.sum, map_sum, eval_monomial]
    exact U.sum_mem (fun α _ => U.smul_mem _ (hp α))

end Values

section Lie

variable {σ K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

noncomputable def coefficientSubmodule (U : Submodule K L) : Submodule K (VectorPolynomial σ K L) where
  carrier := {p | ∀ α, coefficients p α ∈ U}
  zero_mem' := by intro α; simp
  add_mem' hp hq := by
    intro α
    simpa only [map_add, Finsupp.add_apply] using U.add_mem (hp α) (hq α)
  smul_mem' c p hp := by
    intro α
    simpa only [map_smul, Finsupp.smul_apply] using U.smul_mem c (hp α)

theorem monomial_mem_coefficientSubmodule (U : Submodule K L) (α : σ →₀ ℕ) {v : L} (hv : v ∈ U) :
    monomial (R := K) α v ∈ coefficientSubmodule U := by
  classical
  intro β
  by_cases h : α = β
  · subst β
    simpa only [coefficients_monomial, Finsupp.single_eq_same] using hv
  · simp [h]

noncomputable def coefficientLieSubalgebra (U : LieSubalgebra K L) :
    LieSubalgebra K (VectorPolynomial σ K L) :=
  { coefficientSubmodule U.toSubmodule with
    lie_mem' := by
      intro p q hp hq
      classical
      rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
      simp only [Finsupp.sum]
      rw [sum_lie_sum (coefficients p).support (coefficients q).support
        (fun α => monomial (R := K) α (coefficients p α))
        (fun β => monomial (R := K) β (coefficients q β))]
      apply Submodule.sum_mem
      intro α _
      apply Submodule.sum_mem
      intro β _
      rw [lie_monomial]
      exact monomial_mem_coefficientSubmodule U.toSubmodule _ (U.lie_mem (hp α) (hq β)) }

end Lie

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open VectorPolynomial

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem coefficient_zero_of_squarefreeKernel (p : VectorPolynomial ι ℚ L)
    (hp : p ∈ LinearMap.ker squarefreeCoefficients) (a : ι →₀ ℕ) (ha : SquarefreeExponent a) :
    coefficients p a = 0 :=
  congrFun (LinearMap.mem_ker.mp hp) ⟨a, ha⟩

theorem squarefreeKernel_lie_mem (p q : VectorPolynomial ι ℚ L)
    (hq : q ∈ LinearMap.ker squarefreeCoefficients) :
    ⁅p, q⁆ ∈ LinearMap.ker squarefreeCoefficients := by
  classical
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum]
  rw [sum_lie_sum (coefficients p).support (coefficients q).support
    (fun a => monomial (R := ℚ) a (coefficients p a))
    (fun b => monomial (R := ℚ) b (coefficients q b))]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  rw [lie_monomial]
  by_cases hb : SquarefreeExponent b
  · rw [coefficient_zero_of_squarefreeKernel q hq b hb, lie_zero]
    simpa only [monomial, TensorProduct.tmul_zero] using
      (LinearMap.ker (squarefreeCoefficients (ι := ι) (L := L))).zero_mem
  · exact monomial_mem_squarefreeKernel (a + b) (not_squarefreeExponent_add_right a b hb) _

noncomputable def squarefreePolynomialIdeal : LieIdeal ℚ (VectorPolynomial ι ℚ L) :=
  { LinearMap.ker squarefreeCoefficients with
    lie_mem := fun {p q} hq => squarefreeKernel_lie_mem p q hq }

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {σ R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

noncomputable def weightedDilation (w : σ → ℕ) (r : R) :
    VectorPolynomial σ R V →ₗ[R] VectorPolynomial σ R V where
  toFun p := coefficients.symm (Finsupp.onFinset (coefficients p).support
    (fun α => r ^ Finsupp.weight w α • coefficients p α) (by
      intro α hα
      apply Finsupp.mem_support_iff.mpr
      intro hz
      exact hα (by rw [hz, smul_zero])))
  map_add' p q := by
    apply coefficients.injective
    ext α
    simp only [LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply,
      map_add, Finsupp.add_apply, smul_add]
  map_smul' c p := by
    apply coefficients.injective
    ext α
    simp only [LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply,
      map_smul, Finsupp.smul_apply, RingHom.id_apply]
    exact smul_comm _ _ _

@[simp] theorem coefficients_weightedDilation (w : σ → ℕ) (r : R)
    (p : VectorPolynomial σ R V) (α : σ →₀ ℕ) :
    coefficients (weightedDilation w r p) α = r ^ Finsupp.weight w α • coefficients p α := by
  simp only [weightedDilation, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
    Finsupp.onFinset_apply]

theorem weightedDilation_monomial (w : σ → ℕ) (r : R) (α : σ →₀ ℕ) (v : V) :
    weightedDilation w r (monomial α v) = r ^ Finsupp.weight w α • monomial α v := by
  classical
  apply coefficients.injective
  ext β
  by_cases h : α = β <;> simp [h]

@[simp] theorem weightedDilation_one (w : σ → ℕ) (p : VectorPolynomial σ R V) :
    weightedDilation w 1 p = p := by
  apply coefficients.injective
  ext α
  simp

theorem weightedDilation_mul (w : σ → ℕ) (a b : R) (p : VectorPolynomial σ R V) :
    weightedDilation w (a * b) p = weightedDilation w a (weightedDilation w b p) := by
  apply coefficients.injective
  ext α
  simp only [coefficients_weightedDilation, mul_pow, smul_smul]

theorem weighted_monomial_dilation (w : σ → ℕ) (r : R) (x : σ → R) (α : σ →₀ ℕ) :
    α.prod (fun i n => (r ^ w i * x i) ^ n) =
      r ^ Finsupp.weight w α * α.prod (fun i n => x i ^ n) := by
  classical
  simp only [Finsupp.prod, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.mul_comm _ _

theorem eval_weightedDilation (w : σ → ℕ) (r : R) (x : σ → R)
    (p : VectorPolynomial σ R V) :
    eval x (weightedDilation w r p) = eval (fun i => r ^ w i * x i) p := by
  classical
  rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, weightedDilation_monomial, map_smul, eval_monomial,
    weighted_monomial_dilation, smul_smul]

theorem eval₂_weightedDilation {S : Type*} [CommRing S] [Algebra R S]
    [Module S V] [IsScalarTower R S V]
    (w : σ → ℕ) (r : R) (x : σ → S) (p : VectorPolynomial σ R V) :
    eval₂ x (weightedDilation w r p) =
      eval₂ (fun i => (algebraMap R S r) ^ w i * x i) p := by
  classical
  rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, weightedDilation_monomial, map_smul, eval₂_monomial]
  apply Finset.sum_congr rfl
  intro α _
  rw [weighted_monomial_dilation, ← map_pow (algebraMap R S) r (Finsupp.weight w α),
    mul_smul, IsScalarTower.algebraMap_smul]

section Lie

variable {L : Type*} [LieRing L] [LieAlgebra R L]

theorem weightedDilation_lie (w : σ → ℕ) (r : R) (p q : VectorPolynomial σ R L) :
    weightedDilation w r ⁅p, q⁆ = ⁅weightedDilation w r p, weightedDilation w r q⁆ := by
  classical
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum, map_sum, sum_lie_sum, weightedDilation_monomial,
    lie_monomial, map_add, pow_add]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [smul_lie (r ^ Finsupp.weight w α) (monomial (R := R) α (coefficients p α))
      (r ^ Finsupp.weight w β • monomial (R := R) β (coefficients q β)),
    lie_smul (r ^ Finsupp.weight w β) (monomial (R := R) α (coefficients p α))
      (monomial (R := R) β (coefficients q β)),
    lie_monomial, smul_smul]

noncomputable def weightedDilationLie (w : σ → ℕ) (r : R) :
    VectorPolynomial σ R L →ₗ⁅R⁆ VectorPolynomial σ R L :=
  { weightedDilation w r with map_lie' := by intro p q; exact weightedDilation_lie w r p q }

end Lie
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct BigOperators

variable {σ R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

noncomputable def translate (h : σ → R) : VectorPolynomial σ R V →ₗ[R] VectorPolynomial σ R V :=
  (polynomialTranslate h).toLinearMap.rTensor V

@[simp] theorem translate_tmul (h : σ → R) (p : MvPolynomial σ R) (v : V) :
    translate h (p ⊗ₜ[R] v) = polynomialTranslate h p ⊗ₜ[R] v := rfl

theorem coefficients_translate_monomial (h : σ → R) (α β : σ →₀ ℕ) (v : V) :
    coefficients (translate h (monomial α v)) β =
      (polynomialTranslate h (MvPolynomial.monomial α 1)).coeff β • v := by
  rw [monomial, translate_tmul, coefficients_tmul]

theorem coefficients_translate_sub_monomial (h : σ → R) (α β : σ →₀ ℕ) (v : V) :
    coefficients (translate h (monomial α v) - monomial α v) β =
      (polynomialTranslate h (MvPolynomial.monomial α 1) -
        MvPolynomial.monomial α 1).coeff β • v := by
  rw [monomial, translate_tmul, ← TensorProduct.sub_tmul, coefficients_tmul]

theorem eval_translate (h x : σ → R) (p : VectorPolynomial σ R V) :
    eval x (translate h p) = eval (fun i => x i + h i) p := by
  induction p using TensorProduct.inductionOn with
  | tmul q v =>
    simp only [translate_tmul, eval_tmul]
    congr 1
    rw [polynomialTranslate, MvPolynomial.comp_aeval_apply]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]

theorem map_translate (h : σ → R) (f : V →ₗ[R] W) (p : VectorPolynomial σ R V) :
    map f (translate h p) = translate h (map f p) := by
  induction p using TensorProduct.inductionOn with
  | tmul q v => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

theorem coefficients_translate (h : σ → R) (p : VectorPolynomial σ R V) (α : σ →₀ ℕ) :
    coefficients (translate h p) α = ∑ β ∈ (coefficients p).support,
      (polynomialTranslate h (MvPolynomial.monomial β 1)).coeff α • coefficients p β := by
  conv_lhs => rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, coefficients_translate_monomial]

theorem coefficients_translate_sub (h : σ → R) (p : VectorPolynomial σ R V) (α : σ →₀ ℕ) :
    coefficients (translate h p - p) α = ∑ β ∈ (coefficients p).support,
      (polynomialTranslate h (MvPolynomial.monomial β 1) -
        MvPolynomial.monomial β 1).coeff α • coefficients p β := by
  conv_lhs => rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, ← Finset.sum_sub_distrib,
    Finsupp.finsetSum_apply, coefficients_translate_sub_monomial]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped TensorProduct

variable {σ R S V W : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
  [AddCommGroup W] [Module R W] [Module S W] [IsScalarTower R S W]

theorem eval₂_map (f : V →ₗ[S] W) (x : σ → S) (p : VectorPolynomial σ R V) :
    eval₂ x (map (f.restrictScalars R) p) = f (eval₂ x p) := by
  induction p using TensorProduct.inductionOn with
  | tmul q v =>
    change eval₂ x (q ⊗ₜ[R] f v) = f (eval₂ x (q ⊗ₜ[R] v))
    rw [eval₂_tmul, eval₂_tmul, map_smul]
  | add p q hp hq => simp only [map_add, hp, hq]

section Field

variable {K : Type*} [Field K] [Infinite K] [Algebra R K]
  [Module K V] [IsScalarTower R K V]

theorem eq_zero_of_eval₂_zero (p : VectorPolynomial σ R V) (hp : ∀ x : σ → K, eval₂ x p = 0) :
    p = 0 := by
  let b := Module.Free.chooseBasis K V
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  have hc : coordinate (b.coord i).toAddMonoidHom p = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero, ← coordinate_eval₂, hp, map_zero]
  have h := congrArg (fun polynomial : MvPolynomial σ K => polynomial.coeff α) hc
  simp only [coeff_coordinate, AddMonoidAlgebra.coeff_zero] at h
  change b.repr (coefficients p α) i = 0 at h
  simpa only [map_zero, Finsupp.zero_apply] using h

theorem eval₂_mem_iff_coefficients (U : Submodule K V) (p : VectorPolynomial σ R V) :
    (∀ x : σ → K, eval₂ x p ∈ U) ↔ ∀ α, coefficients p α ∈ U := by
  constructor
  · intro hp
    have hz : map (U.mkQ.restrictScalars R) p = 0 := by
      apply eq_zero_of_eval₂_zero (K := K)
      intro x
      rw [eval₂_map]
      exact (Submodule.Quotient.mk_eq_zero U).mpr (hp x)
    intro α
    apply (Submodule.Quotient.mk_eq_zero U).mp
    change U.mkQ (coefficients p α) = 0
    have hc := congrArg (fun q : VectorPolynomial σ R (V ⧸ U) => coefficients q α) hz
    simpa only [coefficients_map, LinearMap.restrictScalars_apply, map_zero, Finsupp.zero_apply] using hc
  · intro hp x
    classical
    rw [← sum_monomial_coefficients p]
    simp only [Finsupp.sum, map_sum, eval₂_monomial]
    exact U.sum_mem (fun α _ => U.smul_mem _ (hp α))

end Field

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SquarefreePolynomialQuotient
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L]

abbrev SquarefreePolynomial (ι L : Type*) [LieRing L] [LieAlgebra ℚ L] :=
  VectorPolynomial ι ℚ L ⧸ (squarefreePolynomialIdeal (ι := ι) (L := L))

noncomputable def squarefreeMk : VectorPolynomial ι ℚ L →ₗ⁅ℚ⁆ SquarefreePolynomial ι L :=
  lieQuotientMap squarefreePolynomialIdeal

theorem squarefreeMk_surjective : Function.Surjective (squarefreeMk (ι := ι) (L := L)) :=
  lieQuotientMap_surjective _

theorem squarefreeMk_monomial_zero (a : ι →₀ ℕ) (ha : ¬SquarefreeExponent a) (v : L) :
    squarefreeMk (monomial a v) = (0 : SquarefreePolynomial ι L) :=
  (lieQuotientMap_eq_zero _ _).mpr (monomial_mem_squarefreeKernel a ha v)

noncomputable def squarefreeMonomial (a : SquarefreeIndex ι) : L →ₗ[ℚ] SquarefreePolynomial ι L where
  toFun v := squarefreeMk (monomial a.val v)
  map_add' v w := by simp only [monomial, TensorProduct.tmul_add, map_add]
  map_smul' r v := by simp only [monomial, TensorProduct.tmul_smul, map_smul, RingHom.id_apply]

theorem squarefreeMonomial_apply (a : SquarefreeIndex ι) (v : L) :
    squarefreeMonomial a v = squarefreeMk (monomial a.val v) := rfl

noncomputable def squarefreePolynomialEquiv [Fintype ι] :
    SquarefreePolynomial ι L ≃ₗ[ℚ] (SquarefreeIndex ι → L) :=
  LinearMap.quotKerEquivOfSurjective (squarefreeCoefficients (ι := ι) (L := L))
    (squarefreeCoefficients_surjective (ι := ι) (L := L))

@[simp] theorem squarefreePolynomialEquiv_mk [Fintype ι] (p : VectorPolynomial ι ℚ L) :
    squarefreePolynomialEquiv (squarefreeMk p) = squarefreeCoefficients p := rfl

theorem squarefreePolynomialEquiv_monomial_self [Fintype ι] (a : SquarefreeIndex ι) (v : L) :
    squarefreePolynomialEquiv (squarefreeMonomial a v) a = v :=
  squarefreeCoefficients_monomial_self a v

theorem squarefreePolynomialEquiv_monomial_ne [Fintype ι]
    (a b : SquarefreeIndex ι) (hab : a ≠ b) (v : L) :
    squarefreePolynomialEquiv (squarefreeMonomial a v) b = 0 :=
  squarefreeCoefficients_monomial_ne a b hab v

theorem sum_squarefreeMonomial [Fintype ι] (x : SquarefreePolynomial ι L) :
    (∑ a : SquarefreeIndex ι, squarefreeMonomial a (squarefreePolynomialEquiv x a)) = x := by
  classical
  apply squarefreePolynomialEquiv.injective
  ext b
  simp only [map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single b]
  · exact squarefreePolynomialEquiv_monomial_self b _
  · intro a _ h
    exact squarefreePolynomialEquiv_monomial_ne a b h _
  · simp

theorem squarefreePolynomial_lowerCentralSeries_eq_bot {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) :
    LieModule.lowerCentralSeries ℚ (SquarefreePolynomial ι L) (SquarefreePolynomial ι L) s = ⊥ :=
  lie_quotient_lowerCentralSeries_eq_bot (VectorPolynomial.lowerCentralSeries_eq_bot hnil) _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SelectedCoefficientEvaluation
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]

noncomputable def splitFreeColumns (B : (J → ℝ) →L[ℝ] (I → ℝ))
    (C : (N → ℝ) →L[ℝ] (I → ℝ)) : (J ⊕ N → ℝ) →L[ℝ] (I → ℝ) :=
  B.comp (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)) +
    C.comp (ContinuousLinearMap.pi fun n => ContinuousLinearMap.proj (.inr n))

omit [Fintype I] [Fintype J] [Fintype N] in
theorem splitFreeColumns_apply (B : (J → ℝ) →L[ℝ] (I → ℝ))
    (C : (N → ℝ) →L[ℝ] (I → ℝ)) (y : J ⊕ N → ℝ) :
    splitFreeColumns B C y = B (fun j => y (.inl j)) + C (fun n => y (.inr n)) := rfl

noncomputable def splitFreeProfile (f : (J → ℝ) × (I → ℝ) → ℝ)
    (g : (N → ℝ) → ℝ) (p : (J ⊕ N → ℝ) × (I → ℝ)) : ℝ :=
  f ((fun j => p.1 (.inl j)), p.2) * g (fun n => p.1 (.inr n))

omit [Fintype I] [Fintype J] [Fintype N] in
theorem splitFreeProfile_continuous {f : (J → ℝ) × (I → ℝ) → ℝ}
    {g : (N → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (splitFreeProfile f g) := by
  unfold splitFreeProfile
  fun_prop

omit [Fintype I] [Fintype J] [Fintype N] in
theorem splitFreeProfile_nonneg {f : (J → ℝ) × (I → ℝ) → ℝ}
    {g : (N → ℝ) → ℝ} (hf : ∀ p, 0 ≤ f p) (hg : ∀ n, 0 ≤ g n) (p) :
    0 ≤ splitFreeProfile f g p := mul_nonneg (hf _) (hg _)

theorem splitFreeProfile_zero_outside {f : (J → ℝ) × (I → ℝ) → ℝ}
    {g : (N → ℝ) → ℝ} {R S : ℝ}
    (hf : ∀ p, R < ‖p‖ → f p = 0) (hg : ∀ n, S < ‖n‖ → g n = 0)
    (p : (J ⊕ N → ℝ) × (I → ℝ)) (hp : max R S < ‖p‖) :
    splitFreeProfile f g p = 0 := by
  let y : J → ℝ := fun j => p.1 (.inl j)
  let n : N → ℝ := fun n => p.1 (.inr n)
  by_cases hy : R < ‖(y, p.2)‖
  · exact mul_eq_zero_of_left (hf _ hy) _
  · have hn : S < ‖n‖ := by
      by_contra! hn
      have hy' : ‖(y, p.2)‖ ≤ R := le_of_not_gt hy
      have hnorm : ‖p‖ ≤ max R S := by
        rw [Prod.norm_def]
        apply max_le
        · rw [← splitCoordinates_norm p.1, Prod.norm_def]
          exact max_le ((norm_fst_le (y, p.2)).trans (hy'.trans (le_max_left _ _)))
            (hn.trans (le_max_right _ _))
        · exact (norm_snd_le (y, p.2)).trans (hy'.trans (le_max_left _ _))
      exact (not_le_of_gt hp) hnorm
    exact mul_eq_zero_of_right _ (hg _ hn)

theorem splitFreeProfile_slice_integrable (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) (C : (N → ℝ) →L[ℝ] (I → ℝ))
    {f : (J → ℝ) × (I → ℝ) → ℝ} {g : (N → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) {R S : ℝ}
    (hfs : ∀ p, R < ‖p‖ → f p = 0) (hgs : ∀ n, S < ‖n‖ → g n = 0)
    (v : I → ℝ) :
    Integrable (fun p : (J → ℝ) × (N → ℝ) =>
      f (p.1, A.symm (v - (B p.1 + C p.2))) * g p.2) := by
  have hc : Continuous (fun p : (J → ℝ) × (N → ℝ) =>
      f (p.1, A.symm (v - (B p.1 + C p.2))) * g p.2) := by fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : (J → ℝ) × (N → ℝ)) (max R S))
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  apply hp
  have heq : ‖Sum.elim p.1 p.2‖ = ‖p‖ := (splitCoordinates_norm (Sum.elim p.1 p.2)).symm
  have hz := splitFreeProfile_zero_outside hfs hgs
    (Sum.elim p.1 p.2, A.symm (v - (B p.1 + C p.2)))
    (h.trans_le (heq ▸ norm_fst_le
      (Sum.elim p.1 p.2, A.symm (v - (B p.1 + C p.2)))))
  exact hz

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

variable {I J N : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]

theorem normalizedIntegerColumns_entry (B : Matrix I J ℤ) (T : J → ℝ) (P : I → ℝ)
    (i : I) (j : J) : normalizedIntegerColumns B T P i j = (P i)⁻¹ * B i j * T j := by
  simp [normalizedIntegerColumns, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem normalizedIntegerColumns_fromCols (B : Matrix I J ℤ) (C : Matrix I N ℤ)
    (T : J → ℝ) (Q : N → ℝ) (P : I → ℝ) :
    normalizedIntegerColumns (Matrix.fromCols B C) (Sum.elim T Q) P =
      Matrix.fromCols (normalizedIntegerColumns B T P) (normalizedIntegerColumns C Q P) := by
  ext i k
  cases k <;> simp [normalizedIntegerColumns_entry]

omit [DecidableEq I] [DecidableEq J] [DecidableEq N] in
theorem matrixSupCLM_fromCols (B : Matrix I J ℝ) (C : Matrix I N ℝ) :
    matrixSupCLM (Matrix.fromCols B C) = splitFreeColumns (matrixSupCLM B) (matrixSupCLM C) := by
  apply ContinuousLinearMap.ext
  intro y
  rw [matrixSupCLM_apply, splitFreeColumns_apply, matrixSupCLM_apply, matrixSupCLM_apply]
  exact Matrix.fromCols_mulVec B C y

theorem normalizedIntegerColumns_split (B : Matrix I J ℤ) (C : Matrix I N ℤ)
    (T : J → ℝ) (Q : N → ℝ) (P : I → ℝ) :
    matrixSupCLM (normalizedIntegerColumns (Matrix.fromCols B C) (Sum.elim T Q) P) =
      splitFreeColumns (matrixSupCLM (normalizedIntegerColumns B T P))
        (matrixSupCLM (normalizedIntegerColumns C Q P)) := by
  rw [normalizedIntegerColumns_fromCols, matrixSupCLM_fromCols]

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]

theorem splitFreeCoordinates_norm_le (p : (J ⊕ N → ℝ) × (I → ℝ)) :
    ‖((fun j => p.1 (.inl j)), p.2)‖ ≤ ‖p‖ ∧
      ‖fun n => p.1 (.inr n)‖ ≤ ‖p‖ := by
  have hleft : ‖fun j => p.1 (.inl j)‖ ≤ ‖p.1‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => norm_le_pi_norm p.1 (.inl j)
  have hright : ‖fun n => p.1 (.inr n)‖ ≤ ‖p.1‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun n => norm_le_pi_norm p.1 (.inr n)
  refine ⟨?_, hright.trans (norm_fst_le p)⟩
  rw [Prod.norm_def]
  exact max_le (hleft.trans (norm_fst_le p)) (norm_snd_le p)

theorem splitFreeProfile_lipschitz {f : (J → ℝ) × (I → ℝ) → ℝ}
    {g : (N → ℝ) → ℝ} {Kf Kg Hf Hg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfcap : ∀ p, ‖f p‖ ≤ Hf) (hgcap : ∀ n, ‖g n‖ ≤ Hg) :
    LipschitzWith (Hf * Kg + Hg * Kf) (splitFreeProfile f g) := by
  let F := fun p : (J ⊕ N → ℝ) × (I → ℝ) => f ((fun j => p.1 (.inl j)), p.2)
  let G := fun p : (J ⊕ N → ℝ) × (I → ℝ) => g (fun n => p.1 (.inr n))
  have hkernel : LipschitzWith 1 (fun p : (J ⊕ N → ℝ) × (I → ℝ) =>
      ((fun j => p.1 (.inl j)), p.2)) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact (splitFreeCoordinates_norm_le (p - q)).1
  have hnonkernel : LipschitzWith 1 (fun p : (J ⊕ N → ℝ) × (I → ℝ) =>
      fun n => p.1 (.inr n)) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact (splitFreeCoordinates_norm_le (p - q)).2
  have hF : LipschitzWith Kf F := by simpa only [mul_one, Function.comp_def] using hf.comp hkernel
  have hG : LipschitzWith Kg G := by simpa only [mul_one, Function.comp_def] using hg.comp hnonkernel
  apply LipschitzWith.of_dist_le_mul
  intro p q
  change dist (F p * G p) (F q * G q) ≤ _
  rw [dist_eq_norm]
  have heq : F p * G p - F q * G q = F p * (G p - G q) + (F p - F q) * G q := by ring
  rw [heq]
  calc
    _ ≤ ‖F p * (G p - G q)‖ + ‖(F p - F q) * G q‖ := norm_add_le _ _
    _ = ‖F p‖ * ‖G p - G q‖ + ‖F p - F q‖ * ‖G q‖ := by rw [norm_mul, norm_mul]
    _ ≤ Hf * (Kg * dist p q) + (Kf * dist p q) * Hg := by
      apply add_le_add
      · exact mul_le_mul (hfcap _) (by simpa only [dist_eq_norm] using hG.dist_le_mul p q)
          (norm_nonneg _) Hf.coe_nonneg
      · exact mul_le_mul (by simpa only [dist_eq_norm] using hF.dist_le_mul p q) (hgcap _)
          (norm_nonneg _) (mul_nonneg Kf.coe_nonneg dist_nonneg)
    _ = _ := by push_cast; ring

end Erdos3

end

section

namespace Erdos3

theorem normalizedIntegerColumns_entry_div {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (T : J → ℝ) (P : I → ℝ) (i : I) (j : J) :
    normalizedIntegerColumns A T P i j = (A i j : ℝ) * T j / P i := by
  rw [normalizedIntegerColumns_entry]
  simp only [div_eq_mul_inv]
  ring

theorem normalizedIntegerColumns_entry_bound {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (T : J → ℝ) {H C : ℝ}
    (hH : 0 < H) (hT : ∀ j, 0 ≤ T j) (hA : ∀ i j, |(A i j : ℝ)| * T j ≤ C * H) :
    ∀ i j, |normalizedIntegerColumns A T (fun _ => H) i j| ≤ C := by
  intro i j
  rw [normalizedIntegerColumns_entry_div, abs_div, abs_mul, abs_of_nonneg (hT j), abs_of_pos hH]
  exact (div_le_iff₀ hH).mpr (hA i j)

theorem normalizedIntegerColumns_norm_bound {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (T : J → ℝ) {H C : ℝ}
    (hH : 0 < H) (hC : 0 ≤ C) (hT : ∀ j, 0 ≤ T j)
    (hA : ∀ i j, |(A i j : ℝ)| * T j ≤ C * H) :
    ‖matrixSupCLM (normalizedIntegerColumns A T (fun _ => H))‖ ≤ Fintype.card J * C :=
  matrixSupCLM_norm_le _ hC (normalizedIntegerColumns_entry_bound A T hH hT hA)

theorem normalizedIntegerColumns_displacement {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (T : J → ℝ) {H C R : ℝ}
    (hH : 0 < H) (hC : 0 ≤ C) (_hR : 0 ≤ R) (hT : ∀ j, 0 ≤ T j)
    (hA : ∀ i j, |(A i j : ℝ)| * T j ≤ C * H)
    (g : (J → ℝ) → ℝ) (hg : ∀ x, R < ‖x‖ → g x = 0) :
    ∀ x, g x ≠ 0 → ‖matrixSupCLM (normalizedIntegerColumns A T (fun _ => H)) x‖ ≤
      Fintype.card J * C * R := by
  intro x hx
  have hnorm : ‖x‖ ≤ R := le_of_not_gt (fun h => hx (hg x h))
  exact (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_mul (normalizedIntegerColumns_norm_bound A T hH hC hT hA) hnorm
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal ContDiff BigOperators

noncomputable def smoothSplitProfile (J I : Type*) [Fintype J] [Fintype I]
    (p : (J → ℝ) × (I → ℝ)) : ℝ :=
  smoothProductProfile J p.1 * smoothProductProfile I p.2

theorem smoothSplitProfile_join (J I : Type*) [Fintype J] [Fintype I]
    (p : (J → ℝ) × (I → ℝ)) :
    smoothSplitProfile J I p = smoothProductProfile (J ⊕ I) (Sum.elim p.1 p.2) :=
  (smoothProductProfile_sum J I p.1 p.2).symm

theorem smoothSplitProfile_contDiff (J I : Type*) [Fintype J] [Fintype I] :
    ContDiff ℝ ∞ (smoothSplitProfile J I) :=
  ((smoothProductProfile_contDiff J).comp contDiff_fst).mul
    ((smoothProductProfile_contDiff I).comp contDiff_snd)

theorem smoothSplitProfile_range (J I : Type*) [Fintype J] [Fintype I]
    (p : (J → ℝ) × (I → ℝ)) :
    0 ≤ smoothSplitProfile J I p ∧ smoothSplitProfile J I p ≤ 1 := by
  rw [smoothSplitProfile_join]
  exact smoothProductProfile_range _ _

theorem smoothSplitProfile_norm_le (J I : Type*) [Fintype J] [Fintype I]
    (p : (J → ℝ) × (I → ℝ)) : ‖smoothSplitProfile J I p‖ ≤ 1 := by
  rw [smoothSplitProfile_join]
  exact smoothProductProfile_norm_le _ _

theorem sumElim_norm {J I : Type*} [Fintype J] [Fintype I]
    (p : (J → ℝ) × (I → ℝ)) : ‖Sum.elim p.1 p.2‖ = ‖p‖ :=
  (splitCoordinates_norm (Sum.elim p.1 p.2)).symm

theorem smoothSplitProfile_zero_outside (J I : Type*) [Fintype J] [Fintype I]
    (p : (J → ℝ) × (I → ℝ)) (hp : 1 < ‖p‖) : smoothSplitProfile J I p = 0 := by
  rw [smoothSplitProfile_join]
  exact smoothProductProfile_zero_outside _ _ (by rwa [sumElim_norm])

theorem smoothSplitProfile_integral (J I : Type*) [Fintype J] [Fintype I] :
    (∫ p, smoothSplitProfile J I p) = 1 := by
  change (∫ p : (J → ℝ) × (I → ℝ), smoothProductProfile J p.1 * smoothProductProfile I p.2
    ∂(volume.prod volume)) = 1
  rw [integral_prod_mul, smoothProductProfile_integral, smoothProductProfile_integral, one_mul]

theorem smoothSplitProfile_lipschitz (J I : Type*) [Fintype J] [Fintype I] :
    LipschitzWith ((Fintype.card J + Fintype.card I) * probabilityProfileLipschitz)
      (smoothSplitProfile J I) := by
  have hj : LipschitzWith 1 (fun p : (J → ℝ) × (I → ℝ) => Sum.elim p.1 p.2) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have he : Sum.elim p.1 p.2 - Sum.elim q.1 q.2 = Sum.elim (p-q).1 (p-q).2 := by
      funext k
      cases k <;> rfl
    rw [he, sumElim_norm]
  have h := (smoothProductProfile_lipschitz (J ⊕ I)).comp hj
  simpa only [mul_one, Fintype.card_sum, Nat.cast_add, Function.comp_def,
    ← smoothSplitProfile_join] using h

theorem splitFreeProfile_smooth (J I N : Type*) [Fintype J] [Fintype I] [Fintype N] :
    splitFreeProfile (smoothSplitProfile J I) (smoothProductProfile N) =
      smoothSplitProfile (J ⊕ N) I := by
  funext p
  have h := smoothProductProfile_sum J N (fun j => p.1 (.inl j)) (fun n => p.1 (.inr n))
  have he : Sum.elim (fun j => p.1 (.inl j)) (fun n => p.1 (.inr n)) = p.1 := by
    funext k
    cases k <;> rfl
  rw [he] at h
  simp only [splitFreeProfile, smoothSplitProfile, h]
  ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def selectedFreeFirstEquiv {I J : Type*} [Fintype I] (s : I ↪ J) :
    UnselectedColumn s ⊕ I ≃ J :=
  (Equiv.sumComm _ _).trans (selectedColumnEquiv s)

noncomputable def selectedCoefficientEquiv {I J : Type*} [Fintype I]
    (s : I ↪ J) (R : Type*) : (UnselectedColumn s → R) × (I → R) ≃ (J → R) :=
  (Equiv.sumPiEquivProdPi (fun _ : UnselectedColumn s ⊕ I => R)).symm.trans
    (Equiv.arrowCongr (selectedFreeFirstEquiv s) (Equiv.refl R))

theorem selectedCoefficientEquiv_apply {I J R : Type*} [Fintype I]
    (s : I ↪ J) (p : (UnselectedColumn s → R) × (I → R)) (j : J) :
    selectedCoefficientEquiv s R p j =
      Sum.elim p.1 p.2 ((selectedFreeFirstEquiv s).symm j) := rfl

theorem selectedCoefficientEquiv_norm {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (p : (UnselectedColumn s → ℝ) × (I → ℝ)) :
    ‖selectedCoefficientEquiv s ℝ p‖ = ‖p‖ := by
  change ‖(Sum.elim p.1 p.2) ∘ (selectedFreeFirstEquiv s).symm‖ = _
  exact ((selectedFreeFirstEquiv s).symm.surjective.pi_norm_comp (Sum.elim p.1 p.2)).trans
    (sumElim_norm p)

theorem selectedCoefficientEquiv_lipschitz {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) : LipschitzWith 1 (selectedCoefficientEquiv s ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have he : selectedCoefficientEquiv s ℝ p - selectedCoefficientEquiv s ℝ q =
      selectedCoefficientEquiv s ℝ (p - q) := by
    funext j
    simp only [Pi.sub_apply, selectedCoefficientEquiv_apply]
    cases (selectedFreeFirstEquiv s).symm j <;> rfl
  rw [he, selectedCoefficientEquiv_norm]

noncomputable def selectedCoefficientProfile {I J : Type*} [Fintype I]
    (s : I ↪ J) (f : (J → ℝ) → ℝ) : (UnselectedColumn s → ℝ) × (I → ℝ) → ℝ :=
  f ∘ selectedCoefficientEquiv s ℝ

theorem selectedCoefficientProfile_nonneg {I J : Type*} [Fintype I]
    (s : I ↪ J) {f : (J → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∀ p, 0 ≤ selectedCoefficientProfile s f p := fun p => hf (selectedCoefficientEquiv s ℝ p)

theorem selectedCoefficientProfile_norm_le {I J : Type*} [Fintype I]
    (s : I ↪ J) {f : (J → ℝ) → ℝ} {H : ℝ} (hf : ∀ x, ‖f x‖ ≤ H) :
    ∀ p, ‖selectedCoefficientProfile s f p‖ ≤ H := fun p => hf (selectedCoefficientEquiv s ℝ p)

theorem selectedCoefficientProfile_lipschitz {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) {f : (J → ℝ) → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K (selectedCoefficientProfile s f) := by
  simpa only [mul_one, selectedCoefficientProfile] using hf.comp (selectedCoefficientEquiv_lipschitz s)

theorem selectedCoefficientProfile_zero_outside {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) {f : (J → ℝ) → ℝ} {R : ℝ}
    (hf : ∀ x, R < ‖x‖ → f x = 0) :
    ∀ p, R < ‖p‖ → selectedCoefficientProfile s f p = 0 := by
  intro p hp
  exact hf _ (by rwa [selectedCoefficientEquiv_norm])

theorem selectedCoefficientProfile_integral {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (f : (J → ℝ) → ℝ) :
    (∫ p, selectedCoefficientProfile s f p) = ∫ x, f x := by
  let e := selectedFreeFirstEquiv s
  have hsum := (volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : UnselectedColumn s ⊕ I => ℝ)).integral_comp
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : UnselectedColumn s ⊕ I => ℝ)).symm.measurableEmbedding
    (fun z => f (z ∘ e.symm))
  have hpi := (volume_measurePreserving_piCongrLeft (fun _ : J => ℝ) e).integral_comp
    (MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e).measurableEmbedding f
  apply hsum.trans
  simpa only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft',
    Equiv.coe_fn_symm_mk, eq_rec_constant, Function.comp_def] using hpi

end Erdos3

end

section

namespace Erdos3

variable {I J R : Type*} [Fintype I] (s : I ↪ J)

theorem selectedCoefficientEquiv_on_selected
    (p : (UnselectedColumn s → R) × (I → R)) (i : I) :
    selectedCoefficientEquiv s R p (s i) = p.2 i := by
  have h : selectedFreeFirstEquiv s (Sum.inr i) = s i := rfl
  rw [← h, selectedCoefficientEquiv_apply, Equiv.symm_apply_apply]
  rfl

theorem selectedCoefficientEquiv_on_unselected
    (p : (UnselectedColumn s → R) × (I → R)) (i : UnselectedColumn s) :
    selectedCoefficientEquiv s R p i.val = p.1 i := by
  have h : selectedFreeFirstEquiv s (Sum.inl i) = i.val := rfl
  rw [← h, selectedCoefficientEquiv_apply, Equiv.symm_apply_apply]
  rfl

theorem selectedCoefficientEquiv_eq_of_coordinates
    (f : J → R) (p : (UnselectedColumn s → R) × (I → R))
    (hfree : ∀ i : UnselectedColumn s, f i.val = p.1 i)
    (hselected : ∀ i, f (s i) = p.2 i) :
    f = selectedCoefficientEquiv s R p := by
  classical
  funext j
  by_cases hj : j ∈ Set.range s
  · obtain ⟨i, rfl⟩ := hj
    exact (hselected i).trans (selectedCoefficientEquiv_on_selected s p i).symm
  · exact (hfree ⟨j, hj⟩).trans (selectedCoefficientEquiv_on_unselected s p ⟨j, hj⟩).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PivotOutputLipschitz
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

variable {I J : Type*} [Fintype I] [Fintype J]

theorem pivotSliceProfile_output_bound (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) {f : (J → ℝ) × (I → ℝ) → ℝ}
    {K : ℝ≥0} (hf : LipschitzWith K f) (v w : I → ℝ) (y : J → ℝ) :
    ‖pivotSliceProfile A B f v y - pivotSliceProfile A B f w y‖ ≤
      K * ‖A.symm.toContinuousLinearMap‖ * ‖v - w‖ := by
  have h := hf.norm_sub_le (y, A.symm (v - B y)) (y, A.symm (w - B y))
  have heq : (y, A.symm (v - B y)) - (y, A.symm (w - B y)) =
      ((0 : J → ℝ), A.symm (v - w)) := by
    ext i <;> simp [← map_sub]
  rw [heq, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at h
  exact h.trans (by
    simpa only [ContinuousLinearEquiv.coe_coe, mul_assoc] using mul_le_mul_of_nonneg_left
      (A.symm.toContinuousLinearMap.le_opNorm (v - w)) K.coe_nonneg)

theorem pivotOutputDensity_output_bound (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) {f : (J → ℝ) × (I → ℝ) → ℝ}
    {K : ℝ≥0} (hf : LipschitzWith K f) {R : ℝ} (hR : 0 ≤ R)
    (hsupport : ∀ p, R < ‖p‖ → f p = 0) (v w : I → ℝ) :
    |pivotOutputDensity A B f v - pivotOutputDensity A B f w| ≤
      (inverseJacobian A * (2 * R) ^ Fintype.card J * K *
        ‖A.symm.toContinuousLinearMap‖) * ‖v - w‖ := by
  have hi (u) := pivotSliceProfile_integrable A B hf.continuous hsupport u
  have hb := integral_norm_le_box
    (fun y => pivotSliceProfile A B f v y - pivotSliceProfile A B f w y) hR
    (fun y hy => by rw [pivotSliceProfile_zero_outside A B hsupport v y hy,
      pivotSliceProfile_zero_outside A B hsupport w y hy, sub_self])
    (fun y _ => pivotSliceProfile_output_bound A B hf v w y)
  rw [pivotOutputDensity_slice_formula, pivotOutputDensity_slice_formula,
    ← mul_sub, ← integral_sub (hi v) (hi w), abs_mul,
    abs_of_pos (inverseJacobian_pos A)]
  have hn := (norm_integral_le_integral_norm
    (f := fun y => pivotSliceProfile A B f v y - pivotSliceProfile A B f w y)).trans hb
  have hm := mul_le_mul_of_nonneg_left hn (inverseJacobian_pos A).le
  simpa only [Real.norm_eq_abs] using hm.trans_eq (by ring)

theorem pivotOutputDensity_output_bound_uniform [DecidableEq I]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (B : (J → ℝ) →L[ℝ] (I → ℝ))
    {f : (J → ℝ) × (I → ℝ) → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {R U : ℝ} (hR : 0 ≤ R) (hsupport : ∀ p, R < ‖p‖ → f p = 0)
    (hinv : ‖A.symm.toContinuousLinearMap‖ ≤ U) (v w : I → ℝ) :
    |pivotOutputDensity A B f v - pivotOutputDensity A B f w| ≤
      ((Fintype.card I).factorial * U ^ Fintype.card I *
        (2 * R) ^ Fintype.card J * K * U) * ‖v - w‖ := by
  have hU : 0 ≤ U := (norm_nonneg _).trans hinv
  apply (pivotOutputDensity_output_bound A B hf hR hsupport v w).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (inverseJacobian_le_norm_bound A hinv) (by positivity))
      K.coe_nonneg)
    hinv (norm_nonneg _) (by positivity)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.SquarefreeBracketCoefficients
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial

noncomputable def SquarefreeIndex.disjointAdd {ι : Type*} (a b : SquarefreeIndex ι)
    (h : Disjoint a.val.support b.val.support) : SquarefreeIndex ι :=
  ⟨a.val + b.val, (squarefreeExponent_add_iff a.val b.val a.property b.property).mpr h⟩

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem squarefreeMonomial_lie_disjoint (a b : SquarefreeIndex ι)
    (h : Disjoint a.val.support b.val.support) (v w : L) :
    ⁅squarefreeMonomial a v, squarefreeMonomial b w⁆ =
      squarefreeMonomial (a.disjointAdd b h) ⁅v, w⁆ := by
  simp only [squarefreeMonomial_apply, ← LieHom.map_lie, lie_monomial]
  rfl

theorem squarefreeMonomial_lie_overlap (a b : SquarefreeIndex ι)
    (h : ¬Disjoint a.val.support b.val.support) (v w : L) :
    ⁅squarefreeMonomial a v, squarefreeMonomial b w⁆ = 0 := by
  simp only [squarefreeMonomial_apply, ← LieHom.map_lie, lie_monomial]
  exact squarefreeMk_monomial_zero _
    (fun hs => h ((squarefreeExponent_add_iff a.val b.val a.property b.property).mp hs)) _

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℚ L]

theorem squarefreeMonomial_lie_coefficient (a b c : SquarefreeIndex ι) (x y : L) :
    squarefreePolynomialEquiv (⁅squarefreeMonomial a x, squarefreeMonomial b y⁆) c =
      if a.val + b.val = c.val then ⁅x, y⁆ else 0 := by
  by_cases hs : a.val + b.val = c.val
  · have hd : Disjoint a.val.support b.val.support :=
      (squarefreeExponent_add_iff a.val b.val a.property b.property).mp (hs.symm ▸ c.property)
    rw [ite_eq_left hs, squarefreeMonomial_lie_disjoint a b hd]
    have he : a.disjointAdd b hd = c := Subtype.ext hs
    rw [he, squarefreePolynomialEquiv_monomial_self]
  · rw [ite_eq_right hs]
    by_cases hd : Disjoint a.val.support b.val.support
    · rw [squarefreeMonomial_lie_disjoint a b hd]
      exact squarefreePolynomialEquiv_monomial_ne _ c
        (fun h => hs (congrArg Subtype.val h)) _
    · rw [squarefreeMonomial_lie_overlap a b hd, map_zero, Pi.zero_apply]

theorem squarefree_lie_coefficient (x y : SquarefreePolynomial ι L) (c : SquarefreeIndex ι) :
    squarefreePolynomialEquiv ⁅x, y⁆ c =
      ∑ a : SquarefreeIndex ι, ∑ b : SquarefreeIndex ι,
        if a.val + b.val = c.val then
          ⁅squarefreePolynomialEquiv x a, squarefreePolynomialEquiv y b⁆ else 0 := by
  conv_lhs => rw [← sum_squarefreeMonomial x, ← sum_squarefreeMonomial y, sum_lie_sum]
  simp only [map_sum, Finset.sum_apply, squarefreeMonomial_lie_coefficient]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerImageProbabilityLaw
noncomputable section
namespace OAI


namespace Erdos3

open MeasureTheory
open scoped Matrix NNReal BigOperators

noncomputable def normalizedIntegerFiberOutputMass {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (S P : I → ℝ) (T : J → ℝ)
    (f : (J → ℝ) × (I → ℝ) → ℝ) (v : I → ℤ) : ℝ :=
  scaledIntegerFiberOutputMass A B S P T f v / scaledInputMass f S T

noncomputable def normalizedFiberErrorConstant (j d : ℕ) (G U V R H : ℝ) (K : ℝ≥0) : ℝ :=
  2 * integerFiberErrorConstant j d G U V R K +
    2 * (G * (j.factorial * U ^ j) * H * (2 * R) ^ d) * ((2 * R + 2) ^ (j + d) * K)

theorem normalizedIntegerFiberOutputMass_pmf {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (f : (J → ℝ) × (I → ℝ) → ℝ)
    (hf0 : ∀ p, 0 ≤ f p) (S P : I → ℝ) (T : J → ℝ)
    (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j) {R : ℝ}
    (hsupport : ∀ p, R < ‖p‖ → f p = 0) (hM : 0 < scaledInputMass f S T) (v : I → ℤ) :
    normalizedIntegerFiberOutputMass A B S P T f v =
      (∏ i, P i) * (integerImagePMF A B f hf0 S T hS hT hsupport hM v).toReal :=
  (integerImagePMF_scaled A B f hf0 S P T hS hT hsupport hM v).symm

theorem normalizedIntegerFiber_uniform_error {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (v : I → ℤ) (hv : v ∈ pivotFullImage A B) {m : ℤ} (hm : 0 < m) (hdiv : A.det ∣ m)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) (hT : ∀ j, 0 < T j)
    (f : (J → ℝ) × (I → ℝ) → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    {R δ G U V H : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hH : 0 ≤ H)
    (hmeshS : ∀ i, 1 / S i ≤ δ) (hmeshT : ∀ j, (m : ℝ) / T j ≤ δ)
    (hsupport : ∀ p, R < ‖p‖ → f p = 0) (hmass : (∫ p, f p) = 1)
    (hsmall : (2 * R + 2) ^ (Fintype.card I + Fintype.card J) * K * δ ≤ 1 / 2)
    (hbound : ∀ p, ‖f p‖ ≤ H)
    (hindex : ((pivotFullImage A B).toAddSubgroup.index : ℝ) ≤ G)
    (hinv : ‖(normalizedPivotEquiv A hA S P hS hP).symm.toContinuousLinearMap‖ ≤ U)
    (hcol : ‖matrixSupCLM (normalizedIntegerColumns B T P)‖ ≤ V) :
    0 < scaledInputMass f S T ∧
      |normalizedIntegerFiberOutputMass A B S P T f v -
        ((pivotFullImage A B).toAddSubgroup.index : ℝ) *
          normalizedFiberDensity A hA B S P T hS hP f (fun i => (v i : ℝ) / P i)| ≤
      normalizedFiberErrorConstant (Fintype.card I) (Fintype.card J) G U V R H K * δ := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  have hmeshT' (j) : 1 / T j ≤ δ :=
    (div_le_div_of_nonneg_right hm1 (hT j).le).trans (hmeshT j)
  have hM := (scaledInputMass_bounds f hf S T hS hT hR hδ hδ1 hmeshS hmeshT' hsupport hmass hsmall).1
  have hMpos : 0 < scaledInputMass f S T := by linarith
  refine ⟨hMpos, ?_⟩
  have hmassError := scaledInputMass_error f hf S T hS hT hR hδ hδ1 hmeshS hmeshT' hsupport
  rw [hmass] at hmassError
  have herror := integerFiber_uniform_quadrature A hA B v hv hm hdiv S P T hS hP hT f hf
    hR hδ hδ1 hmeshT hsupport hindex hinv hcol
  have hcapDensity := pivotOutputDensity_abs_le_uniform (normalizedPivotEquiv A hA S P hS hP)
    (matrixSupCLM (normalizedIntegerColumns B T P)) f hR hH hsupport hbound hinv
    (fun i => (v i : ℝ) / P i)
  have hG : 0 ≤ G := (Nat.cast_nonneg _).trans hindex
  have hcap : |((pivotFullImage A B).toAddSubgroup.index : ℝ) *
      normalizedFiberDensity A hA B S P T hS hP f (fun i => (v i : ℝ) / P i)| ≤
      G * ((Fintype.card I).factorial * U ^ Fintype.card I) * H * (2 * R) ^ Fintype.card J := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul hindex hcapDensity (abs_nonneg _) hG).trans_eq (by ring)
  have h := pointwise_normalization_error hM herror hmassError hcap
  exact h.trans_eq (by unfold normalizedFiberErrorConstant; ring)

end Erdos3


namespace Erdos3

open MeasureTheory
open scoped Matrix

variable {I J : Type*} [Fintype I] [Fintype J]

theorem integerImagePMF_measure_map (A : Matrix I I ℤ) (B : Matrix I J ℤ)
    (f : (J → ℝ) × (I → ℝ) → ℝ) (hf0 : ∀ p, 0 ≤ f p)
    (S : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j)
    {R : ℝ} (hsupport : ∀ p, R < ‖p‖ → f p = 0) (hM : 0 < scaledInputMass f S T) :
    (scaledInputPMF f hf0 S T hS hT hsupport hM).toMeasure.map
      (fun p => A *ᵥ p.1 + B *ᵥ p.2) =
        (integerImagePMF A B f hf0 S T hS hT hsupport hM).toMeasure :=
  PMF.toMeasure_map (fun p : (I → ℤ) × (J → ℤ) => A *ᵥ p.1 + B *ᵥ p.2)
    _ (measurable_of_countable _)

theorem integerImagePMF_singleton (A : Matrix I I ℤ) (B : Matrix I J ℤ)
    (f : (J → ℝ) × (I → ℝ) → ℝ) (hf0 : ∀ p, 0 ≤ f p)
    (S : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j)
    {R : ℝ} (hsupport : ∀ p, R < ‖p‖ → f p = 0) (hM : 0 < scaledInputMass f S T) (v : I → ℤ) :
    (integerImagePMF A B f hf0 S T hS hT hsupport hM).toMeasure.real {v} =
      (∑' p : {p : (I → ℤ) × (J → ℤ) // A *ᵥ p.1 + B *ᵥ p.2 = v},
        scaledIntegerWeight f S T p.val) / scaledInputWeightSum f S T := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ v (measurableSet_singleton v)]
  exact integerImagePMF_apply A B f hf0 S T hS hT hsupport hM v

theorem integerImagePMF_zero_off_image (A : Matrix I I ℤ) (B : Matrix I J ℤ)
    (f : (J → ℝ) × (I → ℝ) → ℝ) (hf0 : ∀ p, 0 ≤ f p)
    (S : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j)
    {R : ℝ} (hsupport : ∀ p, R < ‖p‖ → f p = 0) (hM : 0 < scaledInputMass f S T)
    (v : I → ℤ) (hv : v ∉ pivotFullImage A B) :
    integerImagePMF A B f hf0 S T hS hT hsupport hM v = 0 := by
  apply (PMF.apply_eq_zero_iff _ v).mpr
  intro hmem
  obtain ⟨p, _, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
  exact hv ((pivotFullImage_iff A B v).mpr ⟨p.1, p.2, hp⟩)

theorem normalizedIntegerFiberOutputMass_zero_off_image (A : Matrix I I ℤ) (B : Matrix I J ℤ)
    (S P : I → ℝ) (T : J → ℝ) (f : (J → ℝ) × (I → ℝ) → ℝ) (v : I → ℤ)
    (hv : v ∉ pivotFullImage A B) : normalizedIntegerFiberOutputMass A B S P T f v = 0 := by
  rw [normalizedIntegerFiberOutputMass, scaledIntegerFiberOutputMass_zero_off_image A B S P T f v hv,
    zero_div]

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.PivotKernelAllowances
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def pivotKernelCap {I : Type*} [Fintype I] (J : Type*) [Fintype J]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (R H : ℝ≥0) : ℝ≥0 :=
  ⟨inverseJacobian A, (inverseJacobian_pos A).le⟩ * H * (2*R)^Fintype.card J

noncomputable def pivotKernelLip {I : Type*} [Fintype I] (J : Type*) [Fintype J]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (R K : ℝ≥0) : ℝ≥0 :=
  pivotKernelCap J A R K * ‖A.symm.toContinuousLinearMap‖₊

theorem pivotOutputDensity_norm_le_cap {I J : Type*} [Fintype I] [Fintype J]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (B : (J → ℝ) →L[ℝ] (I → ℝ))
    (f : (J → ℝ) × (I → ℝ) → ℝ) (R H : ℝ≥0)
    (hs : ∀ p, (R : ℝ) < ‖p‖ → f p = 0) (hb : ∀ p, ‖f p‖ ≤ H) (v : I → ℝ) :
    ‖pivotOutputDensity A B f v‖ ≤ pivotKernelCap J A R H := by
  change ‖pivotOutputDensity A B f v‖ ≤ inverseJacobian A * (H : ℝ) * (2*(R : ℝ))^Fintype.card J
  exact pivotOutputDensity_abs_le A B f R.coe_nonneg hs hb v

theorem pivotOutputDensity_lipschitz {I J : Type*} [Fintype I] [Fintype J]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (B : (J → ℝ) →L[ℝ] (I → ℝ))
    {f : (J → ℝ) × (I → ℝ) → ℝ} (R K : ℝ≥0) (hf : LipschitzWith K f)
    (hs : ∀ p, (R : ℝ) < ‖p‖ → f p = 0) :
    LipschitzWith (pivotKernelLip J A R K) (pivotOutputDensity A B f) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [Real.dist_eq, dist_eq_norm]
  apply (pivotOutputDensity_output_bound A B hf R.coe_nonneg hs v w).trans_eq
  change _ = (inverseJacobian A * (K : ℝ) * (2*(R : ℝ))^Fintype.card J *
    ‖A.symm.toContinuousLinearMap‖) * ‖v-w‖
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PivotDensitySupport
noncomputable section
namespace OAI


namespace Erdos3

open MeasureTheory
open scoped NNReal

variable {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]

theorem splitPivotDensity_formula (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) (C : (N → ℝ) →L[ℝ] (I → ℝ))
    {f : (J → ℝ) × (I → ℝ) → ℝ} {g : (N → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) {R S : ℝ}
    (hfs : ∀ p, R < ‖p‖ → f p = 0) (hgs : ∀ n, S < ‖n‖ → g n = 0)
    (v : I → ℝ) :
    pivotOutputDensity A (splitFreeColumns B C) (splitFreeProfile f g) v =
      ∫ n, g n * pivotOutputDensity A B f (v - C n) := by
  let F : (J → ℝ) × (N → ℝ) → ℝ := fun p =>
    f (p.1, A.symm (v - (B p.1 + C p.2))) * g p.2
  have hi : Integrable F := splitFreeProfile_slice_integrable A B C hf hg hfs hgs v
  rw [pivotOutputDensity_formula]
  change inverseJacobian A * (∫ y, splitInputProfile F y) = _
  rw [splitInputProfile_integral, Measure.volume_eq_prod, integral_prod_symm _ hi,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with n
  have heq (y : J → ℝ) : v - (B y + C n) = (v - C n) - B y := by abel
  simp only [F, heq, integral_mul_const, pivotOutputDensity_formula]
  ring

theorem splitPivotDensity_displacement (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) (C : (N → ℝ) →L[ℝ] (I → ℝ))
    {f : (J → ℝ) × (I → ℝ) → ℝ} {g : (N → ℝ) → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hg : Continuous g) {R S δ : ℝ} (hR : 0 ≤ R)
    (hfs : ∀ p, R < ‖p‖ → f p = 0) (hgs : ∀ n, S < ‖n‖ → g n = 0)
    (hg0 : ∀ n, 0 ≤ g n) (hgmass : (∫ n, g n) = 1)
    (hmove : ∀ n, g n ≠ 0 → ‖C n‖ ≤ δ) (v : I → ℝ) :
    |pivotOutputDensity A (splitFreeColumns B C) (splitFreeProfile f g) v -
      pivotOutputDensity A B f v| ≤
        (inverseJacobian A * (2 * R) ^ Fintype.card J * K *
          ‖A.symm.toContinuousLinearMap‖) * δ := by
  let L := inverseJacobian A * (2 * R) ^ Fintype.card J * K * ‖A.symm.toContinuousLinearMap‖
  have hL : 0 ≤ L := by
    have hJ := inverseJacobian_pos A
    dsimp [L]
    positivity
  have hd : Continuous (pivotOutputDensity A B f) := by
    have hl : LipschitzWith (Real.toNNReal L) (pivotOutputDensity A B f) := by
      apply LipschitzWith.of_dist_le'
      intro u w
      simpa only [dist_eq_norm, Real.norm_eq_abs, L] using
        pivotOutputDensity_output_bound A B hf hR hfs u w
    exact hl.continuous
  have hi := compactBox_integrable
    (fun n => g n * pivotOutputDensity A B f (v - C n))
    (by fun_prop) S (fun n hn => by rw [hgs n hn, zero_mul])
  have hgi := compactBox_integrable g hg S hgs
  have hc := hgi.mul_const (pivotOutputDensity A B f v)
  have heq : (∫ n, g n * pivotOutputDensity A B f v) = pivotOutputDensity A B f v := by
    rw [integral_mul_const, hgmass, one_mul]
  rw [splitPivotDensity_formula A B C hf.continuous hg hfs hgs v, ← heq, ← integral_sub hi hc]
  have hb : ∀ n, ‖g n * pivotOutputDensity A B f (v - C n) -
      g n * pivotOutputDensity A B f v‖ ≤ g n * (L * δ) := by
    intro n
    by_cases hn : g n = 0
    · simp [hn]
    · rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hg0 n), Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (hg0 n)
      apply (pivotOutputDensity_output_bound A B hf hR hfs (v - C n) v).trans
      have hdif : (v - C n) - v = -(C n) := by abel
      rw [hdif, norm_neg]
      exact mul_le_mul_of_nonneg_left (hmove n hn) hL
  have ht := norm_integral_le_of_norm_le (hgi.mul_const (L * δ)) (Filter.Eventually.of_forall hb)
  rw [integral_mul_const, hgmass, one_mul] at ht
  simpa only [Real.norm_eq_abs] using ht

end Erdos3


namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def spatialKernelErrorConstant (j d : ℕ) (U R : ℝ) (K : ℝ≥0) : ℝ :=
  (j.factorial * U ^ j) * (2 * R) ^ d * K * U

theorem spatialKernelErrorConstant_nonneg (j d : ℕ) {U R : ℝ} (K : ℝ≥0)
    (hU : 0 ≤ U) (hR : 0 ≤ R) : 0 ≤ spatialKernelErrorConstant j d U R K := by
  unfold spatialKernelErrorConstant
  positivity

theorem supported_column_displacement {I N : Type*} [Fintype I] [Fintype N]
    (C : (N → ℝ) →L[ℝ] (I → ℝ)) (g : (N → ℝ) → ℝ) {R δ : ℝ}
    (hgs : ∀ n, R < ‖n‖ → g n = 0) (hC : ‖C‖ * R ≤ δ)
    (n : N → ℝ) (hn : g n ≠ 0) : ‖C n‖ ≤ δ := by
  have hnorm : ‖n‖ ≤ R := by
    by_contra! h
    exact hn (hgs n h)
  exact (C.le_opNorm n).trans ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg C)).trans hC)

theorem normalizedSplitDensity_displacement {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ) (C : Matrix I N ℤ)
    (S P : I → ℝ) (T : J → ℝ) (Q : N → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i)
    {f : (J → ℝ) × (I → ℝ) → ℝ} {g : (N → ℝ) → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hg : Continuous g) {R Rn δ U : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hfs : ∀ p, R < ‖p‖ → f p = 0) (hgs : ∀ n, Rn < ‖n‖ → g n = 0)
    (hg0 : ∀ n, 0 ≤ g n) (hgmass : (∫ n, g n) = 1)
    (hinv : ‖(normalizedPivotEquiv A hA S P hS hP).symm.toContinuousLinearMap‖ ≤ U)
    (hmove : ∀ n, g n ≠ 0 → ‖matrixSupCLM (normalizedIntegerColumns C Q P) n‖ ≤ δ)
    (v : I → ℝ) :
    |normalizedFiberDensity A hA (Matrix.fromCols B C) S P (Sum.elim T Q) hS hP
        (splitFreeProfile f g) v - normalizedFiberDensity A hA B S P T hS hP f v| ≤
      spatialKernelErrorConstant (Fintype.card I) (Fintype.card J) U R K * δ := by
  unfold normalizedFiberDensity
  rw [normalizedIntegerColumns_split]
  have h := splitPivotDensity_displacement (normalizedPivotEquiv A hA S P hS hP)
    (matrixSupCLM (normalizedIntegerColumns B T P))
    (matrixSupCLM (normalizedIntegerColumns C Q P)) hf hg hR hfs hgs hg0 hgmass hmove v
  have hU : 0 ≤ U := (norm_nonneg _).trans hinv
  have hJ := inverseJacobian_le_norm_bound (normalizedPivotEquiv A hA S P hS hP) hinv
  apply h.trans
  unfold spatialKernelErrorConstant
  gcongr

end Erdos3


namespace Erdos3

open MeasureTheory

theorem pivotOutputDensity_zero_outside {I J : Type*} [Fintype I] [Fintype J]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (B : (J → ℝ) →L[ℝ] (I → ℝ))
    {f : (J → ℝ) × (I → ℝ) → ℝ} {R : ℝ}
    (hs : ∀ p, R < ‖p‖ → f p = 0) (v : I → ℝ)
    (hv : (‖A.toContinuousLinearMap‖+‖B‖)*R < ‖v‖) :
    pivotOutputDensity A B f v = 0 := by
  have he (y : J → ℝ) : f (y,A.symm (v-B y)) = 0 := by
    by_contra hn
    have hp : ‖(y,A.symm (v-B y))‖ ≤ R := le_of_not_gt (fun h => hn (hs _ h))
    have hy := (norm_fst_le (y,A.symm (v-B y))).trans hp
    have ha := (norm_snd_le (y,A.symm (v-B y))).trans hp
    have hv' : v = A (A.symm (v-B y)) + B y := by rw [A.apply_symm_apply]; abel
    have hb : ‖v‖ ≤ (‖A.toContinuousLinearMap‖+‖B‖)*R := by
      calc
        ‖v‖ = ‖A (A.symm (v-B y)) + B y‖ := congrArg norm hv'
        _ ≤ ‖A (A.symm (v-B y))‖ + ‖B y‖ := norm_add_le _ _
        _ ≤ ‖A.toContinuousLinearMap‖*‖A.symm (v-B y)‖ + ‖B‖*‖y‖ :=
          add_le_add (A.toContinuousLinearMap.le_opNorm _) (B.le_opNorm _)
        _ ≤ ‖A.toContinuousLinearMap‖*R + ‖B‖*R := by gcongr
        _ = _ := by ring
    exact (not_le_of_gt hv) hb
  rw [pivotOutputDensity_formula]
  simp only [he, integral_zero, mul_zero]

theorem splitPivotDensity_zero_outside {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (B : (J → ℝ) →L[ℝ] (I → ℝ))
    (C : (N → ℝ) →L[ℝ] (I → ℝ))
    {f : (J → ℝ) × (I → ℝ) → ℝ} {g : (N → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) {R S T : ℝ}
    (hfs : ∀ p, R < ‖p‖ → f p = 0) (hgs : ∀ n, S < ‖n‖ → g n = 0)
    (hC : ‖C‖ ≤ T) (v : I → ℝ) (hv : (‖A.toContinuousLinearMap‖+‖B‖)*R+T*S < ‖v‖) :
    pivotOutputDensity A (splitFreeColumns B C) (splitFreeProfile f g) v = 0 := by
  rw [splitPivotDensity_formula A B C hf hg hfs hgs v]
  have he (n : N → ℝ) : g n * pivotOutputDensity A B f (v-C n) = 0 := by
    by_cases hn : g n = 0
    · simp only [hn, zero_mul]
    · have hnS : ‖n‖ ≤ S := le_of_not_gt (fun h => hn (hgs n h))
      have hCn : ‖C n‖ ≤ T*S := (C.le_opNorm n).trans
        (mul_le_mul hC hnS (norm_nonneg _) ((norm_nonneg C).trans hC))
      have hdiff : (‖A.toContinuousLinearMap‖+‖B‖)*R < ‖v-C n‖ := by
        have ht : ‖v‖ ≤ ‖v-C n‖+‖C n‖ := by
          simpa only [sub_add_cancel] using norm_add_le (v-C n) (C n)
        linarith
      rw [pivotOutputDensity_zero_outside A B hfs _ hdiff, mul_zero]
  simp only [he, integral_zero]

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MultidegreeDilationPair
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable (σ L : Type*) [Fintype σ] [LieRing L] [LieAlgebra ℚ L]

structure MultidegreeLieFiltration (s : ℕ) (bound : σ → ℕ) where
  ordinary : NilpotentLieFiltration L s
  layer : (σ → ℕ) → Submodule ℚ L
  antitone : Antitone layer
  zero_eq_top : layer 0 = ⊤
  lie_mem : ∀ {a b : σ → ℕ} {x y : L}, x ∈ layer a → y ∈ layer b → ⁅x, y⁆ ∈ layer (a + b)
  terminal : ∀ a, ¬a ≤ bound → layer a = ⊥
  degree_eq : ∀ n, ordinary.layer n = ⨆ (a : σ → ℕ) (_ha : n ≤ ∑ i, a i), layer a

namespace MultidegreeLieFiltration

variable {σ L} {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

def layerIdeal (a : σ → ℕ) : LieIdeal ℚ L :=
  { F.layer a with
    lie_mem := by
      intro x y hy
      change ⁅x, y⁆ ∈ F.layer a
      have hx : x ∈ F.layer 0 := by simp only [F.zero_eq_top, Submodule.mem_top]
      simpa only [zero_add] using F.lie_mem hx hy }

@[simp] theorem mem_layerIdeal (a : σ → ℕ) (x : L) :
    x ∈ F.layerIdeal a ↔ x ∈ F.layer a := Iff.rfl

theorem layer_le_ordinary (a : σ → ℕ) : F.layer a ≤ F.ordinary.layer (∑ i, a i) := by
  rw [F.degree_eq]
  exact le_iSup_of_le a (le_iSup_of_le le_rfl le_rfl)

abbrev Group := F.ordinary.Group

def subgroup (a : σ → ℕ) : Subgroup F.Group :=
  NilpotentLieBCHGroup.subgroup (F.layerIdeal a).toLieSubalgebra

@[simp] theorem mem_subgroup (a : σ → ℕ) (x : F.Group) :
    x ∈ F.subgroup a ↔ x.coord ∈ F.layer a := Iff.rfl

theorem subgroup_normal (a : σ → ℕ) : (F.subgroup a).Normal :=
  NilpotentLieBCHGroup.subgroup_ideal_normal (F.layerIdeal a)

theorem subgroup_antitone : Antitone F.subgroup := fun _ _ h _ hx => F.antitone h hx

theorem subgroup_le_ordinary (a : σ → ℕ) : F.subgroup a ≤ F.ordinary.subgroup (∑ i, a i) :=
  fun _ hx => F.layer_le_ordinary a hx

theorem subgroup_commutator_mem {a b : σ → ℕ} {x y : F.Group}
    (hx : x ∈ F.subgroup a) (hy : y ∈ F.subgroup b) :
    x * y * x⁻¹ * y⁻¹ ∈ F.subgroup (a + b) :=
  NilpotentLieBCHGroup.commutator_mem_ideal (F.layerIdeal (a + b)) x y (F.lie_mem hx hy)

theorem subgroup_eq_bot {a : σ → ℕ} (ha : ¬a ≤ bound) : F.subgroup a = ⊥ := by
  apply bot_unique
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply NilpotentLieBCHGroup.ext
  change x.coord = 0
  have h := (F.mem_subgroup a x).mp hx
  simpa only [F.terminal a ha, Submodule.mem_bot] using h

end MultidegreeLieFiltration

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]

noncomputable def multidegreeTotalLayer (P : (σ → ℕ) → Submodule ℚ L) (n : ℕ) : Submodule ℚ L :=
  ⨆ a : {a : σ → ℕ // n ≤ ∑ i, a i}, P a.val

theorem layer_le_multidegreeTotalLayer (P : (σ → ℕ) → Submodule ℚ L) (a : σ → ℕ) (n : ℕ)
    (ha : n ≤ ∑ i, a i) : P a ≤ multidegreeTotalLayer P n :=
  le_iSup (fun b : {b : σ → ℕ // n ≤ ∑ i, b i} => P b.val) ⟨a, ha⟩

theorem multidegreeTotalLayer_antitone (P : (σ → ℕ) → Submodule ℚ L) :
    Antitone (multidegreeTotalLayer P) := by
  intro i j hij
  apply iSup_le
  intro a
  exact layer_le_multidegreeTotalLayer P a.val i (hij.trans a.property)

theorem multidegreeTotalLayer_eq (P : (σ → ℕ) → Submodule ℚ L) (n : ℕ) :
    multidegreeTotalLayer P n = ⨆ (a : σ → ℕ) (_ha : n ≤ ∑ i, a i), P a := by
  apply le_antisymm
  · apply iSup_le
    intro a
    exact le_iSup_of_le a.val (le_iSup_of_le a.property le_rfl)
  · apply iSup_le
    intro a
    apply iSup_le
    intro ha
    exact layer_le_multidegreeTotalLayer P a n ha

theorem multidegreeTotalLayer_lie_mem (P : (σ → ℕ) → Submodule ℚ L)
    (hP : ∀ {a b : σ → ℕ} {x y : L}, x ∈ P a → y ∈ P b → ⁅x, y⁆ ∈ P (a + b))
    {i j : ℕ} {x y : L} (hx : x ∈ multidegreeTotalLayer P i) (hy : y ∈ multidegreeTotalLayer P j) :
    ⁅x, y⁆ ∈ multidegreeTotalLayer P (i + j) := by
  refine Submodule.iSup_induction _ hx
    (motive := fun z => ⁅z, y⁆ ∈ multidegreeTotalLayer P (i + j)) ?_ ?_ ?_
  · intro a u hu
    refine Submodule.iSup_induction _ hy
      (motive := fun z => ⁅u, z⁆ ∈ multidegreeTotalLayer P (i + j)) ?_ ?_ ?_
    · intro b v hv
      apply layer_le_multidegreeTotalLayer P (a.val + b.val) (i + j) _ (hP hu hv)
      simpa only [Pi.add_apply, Finset.sum_add_distrib] using Nat.add_le_add a.property b.property
    · rw [lie_zero]; exact Submodule.zero_mem _
    · intro u v hu hv
      rw [lie_add]
      exact Submodule.add_mem _ hu hv
  · rw [zero_lie]; exact Submodule.zero_mem _
  · intro u v hu hv
    rw [add_lie]
    exact Submodule.add_mem _ hu hv

theorem multidegreeTotalLayer_terminal (P : (σ → ℕ) → Submodule ℚ L) (bound : σ → ℕ)
    (hP : ∀ a, ¬a ≤ bound → P a = ⊥) (s : ℕ) (hs : (∑ i, bound i) ≤ s) :
    multidegreeTotalLayer P (s + 1) = ⊥ := by
  apply bot_unique
  apply iSup_le
  intro a
  have ha : ¬a.val ≤ bound := by
    intro h
    have hsum : (∑ i, a.val i) ≤ ∑ i, bound i := Finset.sum_le_sum (fun i _ => h i)
    have hn := a.property
    omega
  rw [hP a.val ha]

noncomputable def MultidegreeLieFiltration.ofLayers
    (P : (σ → ℕ) → Submodule ℚ L) (hmono : Antitone P) (hzero : P 0 = ⊤)
    (hlie : ∀ {a b : σ → ℕ} {x y : L}, x ∈ P a → y ∈ P b → ⁅x, y⁆ ∈ P (a + b))
    (hpositive : multidegreeTotalLayer P 1 = ⊤)
    (bound : σ → ℕ) (hterminal : ∀ a, ¬a ≤ bound → P a = ⊥)
    (s : ℕ) (hs : (∑ i, bound i) ≤ s) : MultidegreeLieFiltration σ L s bound where
  ordinary :=
    { layer := multidegreeTotalLayer P
      antitone := multidegreeTotalLayer_antitone P
      one_eq_top := hpositive
      lie_mem := multidegreeTotalLayer_lie_mem P hlie
      terminal := multidegreeTotalLayer_terminal P bound hterminal s hs }
  layer := P
  antitone := hmono
  zero_eq_top := hzero
  lie_mem := hlie
  terminal := hterminal
  degree_eq := multidegreeTotalLayer_eq P

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem multidegree_sum_lt_of_lt {σ : Type*} [Fintype σ] {a b : σ → ℕ} (hab : a < b) :
    (∑ i, a i) < ∑ i, b i := by
  obtain ⟨i, hi⟩ := not_forall.mp hab.not_ge
  exact Finset.sum_lt_sum (fun j _ => hab.le j)
    ⟨i, Finset.mem_univ i, Nat.lt_of_not_ge hi⟩

namespace MultidegreeLieFiltration

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def strictUpperLayer (a : σ → ℕ) : LieIdeal ℚ L :=
  ⨆ i : σ, F.layerIdeal (a + Pi.single i 1)

theorem successor_le_strictUpperLayer (a : σ → ℕ) (i : σ) :
    F.layerIdeal (a + Pi.single i 1) ≤ F.strictUpperLayer a :=
  le_iSup (fun j => F.layerIdeal (a + Pi.single j 1)) i

theorem strictUpperLayer_le_layer (a : σ → ℕ) :
    F.strictUpperLayer a ≤ F.layerIdeal a := by
  apply iSup_le
  intro i
  exact F.antitone (fun j => Nat.le_add_right (a j) _)

theorem strictUpperLayer_antitone : Antitone F.strictUpperLayer := by
  intro a b hab
  apply iSup_le
  intro i
  exact (F.antitone (fun j => Nat.add_le_add_right (hab j) _)).trans
    (F.successor_le_strictUpperLayer a i)

theorem layer_le_strictUpperLayer {a b : σ → ℕ} (hab : a < b) :
    F.layerIdeal b ≤ F.strictUpperLayer a := by
  obtain ⟨i, hi⟩ := not_forall.mp hab.not_ge
  have hstep : a + Pi.single i 1 ≤ b := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Pi.add_apply, Pi.single_eq_same] using Nat.succ_le_of_lt (Nat.lt_of_not_ge hi)
    · simpa only [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero] using hab.le j
  exact (F.antitone hstep).trans (F.successor_le_strictUpperLayer a i)

theorem strictUpperLayer_le_ordinary (a : σ → ℕ) :
    (F.strictUpperLayer a).toSubmodule ≤ F.ordinary.layer ((∑ i, a i) + 1) := by
  rw [strictUpperLayer, LieSubmodule.iSup_toSubmodule]
  apply iSup_le
  intro i
  change F.layer (a + Pi.single i 1) ≤ _
  have hsum : (∑ j, (a + Pi.single i 1 : σ → ℕ) j) = (∑ j, a j) + 1 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    congr 1
    simp
  rw [← hsum]
  exact F.layer_le_ordinary (a + Pi.single i 1)

theorem strictUpperLayer_top : F.strictUpperLayer bound = ⊥ := by
  apply bot_unique
  apply iSup_le
  intro i
  have hnot : ¬bound + Pi.single i 1 ≤ bound := by
    intro h
    have hh := h i
    simp only [Pi.add_apply, Pi.single_eq_same] at hh
    omega
  intro x hx
  change x = 0
  have h : x ∈ F.layer (bound + Pi.single i 1) := hx
  simpa only [F.terminal _ hnot, Submodule.mem_bot] using h

theorem strictUpper_lie_layer {a b : σ → ℕ} {x y : L}
    (hx : x ∈ F.strictUpperLayer a) (hy : y ∈ F.layer b) :
    ⁅x, y⁆ ∈ F.strictUpperLayer (a + b) := by
  change x ∈ ⨆ i : σ, F.layerIdeal (a + Pi.single i 1) at hx
  refine LieSubmodule.iSup_induction _ hx
    (motive := fun z => ⁅z, y⁆ ∈ F.strictUpperLayer (a + b)) ?_ ?_ ?_
  · intro i u hu
    apply F.successor_le_strictUpperLayer (a + b) i
    change ⁅u, y⁆ ∈ F.layer (a + b + Pi.single i 1)
    simpa only [add_right_comm a (Pi.single i 1) b] using F.lie_mem hu hy
  · simpa only [zero_lie] using (F.strictUpperLayer (a + b)).zero_mem
  · intro u v hu hv
    rw [LieRing.add_lie]
    exact (F.strictUpperLayer (a + b)).add_mem hu hv

theorem layer_lie_strictUpper {a b : σ → ℕ} {x y : L}
    (hx : x ∈ F.layer a) (hy : y ∈ F.strictUpperLayer b) :
    ⁅x, y⁆ ∈ F.strictUpperLayer (a + b) := by
  have h := (F.strictUpperLayer (b + a)).neg_mem (F.strictUpper_lie_layer hy hx)
  change ⁅x, y⁆ ∈ (F.strictUpperLayer (a + b)).toSubmodule
  simpa only [lie_skew, add_comm b a] using h

end MultidegreeLieFiltration

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def multidegreeWeight {σ : Type*} [Fintype σ] (c a : σ → ℕ) : ℕ := ∑ i, c i * a i

theorem multidegreeWeight_add {σ : Type*} [Fintype σ] (c a b : σ → ℕ) :
    multidegreeWeight c (a + b) = multidegreeWeight c a + multidegreeWeight c b := by
  simp only [multidegreeWeight, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem multidegreeWeight_mono {σ : Type*} [Fintype σ] (c : σ → ℕ) {a b : σ → ℕ}
    (hab : a ≤ b) : multidegreeWeight c a ≤ multidegreeWeight c b :=
  Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left (c i) (hab i))

namespace MultidegreeLieFiltration

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def weightedLayer (c : σ → ℕ) (n : ℕ) : LieIdeal ℚ L :=
  ⨆ a : {a : σ → ℕ // n ≤ multidegreeWeight c a}, F.layerIdeal a.val

theorem layer_le_weightedLayer (c a : σ → ℕ) (n : ℕ) (ha : n ≤ multidegreeWeight c a) :
    F.layerIdeal a ≤ F.weightedLayer c n :=
  le_iSup (fun b : {b : σ → ℕ // n ≤ multidegreeWeight c b} => F.layerIdeal b.val) ⟨a, ha⟩

theorem weightedLayer_antitone (c : σ → ℕ) : Antitone (F.weightedLayer c) := by
  intro m n hmn
  apply iSup_le
  intro a
  exact F.layer_le_weightedLayer c a.val m (hmn.trans a.property)

theorem weightedLayer_zero (c : σ → ℕ) : F.weightedLayer c 0 = ⊤ := by
  apply top_unique
  intro x _
  apply F.layer_le_weightedLayer c 0 0 (Nat.zero_le _)
  change x ∈ F.layer 0
  simp only [F.zero_eq_top, Submodule.mem_top]

theorem weightedLayer_terminal (c : σ → ℕ) :
    F.weightedLayer c (multidegreeWeight c bound + 1) = ⊥ := by
  apply bot_unique
  apply iSup_le
  intro a
  have hnot : ¬a.val ≤ bound := by
    intro ha
    have h := (multidegreeWeight_mono c ha)
    have h' := a.property
    omega
  intro x hx
  change x = 0
  have h : x ∈ F.layer a.val := hx
  simpa only [F.terminal a.val hnot, Submodule.mem_bot] using h

theorem weightedLayer_lie_mem (c : σ → ℕ) {i j : ℕ} {x y : L}
    (hx : x ∈ F.weightedLayer c i) (hy : y ∈ F.weightedLayer c j) :
    ⁅x, y⁆ ∈ F.weightedLayer c (i + j) := by
  change x ∈ ⨆ a : {a : σ → ℕ // i ≤ multidegreeWeight c a}, F.layerIdeal a.val at hx
  refine LieSubmodule.iSup_induction _ hx
    (motive := fun z => ⁅z, y⁆ ∈ F.weightedLayer c (i + j)) ?_ ?_ ?_
  · intro a u hu
    change y ∈ ⨆ b : {b : σ → ℕ // j ≤ multidegreeWeight c b}, F.layerIdeal b.val at hy
    refine LieSubmodule.iSup_induction _ hy
      (motive := fun z => ⁅u, z⁆ ∈ F.weightedLayer c (i + j)) ?_ ?_ ?_
    · intro b v hv
      apply F.layer_le_weightedLayer c (a.val + b.val) (i + j)
        (by rw [multidegreeWeight_add]; exact Nat.add_le_add a.property b.property)
      exact F.lie_mem hu hv
    · simpa only [lie_zero] using (F.weightedLayer c (i + j)).zero_mem
    · intro v z hv hz
      rw [LieRing.lie_add]
      exact (F.weightedLayer c (i + j)).add_mem hv hz
  · simpa only [zero_lie] using (F.weightedLayer c (i + j)).zero_mem
  · intro u v hu hv
    rw [LieRing.add_lie]
    exact (F.weightedLayer c (i + j)).add_mem hu hv

end MultidegreeLieFiltration

end Erdos3

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {ι σ : Type*} [Fintype ι] [Fintype σ] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {bound : σ → ℕ}

theorem pi_degree_eq (F : ∀ i, MultidegreeLieFiltration σ (L i) s bound) (n : ℕ) :
    Submodule.pi Set.univ (fun i => (F i).ordinary.layer n) =
      ⨆ (a : σ → ℕ) (_ha : n ≤ ∑ j, a j), Submodule.pi Set.univ (fun i => (F i).layer a) := by
  classical
  apply le_antisymm
  · rw [← Submodule.iSup_map_single]
    refine iSup_le fun i => ?_
    rw [(F i).degree_eq]
    simp only [Submodule.map_iSup]
    refine iSup_le fun a => iSup_le fun ha => ?_
    apply le_trans (Submodule.map_le_iff_le_comap.mpr
      (Submodule.le_comap_single_pi (fun i => (F i).layer a)))
    exact le_iSup_of_le a (le_iSup_of_le ha le_rfl)
  · refine iSup_le fun a => iSup_le fun ha => ?_
    exact Submodule.pi_mono fun i _ => ((F i).layer_le_ordinary a).trans ((F i).ordinary.antitone ha)

noncomputable def pi (F : ∀ i, MultidegreeLieFiltration σ (L i) s bound) :
    MultidegreeLieFiltration σ (∀ i, L i) s bound where
  ordinary := NilpotentLieFiltration.pi (fun i => (F i).ordinary)
  layer a := Submodule.pi Set.univ (fun i => (F i).layer a)
  antitone _ _ h := Submodule.pi_mono (fun i _ => (F i).antitone h)
  zero_eq_top := by simp only [zero_eq_top, Submodule.pi_top]
  lie_mem hx hy i hi := (F i).lie_mem (hx i hi) (hy i hi)
  terminal a ha := by
    simp only [show ∀ i, (F i).layer a = ⊥ from fun i => (F i).terminal a ha, Submodule.pi_univ_bot]
  degree_eq := pi_degree_eq F

@[simp] theorem mem_pi_layer (F : ∀ i, MultidegreeLieFiltration σ (L i) s bound)
    (a : σ → ℕ) (x : ∀ i, L i) :
    x ∈ (pi F).layer a ↔ ∀ i, x i ∈ (F i).layer a := by
  simp only [pi, Submodule.mem_pi, Set.mem_univ, forall_true_left]

def piLayerEquiv (F : ∀ i, MultidegreeLieFiltration σ (L i) s bound) (a : σ → ℕ) :
    (∀ i, (F i).layer a) ≃ₗ[ℚ] (pi F).layer a where
  toFun x := ⟨fun i => x i, (mem_pi_layer F a _).mpr (fun i => (x i).property)⟩
  invFun x i := ⟨x.val i, (mem_pi_layer F a _).mp x.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def squarefreeAdaptedModule : Submodule ℚ (SquarefreePolynomial ι L) where
  carrier := {x | ∀ a : SquarefreeIndex ι,
    squarefreePolynomialEquiv x a ∈ F.layer (blockDegree π a.val) ∧
      (a.val = 0 → squarefreePolynomialEquiv x a = 0)}
  zero_mem' := by
    intro a
    simp only [map_zero, Pi.zero_apply]
    exact ⟨(F.layer _).zero_mem, fun _ => True.intro⟩
  add_mem' := by
    intro x y hx hy a
    simp only [map_add, Pi.add_apply]
    exact ⟨(F.layer _).add_mem (hx a).1 (hy a).1,
      fun ha => by rw [(hx a).2 ha, (hy a).2 ha, add_zero]⟩
  smul_mem' := by
    intro r x hx a
    simp only [map_smul, Pi.smul_apply]
    exact ⟨(F.layer _).smul_mem r (hx a).1,
      fun ha => by rw [(hx a).2 ha, smul_zero]⟩

theorem mem_squarefreeAdaptedModule (x : SquarefreePolynomial ι L) :
    x ∈ F.squarefreeAdaptedModule π ↔ ∀ a : SquarefreeIndex ι,
      squarefreePolynomialEquiv x a ∈ F.layer (blockDegree π a.val) ∧
        (a.val = 0 → squarefreePolynomialEquiv x a = 0) := Iff.rfl

theorem squarefreeMonomial_mem_adapted (a : SquarefreeIndex ι) (ha : a.val ≠ 0)
    (v : L) (hv : v ∈ F.layer (blockDegree π a.val)) :
    squarefreeMonomial a v ∈ F.squarefreeAdaptedModule π := by
  intro b
  by_cases hab : a = b
  · subst b
    rw [squarefreePolynomialEquiv_monomial_self]
    exact ⟨hv, fun he => False.elim (ha he)⟩
  · rw [squarefreePolynomialEquiv_monomial_ne a b hab v]
    exact ⟨(F.layer _).zero_mem, fun _ => rfl⟩

theorem squarefreeMonomial_component_mem (x : SquarefreePolynomial ι L)
    (hx : x ∈ F.squarefreeAdaptedModule π) (a : SquarefreeIndex ι) :
    squarefreeMonomial a (squarefreePolynomialEquiv x a) ∈ F.squarefreeAdaptedModule π := by
  by_cases ha : a.val = 0
  · rw [(hx a).2 ha, map_zero]
    exact (F.squarefreeAdaptedModule π).zero_mem
  · exact F.squarefreeMonomial_mem_adapted π a ha _ (hx a).1

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def dilationPairLayer (q : ℚ) (a : σ → ℕ) : Submodule ℚ (L × L) :=
  scaledPairLayer (F.layer a) (F.strictUpperLayer a).toSubmodule (q ^ ∑ i, a i)

theorem mem_dilationPairLayer (q : ℚ) (a : σ → ℕ) (x : L × L) :
    x ∈ F.dilationPairLayer q a ↔ x.1 ∈ F.layer a ∧ x.2 ∈ F.layer a ∧
      x.1 - q ^ (∑ i, a i) • x.2 ∈ F.strictUpperLayer a := Iff.rfl

theorem dilationPairLayer_antitone (q : ℚ) : Antitone (F.dilationPairLayer q) := by
  intro a b hab x hx
  by_cases heq : a = b
  · subst b
    exact hx
  have hlt : a < b := lt_iff_le_not_ge.mpr ⟨hab, fun hba => heq (le_antisymm hab hba)⟩
  refine ⟨F.antitone hab hx.1, F.antitone hab hx.2.1, ?_⟩
  change x.1 - q ^ (∑ i, a i) • x.2 ∈ F.strictUpperLayer a
  have hdiff : x.1 - q ^ (∑ i, a i) • x.2 =
      (x.1 - q ^ (∑ i, b i) • x.2) + (q ^ (∑ i, b i) - q ^ (∑ i, a i)) • x.2 := by
    rw [sub_smul]
    abel
  rw [hdiff]
  exact (F.strictUpperLayer a).add_mem (F.strictUpperLayer_antitone hab hx.2.2)
    ((F.strictUpperLayer a).smul_mem _ (F.layer_le_strictUpperLayer hlt hx.2.1))

theorem dilationPairLayer_lie_mem (q : ℚ) {a b : σ → ℕ} {x y : L × L}
    (hx : x ∈ F.dilationPairLayer q a) (hy : y ∈ F.dilationPairLayer q b) :
    ⁅x, y⁆ ∈ F.dilationPairLayer q (a + b) := by
  refine ⟨F.lie_mem hx.1 hy.1, F.lie_mem hx.2.1 hy.2.1, ?_⟩
  change ⁅x.1, y.1⁆ - q ^ (∑ i, (a + b) i) • ⁅x.2, y.2⁆ ∈ F.strictUpperLayer (a + b)
  have hdiff : ⁅x.1, y.1⁆ - q ^ (∑ i, (a + b) i) • ⁅x.2, y.2⁆ =
      ⁅x.1 - q ^ (∑ i, a i) • x.2, y.1⁆ +
        q ^ (∑ i, a i) • ⁅x.2, y.1 - q ^ (∑ i, b i) • y.2⁆ := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, sub_lie, lie_sub,
      smul_lie, lie_smul, smul_sub, smul_smul, pow_add]
    abel
  rw [hdiff]
  have h₁ := F.strictUpper_lie_layer hx.2.2 hy.1
  have h₂ := F.layer_lie_strictUpper hx.2.1 hy.2.2
  rw [scaledPairDifference_apply] at h₁ h₂
  exact (F.strictUpperLayer (a + b)).add_mem h₁ ((F.strictUpperLayer (a + b)).smul_mem _ h₂)

theorem dilationPairLayer_le_ordinary (q : ℚ) (a : σ → ℕ) :
    F.dilationPairLayer q a ≤ F.ordinary.dilationPairLayer q (∑ i, a i) := by
  intro x hx
  exact ⟨F.layer_le_ordinary a hx.1, F.layer_le_ordinary a hx.2.1,
    F.strictUpperLayer_le_ordinary a hx.2.2⟩

theorem dilationPairLayer_le_subalgebra (q : ℚ) (a : σ → ℕ) (ha : 1 ≤ ∑ i, a i) :
    F.dilationPairLayer q a ≤ (F.ordinary.dilationPairSubalgebra q).toSubmodule :=
  (F.dilationPairLayer_le_ordinary q a).trans (F.ordinary.dilationPairLayer_antitone q ha)

theorem dilationPairLayer_terminal (q : ℚ) (a : σ → ℕ) (ha : ¬a ≤ bound) :
    F.dilationPairLayer q a = ⊥ := by
  apply bot_unique
  intro x hx
  change x = 0
  apply Prod.ext
  · exact (Submodule.mem_bot ℚ).mp (F.terminal a ha ▸ hx.1)
  · exact (Submodule.mem_bot ℚ).mp (F.terminal a ha ▸ hx.2.1)

theorem dilationPairLayer_top_relation (q : ℚ) {x : L × L}
    (hx : x ∈ F.dilationPairLayer q bound) : x.1 = q ^ (∑ i, bound i) • x.2 := by
  have h : x.1 - q ^ (∑ i, bound i) • x.2 ∈ F.strictUpperLayer bound := hx.2.2
  rw [F.strictUpperLayer_top, LieSubmodule.mem_bot, sub_eq_zero] at h
  exact h

theorem dilationPairLayer_diagonal (q : ℚ) (a : σ → ℕ) {x : L} (hx : x ∈ F.layer a) :
    (q ^ (∑ i, a i) • x, x) ∈ F.dilationPairLayer q a :=
  ⟨(F.layer a).smul_mem _ hx, hx, by simp⟩

theorem dilationPairLayer_of_strictUpper (q : ℚ) (a : σ → ℕ) {x y : L}
    (hx : x ∈ F.strictUpperLayer a) (hy : y ∈ F.strictUpperLayer a) :
    (x, y) ∈ F.dilationPairLayer q a :=
  ⟨F.strictUpperLayer_le_layer a hx, F.strictUpperLayer_le_layer a hy,
    (F.strictUpperLayer a).sub_mem hx ((F.strictUpperLayer a).smul_mem _ hy)⟩

noncomputable def dilationPairLayerEquiv (q : ℚ) (a : σ → ℕ) :
    (F.strictUpperLayer a × F.layer a) ≃ₗ[ℚ] F.dilationPairLayer q a :=
  scaledPairLayerEquiv (F.layer a) (F.strictUpperLayer a).toSubmodule
    (F.strictUpperLayer_le_layer a) (q ^ ∑ i, a i)

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.NormalizedFiberPolynomialBound
noncomputable section
namespace OAI


namespace Erdos3

open scoped Matrix NNReal

theorem integerFiber_polynomial_error {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (v : I → ℤ) (hv : v ∈ pivotFullImage A B)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) (hT : ∀ j, 0 < T j)
    (f : (J → ℝ) × (I → ℝ) → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    {R G U V C L ρ : ℝ} (h : ℕ) (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hscale : ∀ j, ρ ≤ T j) (hsmall : (A.det.natAbs : ℝ) ≤ ρ)
    (hcoeff : ∀ i j, |(A i j : ℝ)| ≤ C * L ^ h)
    (hsupport : ∀ p, R < ‖p‖ → f p = 0)
    (hindex : ((pivotFullImage A B).toAddSubgroup.index : ℝ) ≤ G)
    (hinv : ‖(normalizedPivotEquiv A hA S P hS hP).symm.toContinuousLinearMap‖ ≤ U)
    (hcol : ‖matrixSupCLM (normalizedIntegerColumns B T P)‖ ≤ V) :
    |scaledIntegerFiberOutputMass A B S P T f v -
        ((pivotFullImage A B).toAddSubgroup.index : ℝ) *
          normalizedFiberDensity A hA B S P T hS hP f (fun i => (v i : ℝ) / P i)| ≤
      (integerFiberErrorConstant (Fintype.card I) (Fintype.card J) G U V R K *
        ((Fintype.card I).factorial * C ^ Fintype.card I)) * L ^ (h * Fintype.card I) / ρ := by
  have hm : (0 : ℤ) < A.det.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hA
  have hδ : 0 ≤ (A.det.natAbs : ℝ) / ρ := div_nonneg (Nat.cast_nonneg _) hρ.le
  have hδ1 : (A.det.natAbs : ℝ) / ρ ≤ 1 := (div_le_one hρ).mpr hsmall
  have hmesh (j : J) : ((A.det.natAbs : ℤ) : ℝ) / T j ≤ (A.det.natAbs : ℝ) / ρ := by
    exact div_le_div_of_nonneg_left (by positivity) hρ (hscale j)
  have ht := integerFiber_uniform_quadrature A hA B v hv hm Int.dvd_natAbs_self
    S P T hS hP hT f hf hR hδ hδ1 hmesh hsupport hindex hinv hcol
  have hconst : 0 ≤ integerFiberErrorConstant (Fintype.card I) (Fintype.card J) G U V R K :=
    integerFiberErrorConstant_nonneg _ _ K ((Nat.cast_nonneg _).trans hindex)
      ((norm_nonneg _).trans hinv) hR
  have hdet := integerPivot_polynomial_period_bound A h hcoeff
  calc
    _ ≤ _ := ht
    _ ≤ integerFiberErrorConstant (Fintype.card I) (Fintype.card J) G U V R K *
        ((((Fintype.card I).factorial * C ^ Fintype.card I) * L ^ (h * Fintype.card I)) / ρ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdet hρ.le) hconst
    _ = _ := by ring

theorem integerFiber_c1_polynomial_error {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (v : I → ℤ) (hv : v ∈ pivotFullImage A B)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) (hT : ∀ j, 0 < T j)
    (f : (J → ℝ) × (I → ℝ) → ℝ) {K : ℝ≥0} (hf : ContDiff ℝ 1 f)
    (hderiv : ∀ p, ‖fderiv ℝ f p‖₊ ≤ K)
    {R G U V C L ρ : ℝ} (h : ℕ) (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hscale : ∀ j, ρ ≤ T j) (hsmall : (A.det.natAbs : ℝ) ≤ ρ)
    (hcoeff : ∀ i j, |(A i j : ℝ)| ≤ C * L ^ h)
    (hsupport : ∀ p, R < ‖p‖ → f p = 0)
    (hindex : ((pivotFullImage A B).toAddSubgroup.index : ℝ) ≤ G)
    (hinv : ‖(normalizedPivotEquiv A hA S P hS hP).symm.toContinuousLinearMap‖ ≤ U)
    (hcol : ‖matrixSupCLM (normalizedIntegerColumns B T P)‖ ≤ V) :
    |scaledIntegerFiberOutputMass A B S P T f v -
        ((pivotFullImage A B).toAddSubgroup.index : ℝ) *
          normalizedFiberDensity A hA B S P T hS hP f (fun i => (v i : ℝ) / P i)| ≤
      (integerFiberErrorConstant (Fintype.card I) (Fintype.card J) G U V R K *
        ((Fintype.card I).factorial * C ^ Fintype.card I)) * L ^ (h * Fintype.card I) / ρ :=
  integerFiber_polynomial_error A hA B v hv S P T hS hP hT f
    (lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by norm_num)) hderiv)
    h hR hρ hscale hsmall hcoeff hsupport hindex hinv hcol

end Erdos3


namespace Erdos3

open MeasureTheory
open scoped Matrix NNReal BigOperators

theorem normalizedIntegerFiber_polynomial_error {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (v : I → ℤ) (hv : v ∈ pivotFullImage A B)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) (hT : ∀ j, 0 < T j)
    (f : (J → ℝ) × (I → ℝ) → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    {R G U V C L ρ H : ℝ} (h : ℕ) (hR : 0 ≤ R) (hρ : 0 < ρ) (hH : 0 ≤ H)
    (hscaleS : ∀ i, ρ ≤ S i) (hscaleT : ∀ j, ρ ≤ T j) (hsmall : (A.det.natAbs : ℝ) ≤ ρ)
    (hcoeff : ∀ i j, |(A i j : ℝ)| ≤ C * L ^ h)
    (hsupport : ∀ p, R < ‖p‖ → f p = 0) (hmass : (∫ p, f p) = 1)
    (hsmallMass : (2 * R + 2) ^ (Fintype.card I + Fintype.card J) * K *
      ((A.det.natAbs : ℝ) / ρ) ≤ 1 / 2)
    (hbound : ∀ p, ‖f p‖ ≤ H)
    (hindex : ((pivotFullImage A B).toAddSubgroup.index : ℝ) ≤ G)
    (hinv : ‖(normalizedPivotEquiv A hA S P hS hP).symm.toContinuousLinearMap‖ ≤ U)
    (hcol : ‖matrixSupCLM (normalizedIntegerColumns B T P)‖ ≤ V) :
    0 < scaledInputMass f S T ∧
      |normalizedIntegerFiberOutputMass A B S P T f v -
        ((pivotFullImage A B).toAddSubgroup.index : ℝ) *
          normalizedFiberDensity A hA B S P T hS hP f (fun i => (v i : ℝ) / P i)| ≤
      (normalizedFiberErrorConstant (Fintype.card I) (Fintype.card J) G U V R H K *
        ((Fintype.card I).factorial * C ^ Fintype.card I)) * L ^ (h * Fintype.card I) / ρ := by
  have hm : (0 : ℤ) < A.det.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hA
  have hq1 : (1 : ℝ) ≤ A.det.natAbs := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hA))
  have hδ : 0 ≤ (A.det.natAbs : ℝ) / ρ := div_nonneg (Nat.cast_nonneg _) hρ.le
  have hδ1 : (A.det.natAbs : ℝ) / ρ ≤ 1 := (div_le_one hρ).mpr hsmall
  have hmeshS (i) : 1 / S i ≤ (A.det.natAbs : ℝ) / ρ :=
    (div_le_div_of_nonneg_left zero_le_one hρ (hscaleS i)).trans
      (div_le_div_of_nonneg_right hq1 hρ.le)
  have hmeshT (j) : ((A.det.natAbs : ℤ) : ℝ) / T j ≤ (A.det.natAbs : ℝ) / ρ :=
    div_le_div_of_nonneg_left (by positivity) hρ (hscaleT j)
  have ht := normalizedIntegerFiber_uniform_error A hA B v hv hm Int.dvd_natAbs_self
    S P T hS hP hT f hf hR hδ hδ1 hH hmeshS hmeshT hsupport hmass hsmallMass hbound hindex hinv hcol
  refine ⟨ht.1, ht.2.trans ?_⟩
  have hG : 0 ≤ G := (Nat.cast_nonneg _).trans hindex
  have hU : 0 ≤ U := (norm_nonneg _).trans hinv
  have hbase := integerFiberErrorConstant_nonneg (Fintype.card I) (Fintype.card J) (V := V) K hG hU hR
  have hconst : 0 ≤ normalizedFiberErrorConstant (Fintype.card I) (Fintype.card J) G U V R H K := by
    unfold normalizedFiberErrorConstant
    positivity
  have hdet := integerPivot_polynomial_period_bound A h hcoeff
  calc
    _ ≤ normalizedFiberErrorConstant (Fintype.card I) (Fintype.card J) G U V R H K *
        ((((Fintype.card I).factorial * C ^ Fintype.card I) * L ^ (h * Fintype.card I)) / ρ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdet hρ.le) hconst
    _ = _ := by ring

theorem normalizedIntegerFiber_c1_probability_error {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (v : I → ℤ) (hv : v ∈ pivotFullImage A B)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) (hT : ∀ j, 0 < T j)
    (f : (J → ℝ) × (I → ℝ) → ℝ) (hf0 : ∀ p, 0 ≤ f p) {K : ℝ≥0} (hf : ContDiff ℝ 1 f)
    (hderiv : ∀ p, ‖fderiv ℝ f p‖₊ ≤ K)
    {R G U V C L ρ H : ℝ} (h : ℕ) (hR : 0 ≤ R) (hρ : 0 < ρ) (hH : 0 ≤ H)
    (hscaleS : ∀ i, ρ ≤ S i) (hscaleT : ∀ j, ρ ≤ T j) (hsmall : (A.det.natAbs : ℝ) ≤ ρ)
    (hcoeff : ∀ i j, |(A i j : ℝ)| ≤ C * L ^ h)
    (hsupport : ∀ p, R < ‖p‖ → f p = 0) (hmass : (∫ p, f p) = 1)
    (hsmallMass : (2 * R + 2) ^ (Fintype.card I + Fintype.card J) * K *
      ((A.det.natAbs : ℝ) / ρ) ≤ 1 / 2)
    (hbound : ∀ p, ‖f p‖ ≤ H)
    (hindex : ((pivotFullImage A B).toAddSubgroup.index : ℝ) ≤ G)
    (hinv : ‖(normalizedPivotEquiv A hA S P hS hP).symm.toContinuousLinearMap‖ ≤ U)
    (hcol : ‖matrixSupCLM (normalizedIntegerColumns B T P)‖ ≤ V) :
    ∃ hM : 0 < scaledInputMass f S T,
      |(∏ i, P i) * (integerImagePMF A B f hf0 S T hS hT hsupport hM v).toReal -
        ((pivotFullImage A B).toAddSubgroup.index : ℝ) *
          normalizedFiberDensity A hA B S P T hS hP f (fun i => (v i : ℝ) / P i)| ≤
      (normalizedFiberErrorConstant (Fintype.card I) (Fintype.card J) G U V R H K *
        ((Fintype.card I).factorial * C ^ Fintype.card I)) * L ^ (h * Fintype.card I) / ρ := by
  have ht := normalizedIntegerFiber_polynomial_error A hA B v hv S P T hS hP hT f
    (lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by norm_num)) hderiv)
    h hR hρ hH hscaleS hscaleT hsmall hcoeff hsupport hmass hsmallMass hbound hindex hinv hcol
  refine ⟨ht.1, ?_⟩
  rw [← normalizedIntegerFiberOutputMass_pmf A B f hf0 S P T hS hT hsupport ht.1 v]
  exact ht.2

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SplitPivotParameter
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem splitPivotDensity_norm_le_cap {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (B : (J → ℝ) →L[ℝ] (I → ℝ))
    (C : (N → ℝ) →L[ℝ] (I → ℝ)) {f : (J → ℝ) × (I → ℝ) → ℝ} {g : (N → ℝ) → ℝ}
    (R H S : ℝ≥0) (hf : Continuous f) (hg : Continuous g)
    (hfs : ∀ p, (R : ℝ) < ‖p‖ → f p = 0) (hgs : ∀ n, (S : ℝ) < ‖n‖ → g n = 0)
    (hfb : ∀ p, ‖f p‖ ≤ H) (hg0 : ∀ n, 0 ≤ g n) (hgmass : (∫ n, g n) = 1)
    (v : I → ℝ) :
    ‖pivotOutputDensity A (splitFreeColumns B C) (splitFreeProfile f g) v‖ ≤ pivotKernelCap J A R H := by
  rw [Real.norm_eq_abs, splitPivotDensity_formula A B C hf hg hfs hgs v]
  exact fixedKernelMixture_abs_le volume g _ (compactBox_integrable g hg S hgs) hg0 hgmass
    (fun n _ => pivotOutputDensity_norm_le_cap A B f R H hfs hfb (v-C n))

theorem splitPivotDensity_parameter_lipschitzOn {X I J N : Type*} [PseudoMetricSpace X]
    [Fintype I] [Fintype J] [Fintype N]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (B : (J → ℝ) →L[ℝ] (I → ℝ))
    (C : X → (N → ℝ) →L[ℝ] (I → ℝ)) (T : Set X) (L R K S : ℝ≥0)
    (hC : LipschitzOnWith L C T) {f : (J → ℝ) × (I → ℝ) → ℝ} {g : (N → ℝ) → ℝ}
    (hf : LipschitzWith K f) (hg : Continuous g)
    (hfs : ∀ p, (R : ℝ) < ‖p‖ → f p = 0) (hgs : ∀ n, (S : ℝ) < ‖n‖ → g n = 0)
    (hg0 : ∀ n, 0 ≤ g n) (hgmass : (∫ n, g n) = 1) (v : I → ℝ) :
    LipschitzOnWith (pivotKernelLip J A R K * L * S)
      (fun x => pivotOutputDensity A (splitFreeColumns B (C x)) (splitFreeProfile f g) v) T := by
  have hρ := pivotOutputDensity_lipschitz A B R K hf hfs
  have he : (fun x => pivotOutputDensity A (splitFreeColumns B (C x)) (splitFreeProfile f g) v) =
      (fun x => ∫ n, g n * pivotOutputDensity A B f (v-C x n)) :=
    funext (fun x => splitPivotDensity_formula A B (C x) hf.continuous hg hfs hgs v)
  rw [he]
  apply fixedKernelMixture_lipschitzOn volume g _ T _ (compactBox_integrable g hg S hgs) hg0 hgmass
  · intro x _
    exact compactBox_integrable _ (hg.mul (hρ.continuous.comp (by fun_prop))) S
      (fun n hn => by rw [hgs n hn, zero_mul])
  · intro n hn
    have hnS : ‖n‖ ≤ S := le_of_not_gt (fun h => hn (hgs n h))
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hdiff : dist (C x n) (C y n) ≤ (L : ℝ)*dist x y*S := by
      rw [dist_eq_norm]
      have hop : ‖C x n-C y n‖ ≤ ‖C x-C y‖*‖n‖ := (C x-C y).le_opNorm n
      have hxy : ‖C x-C y‖ ≤ (L : ℝ)*dist x y := by
        simpa only [dist_eq_norm] using hC.dist_le_mul x hx y hy
      exact hop.trans (mul_le_mul hxy hnS (norm_nonneg _) (by positivity))
    apply (hρ.dist_le_mul (v-C x n) (v-C y n)).trans
    rw [dist_sub_left]
    apply (mul_le_mul_of_nonneg_left hdiff (pivotKernelLip J A R K).coe_nonneg).trans_eq
    simp only [NNReal.coe_mul]
    ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealifiedMultidegree
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def rationalLieInclusion : L →ₗ⁅ℚ⁆ (ℝ ⊗[ℚ] L) where
  toLinearMap := TensorProduct.mk ℚ ℝ L 1
  map_lie' {x y} := by simp [LieAlgebra.ExtendScalars.bracket_tmul]

@[simp]
theorem rationalLieInclusion_apply (x : L) : rationalLieInclusion x = (1 : ℝ) ⊗ₜ[ℚ] x := rfl

theorem rationalLieInclusion_coordinates (e : Basis ι ℚ L) (x : L) (i : ι) :
    (e.baseChange ℝ).repr (rationalLieInclusion x) i = (e.repr x i : ℝ) := by
  simp [Basis.baseChange_repr_tmul, Algebra.smul_def]

theorem rationalLieInclusion_injective (e : Basis ι ℚ L) :
    Function.Injective (rationalLieInclusion : L →ₗ⁅ℚ⁆ (ℝ ⊗[ℚ] L)) := by
  intro x y h
  apply e.repr.injective
  ext i
  have hi := congrArg (fun z => (e.baseChange ℝ).repr z i) h
  rw [rationalLieInclusion_coordinates, rationalLieInclusion_coordinates] at hi
  exact_mod_cast hi

theorem realLieBasis_structure (e : Basis ι ℚ L) (i j k : ι) :
    (e.baseChange ℝ).repr ⁅e.baseChange ℝ i, e.baseChange ℝ j⁆ k =
      (lieStructureConstants e i j k : ℝ) := by
  simp [Basis.baseChange_apply, LieAlgebra.ExtendScalars.bracket_tmul,
    Basis.baseChange_repr_tmul, Algebra.smul_def, lieStructureConstants]

theorem realification_lowerCentralSeries_eq_bot {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) :
    LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) s = ⊥ := by
  have hreal : LieModule.lowerCentralSeries ℝ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) s = ⊥ := by
    rw [LieSubmodule.lowerCentralSeries_tensor_eq_baseChange, hnil, LieSubmodule.baseChange_bot]
  apply SetLike.coe_injective
  change (LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) s : Set (ℝ ⊗[ℚ] L)) = {0}
  rw [LieModule.coe_lowerCentralSeries_eq_int,
    ← LieModule.coe_lowerCentralSeries_eq_int ℝ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) s, hreal]
  rfl

namespace NilpotentLieBCHGroup

variable {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def realificationHom :
    NilpotentLieBCHGroup L s hnil →*
      NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) :=
  map rationalLieInclusion

@[simp]
theorem realificationHom_coord (g : NilpotentLieBCHGroup L s hnil) :
    (realificationHom g).coord = rationalLieInclusion g.coord := rfl

theorem realificationHom_injective (e : Basis ι ℚ L) :
    Function.Injective (realificationHom (hnil := hnil)) := by
  intro g h heq
  apply ext
  apply rationalLieInclusion_injective e
  exact congrArg coord heq

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def realLayer (i : ℕ) : LieIdeal ℝ (ℝ ⊗[ℚ] L) := (F.layerIdeal i).baseChange ℝ

theorem realLayer_antitone : Antitone F.realLayer := by
  intro i j hij
  exact Submodule.baseChange_mono ℝ (F.antitone hij)

theorem realLayer_one : F.realLayer 1 = ⊤ := by
  have h : F.layerIdeal 1 = ⊤ := by
    ext a
    change a ∈ F.layer 1 ↔ a ∈ (⊤ : Submodule ℚ L)
    rw [F.one_eq_top]
  simp only [realLayer, h, LieSubmodule.baseChange_top]

theorem realLayer_terminal : F.realLayer (s + 1) = ⊥ := by
  have h : F.layerIdeal (s + 1) = ⊥ := by
    ext a
    change a ∈ F.layer (s + 1) ↔ a ∈ (⊥ : Submodule ℚ L)
    rw [F.terminal]
  simp only [realLayer, h, LieSubmodule.baseChange_bot]

theorem lie_realLayer_le (i j : ℕ) : ⁅F.realLayer i, F.realLayer j⁆ ≤ F.realLayer (i + j) := by
  have h : ⁅F.layerIdeal i, F.layerIdeal j⁆ ≤ F.layerIdeal (i + j) := by
    rw [LieSubmodule.lie_le_iff]
    exact fun a ha b hb => F.lie_mem ha hb
  rw [realLayer, realLayer, ← LieSubmodule.lie_baseChange]
  exact Submodule.baseChange_mono ℝ h

theorem realLayer_lie_mem {i j : ℕ} {a b : ℝ ⊗[ℚ] L}
    (ha : a ∈ F.realLayer i) (hb : b ∈ F.realLayer j) : ⁅a, b⁆ ∈ F.realLayer (i + j) :=
  F.lie_realLayer_le i j (LieSubmodule.lie_mem_lie ha hb)

noncomputable def realification : NilpotentLieFiltration (ℝ ⊗[ℚ] L) s where
  layer i := (F.realLayer i).toSubmodule.restrictScalars ℚ
  antitone := F.realLayer_antitone
  one_eq_top := by rw [F.realLayer_one]; rfl
  lie_mem := F.realLayer_lie_mem
  terminal := by rw [F.realLayer_terminal]; rfl

theorem rational_inclusion_mem_realLayer {i : ℕ} {a : L} (ha : a ∈ F.layer i) :
    rationalLieInclusion a ∈ F.realLayer i :=
  LieSubmodule.tmul_mem_baseChange_of_mem 1 ha

theorem realificationHom_mem_subgroup {i : ℕ} {g : F.Group} (hg : g ∈ F.subgroup i) :
    NilpotentLieBCHGroup.realificationHom g ∈ F.realification.subgroup i :=
  F.rational_inclusion_mem_realLayer hg

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped TensorProduct BigOperators

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def realLayer (a : σ → ℕ) : LieIdeal ℝ (ℝ ⊗[ℚ] L) := (F.layerIdeal a).baseChange ℝ

theorem realLayer_antitone : Antitone F.realLayer :=
  fun _ _ h => Submodule.baseChange_mono ℝ (F.antitone h)

theorem realLayer_zero : F.realLayer 0 = ⊤ := by
  have h : F.layerIdeal 0 = ⊤ := by
    ext x
    change x ∈ F.layer 0 ↔ x ∈ (⊤ : Submodule ℚ L)
    rw [F.zero_eq_top]
  simp only [realLayer, h, LieSubmodule.baseChange_top]

theorem realLayer_terminal (a : σ → ℕ) (ha : ¬a ≤ bound) : F.realLayer a = ⊥ := by
  have h : F.layerIdeal a = ⊥ := by
    ext x
    change x ∈ F.layer a ↔ x ∈ (⊥ : Submodule ℚ L)
    rw [F.terminal a ha]
  simp only [realLayer, h, LieSubmodule.baseChange_bot]

theorem realLayer_lie_mem {a b : σ → ℕ} {x y : ℝ ⊗[ℚ] L}
    (hx : x ∈ F.realLayer a) (hy : y ∈ F.realLayer b) : ⁅x, y⁆ ∈ F.realLayer (a + b) := by
  have h : ⁅F.layerIdeal a, F.layerIdeal b⁆ ≤ F.layerIdeal (a + b) := by
    rw [LieSubmodule.lie_le_iff]
    exact fun x hx y hy => F.lie_mem hx hy
  have hreal : ⁅F.realLayer a, F.realLayer b⁆ ≤ F.realLayer (a + b) := by
    rw [realLayer, realLayer, ← LieSubmodule.lie_baseChange]
    exact Submodule.baseChange_mono ℝ h
  exact hreal (LieSubmodule.lie_mem_lie hx hy)

theorem realLayer_degree_eq (n : ℕ) :
    (F.ordinary.realLayer n).toSubmodule =
      ⨆ (a : σ → ℕ) (_ha : n ≤ ∑ i, a i), (F.realLayer a).toSubmodule := by
  change (F.ordinary.layer n).baseChange ℝ =
    ⨆ (a : σ → ℕ) (_ha : n ≤ ∑ i, a i), (F.layer a).baseChange ℝ
  rw [F.degree_eq]
  simp only [real_baseChange_iSup]

noncomputable def realification : MultidegreeLieFiltration σ (ℝ ⊗[ℚ] L) s bound where
  ordinary := F.ordinary.realification
  layer a := (F.realLayer a).toSubmodule.restrictScalars ℚ
  antitone := F.realLayer_antitone
  zero_eq_top := by rw [F.realLayer_zero]; rfl
  lie_mem := F.realLayer_lie_mem
  terminal a ha := by rw [F.realLayer_terminal a ha]; rfl
  degree_eq n := by
    change (F.ordinary.realLayer n).toSubmodule.restrictScalars ℚ = _
    rw [F.realLayer_degree_eq]
    simp only [real_restrictScalars_iSup]

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedImageMask
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped Matrix NNReal BigOperators

noncomputable def maskedIntegerImageDensity {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (P : I → ℝ) (f : (I → ℝ) → ℝ)
    (v : I → ℤ) : ℝ := by
  classical
  exact if v ∈ pivotFullImage A B then
    ((pivotFullImage A B).toAddSubgroup.index : ℝ) * f (fun i => (v i : ℝ) / P i) else 0

theorem maskedIntegerImageDensity_error {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (P : I → ℝ) (f g : (I → ℝ) → ℝ)
    {G ε : ℝ} (hε : 0 ≤ ε)
    (hindex : ((pivotFullImage A B).toAddSubgroup.index : ℝ) ≤ G)
    (hfg : ∀ x, |f x - g x| ≤ ε) (v : I → ℤ) :
    |maskedIntegerImageDensity A B P f v - maskedIntegerImageDensity A B P g v| ≤ G * ε := by
  classical
  by_cases hv : v ∈ pivotFullImage A B
  · simp only [maskedIntegerImageDensity, hv, ite_true, ← mul_sub, abs_mul]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (pivotFullImage A B).toAddSubgroup.index from Nat.cast_nonneg _)]
    exact mul_le_mul hindex (hfg _) (abs_nonneg _) ((Nat.cast_nonneg _).trans hindex)
  · simp only [maskedIntegerImageDensity, hv, ite_false, sub_self, abs_zero]
    exact mul_nonneg ((Nat.cast_nonneg _).trans hindex) hε

theorem normalizedIntegerImage_polynomial_error {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) (hT : ∀ j, 0 < T j)
    (f : (J → ℝ) × (I → ℝ) → ℝ) (hf0 : ∀ p, 0 ≤ f p) {K : ℝ≥0} (hf : LipschitzWith K f)
    {R G U V C L ρ H : ℝ} (h : ℕ) (hR : 0 ≤ R) (hρ : 0 < ρ) (hH : 0 ≤ H)
    (hscaleS : ∀ i, ρ ≤ S i) (hscaleT : ∀ j, ρ ≤ T j) (hsmall : (A.det.natAbs : ℝ) ≤ ρ)
    (hcoeff : ∀ i j, |(A i j : ℝ)| ≤ C * L ^ h)
    (hsupport : ∀ p, R < ‖p‖ → f p = 0) (hmass : (∫ p, f p) = 1)
    (hsmallMass : (2 * R + 2) ^ (Fintype.card I + Fintype.card J) * K *
      ((A.det.natAbs : ℝ) / ρ) ≤ 1 / 2)
    (hbound : ∀ p, ‖f p‖ ≤ H)
    (hindex : ((pivotFullImage A B).toAddSubgroup.index : ℝ) ≤ G)
    (hinv : ‖(normalizedPivotEquiv A hA S P hS hP).symm.toContinuousLinearMap‖ ≤ U)
    (hcol : ‖matrixSupCLM (normalizedIntegerColumns B T P)‖ ≤ V) :
    ∃ hM : 0 < scaledInputMass f S T, ∀ v,
      |(∏ i, P i) * (integerImagePMF A B f hf0 S T hS hT hsupport hM v).toReal -
        maskedIntegerImageDensity A B P (normalizedFiberDensity A hA B S P T hS hP f) v| ≤
      (normalizedFiberErrorConstant (Fintype.card I) (Fintype.card J) G U V R H K *
        ((Fintype.card I).factorial * C ^ Fintype.card I)) * L ^ (h * Fintype.card I) / ρ := by
  classical
  have ht0 := normalizedIntegerFiber_polynomial_error A hA B 0 (Submodule.zero_mem _)
    S P T hS hP hT f hf h hR hρ hH hscaleS hscaleT hsmall hcoeff hsupport hmass
    hsmallMass hbound hindex hinv hcol
  refine ⟨ht0.1, fun v => ?_⟩
  rw [← normalizedIntegerFiberOutputMass_pmf A B f hf0 S P T hS hT hsupport ht0.1 v]
  by_cases hv : v ∈ pivotFullImage A B
  · simp only [maskedIntegerImageDensity, hv, ite_true]
    exact (normalizedIntegerFiber_polynomial_error A hA B v hv
      S P T hS hP hT f hf h hR hρ hH hscaleS hscaleT hsmall hcoeff hsupport hmass
      hsmallMass hbound hindex hinv hcol).2
  · rw [normalizedIntegerFiberOutputMass_zero_off_image A B S P T f v hv]
    simp only [maskedIntegerImageDensity, hv, ite_false, sub_self, abs_zero]
    exact (abs_nonneg _).trans ht0.2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.NormalizedJetDensitySupport
noncomputable section
namespace OAI


namespace Erdos3

open MeasureTheory

variable {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]

theorem splitFreeProfile_integrable {f : (J → ℝ) × (I → ℝ) → ℝ}
    {g : (N → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) {R S : ℝ}
    (hfs : ∀ p, R < ‖p‖ → f p = 0) (hgs : ∀ n, S < ‖n‖ → g n = 0) :
    Integrable (splitFreeProfile f g) := by
  apply (splitFreeProfile_continuous hf hg).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : (J ⊕ N → ℝ) × (I → ℝ)) (max R S))
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hp (splitFreeProfile_zero_outside hfs hgs p h)

theorem splitFreeProfile_integral {f : (J → ℝ) × (I → ℝ) → ℝ}
    {g : (N → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) {R S : ℝ}
    (hfs : ∀ p, R < ‖p‖ → f p = 0) (hgs : ∀ n, S < ‖n‖ → g n = 0) :
    (∫ p, splitFreeProfile f g p) = (∫ p, f p) * ∫ n, g n := by
  have hfi : Integrable f := by
    apply hf.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : (J → ℝ) × (I → ℝ)) R)
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    exact hp (hfs p h)
  have hi := splitFreeProfile_integrable hf hg hfs hgs
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  have heq (y : J ⊕ N → ℝ) :
      (∫ x : I → ℝ, splitFreeProfile f g (y, x)) =
        splitInputProfile (fun p : (J → ℝ) × (N → ℝ) => (∫ x, f (p.1, x)) * g p.2) y := by
    unfold splitFreeProfile splitInputProfile
    exact integral_mul_const (g (fun n => y (.inr n)))
      (fun x => f ((fun j => y (.inl j)), x))
  simp_rw [heq]
  rw [splitInputProfile_integral, Measure.volume_eq_prod,
    integral_prod_mul (fun y : J → ℝ => ∫ x, f (y, x)) g, ← integral_prod f hfi]
  rfl

omit [Fintype I] [Fintype J] [Fintype N] in
theorem splitFreeProfile_norm_le {f : (J → ℝ) × (I → ℝ) → ℝ}
    {g : (N → ℝ) → ℝ} {H Q : ℝ} (hH : 0 ≤ H)
    (hf : ∀ p, ‖f p‖ ≤ H) (hg : ∀ n, ‖g n‖ ≤ Q) (p) :
    ‖splitFreeProfile f g p‖ ≤ H * Q := by
  rw [splitFreeProfile, norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hH

end Erdos3


namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

noncomputable def normalizedJetDensity {Z P K α I J N : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (F : (J → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ P) (z : Z → ℝ) (rows : I → Finset α)
    (f : (J → ℝ) × (I → ℝ) → ℝ) (g : (N → ℝ) → ℝ) (x : P → ℝ) : (I → ℝ) → ℝ :=
  pivotOutputDensity A
    (splitFreeColumns F (polynomialColumns (fun o n => normalizedJetColumn (e n) input z (rows o)) x))
    (splitFreeProfile f g)

theorem normalizedJetDensity_law {Z P K α I J N : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (F : (J → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ P) (z : Z → ℝ) (rows : I → Finset α)
    {f : (J → ℝ) × (I → ℝ) → ℝ} {g : (N → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) {R S : ℝ}
    (hfs : ∀ u, R < ‖u‖ → f u = 0) (hgs : ∀ n, S < ‖n‖ → g n = 0)
    (hf0 : ∀ u, 0 ≤ f u) (hg0 : ∀ n, 0 ≤ g n) (x : P → ℝ) :
    (realDensityMeasure volume (splitFreeProfile f g)).map
      (fun u => A u.2 + F (fun j => u.1 (.inl j)) +
        fun o => booleanCoefficient (fun t => ∑ n, u.1 (.inr n) * ∏ k ∈ (e n).support,
          (normalizedCubeTuple input z x t k)^e n k) (rows o)) =
      realDensityMeasure volume (normalizedJetDensity A F e input z rows f g x) := by
  have he : (fun u : (J ⊕ N → ℝ) × (I → ℝ) => A u.2 +
      splitFreeColumns F (polynomialColumns (fun o n => normalizedJetColumn (e n) input z (rows o)) x) u.1) =
      (fun u : (J ⊕ N → ℝ) × (I → ℝ) => A u.2 + F (fun j => u.1 (.inl j)) +
        fun o => booleanCoefficient (fun t => ∑ n, u.1 (.inr n) * ∏ k ∈ (e n).support,
          (normalizedCubeTuple input z x t k)^e n k) (rows o)) := by
    funext u
    rw [splitFreeColumns_apply, ← add_assoc]
    congr 1
    funext o
    exact normalizedJetColumns_apply_coefficients e input z rows x (fun n => u.1 (.inr n)) o
  rw [← he]
  exact pivotOutputDensity_law A _ (splitFreeProfile_integrable hf hg hfs hgs)
    (splitFreeProfile_nonneg hf0 hg0)

theorem normalizedJetDensity_bounds {Z P K α I J N : Type*}
    [Fintype P] [DecidableEq P] [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (F : (J → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ P) (z : Z → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (rows : I → Finset α) {degree : ℕ} (hd : ∀ n, (e n).sum (fun _ k => k) ≤ degree)
    (R H Kf S : ℝ≥0) {f : (J → ℝ) × (I → ℝ) → ℝ} {g : (N → ℝ) → ℝ}
    (hf : LipschitzWith Kf f) (hg : Continuous g)
    (hfs : ∀ u, (R : ℝ) < ‖u‖ → f u = 0) (hgs : ∀ n, (S : ℝ) < ‖n‖ → g n = 0)
    (hfb : ∀ u, ‖f u‖ ≤ H) (hg0 : ∀ n, 0 ≤ g n) (hgmass : (∫ n, g n) = 1) (v : I → ℝ) :
    (∀ x, ‖normalizedJetDensity A F e input z rows f g x v‖ ≤ pivotKernelCap J A R H) ∧
    LipschitzOnWith (pivotKernelLip J A R Kf *
      (Fintype.card N * polynomialBoxLip (Fintype.card P) degree (normalizedJetMass α degree)) * S)
      (fun x => normalizedJetDensity A F e input z rows f g x v) (Metric.closedBall 0 1) := by
  constructor
  · intro x
    exact splitPivotDensity_norm_le_cap A F _ R H S hf.continuous hg hfs hgs hfb hg0 hgmass v
  · exact splitPivotDensity_parameter_lipschitzOn A F _ (Metric.closedBall 0 1) _ R Kf S
      (normalizedJetColumns_lipschitzOn_box e input z hz rows hd) hf hg hfs hgs hg0 hgmass v

end Erdos3


namespace Erdos3

open scoped NNReal

noncomputable def normalizedJetOutputRadius {I J : Type*} [Fintype I] [Fintype J]
    (α N : Type*) [Fintype α] [Fintype N]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (F : (J → ℝ) →L[ℝ] (I → ℝ))
    (degree : ℕ) (R S : ℝ≥0) : ℝ≥0 :=
  (‖A.toContinuousLinearMap‖₊+‖F‖₊)*R + (Fintype.card N * normalizedJetMass α degree)*S

theorem normalizedJetDensity_zero_outside {Z P K α I J N : Type*}
    [Fintype P] [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (F : (J → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ P) (z : Z → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (rows : I → Finset α) {degree : ℕ} (hd : ∀ n, (e n).sum (fun _ k => k) ≤ degree)
    (R S : ℝ≥0) {f : (J → ℝ) × (I → ℝ) → ℝ} {g : (N → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfs : ∀ u, (R : ℝ) < ‖u‖ → f u = 0) (hgs : ∀ n, (S : ℝ) < ‖n‖ → g n = 0)
    (x : P → ℝ) (hx : ‖x‖ ≤ 1) (v : I → ℝ)
    (hv : (normalizedJetOutputRadius α N A F degree R S : ℝ) < ‖v‖) :
    normalizedJetDensity A F e input z rows f g x v = 0 := by
  have hmass (o) (n) : realPolynomialMass (normalizedJetColumn (e n) input z (rows o)) ≤
      (normalizedJetMass α degree : ℝ) := normalizedJetColumn_mass_le (e n) input z hz (rows o) (hd n)
  have hcols := polynomialColumns_norm_le_on_box _ (normalizedJetMass α degree).coe_nonneg hmass x hx
  exact splitPivotDensity_zero_outside A F _ hf hg hfs hgs hcols v hv

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RationalSpanCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem span_submodule_basis (P : Submodule ℚ L) (b : Basis κ ℚ P) :
    Submodule.span ℚ (Set.range (fun j => (b j : L))) = P := by
  change Submodule.span ℚ (Set.range (P.subtype ∘ b)) = P
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem real_span_rational_family (P : Submodule ℚ L) (v : κ → L)
    (hspan : Submodule.span ℚ (Set.range v) = P) :
    Submodule.span ℝ (Set.range (fun j => rationalLieInclusion (v j))) = P.baseChange ℝ := by
  rw [← hspan, Submodule.baseChange_span, ← Set.range_comp]
  rfl

theorem realification_layer_eq_span (n : ℕ) (v : κ → L)
    (hspan : Submodule.span ℚ (Set.range v) = (LieModule.lowerCentralSeries ℚ L L n).toSubmodule) :
    (LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) n : Set (ℝ ⊗[ℚ] L)) =
      (Submodule.span ℝ (Set.range (fun j => rationalLieInclusion (v j))) : Set (ℝ ⊗[ℚ] L)) := by
  calc
    _ = (LieModule.lowerCentralSeries ℝ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) n : Set (ℝ ⊗[ℚ] L)) := by
      rw [LieModule.coe_lowerCentralSeries_eq_int ℚ,
        LieModule.coe_lowerCentralSeries_eq_int ℝ]
    _ = ((LieModule.lowerCentralSeries ℚ L L n).baseChange ℝ : Set (ℝ ⊗[ℚ] L)) := by
      rw [LieSubmodule.lowerCentralSeries_tensor_eq_baseChange]
    _ = ((LieModule.lowerCentralSeries ℚ L L n).toSubmodule.baseChange ℝ : Set (ℝ ⊗[ℚ] L)) := rfl
    _ = _ := congrArg (fun P : Submodule ℝ (ℝ ⊗[ℚ] L) => (P : Set (ℝ ⊗[ℚ] L)))
      (real_span_rational_family _ v hspan).symm

theorem exists_finite_layer_spanning [Fintype ι] (e : Basis ι ℚ L) (n : ℕ) :
    ∃ d : ℕ, d ≤ Fintype.card ι ∧ ∃ v : Fin d → L,
      Submodule.span ℚ (Set.range v) = (LieModule.lowerCentralSeries ℚ L L n).toSubmodule := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  let P := (LieModule.lowerCentralSeries ℚ L L n).toSubmodule
  let b := Module.finBasis ℚ P
  refine ⟨finrank ℚ P, ?_, (fun j => (b j : L)), span_submodule_basis P b⟩
  simpa only [Module.finrank_eq_card_basis e] using P.finrank_le

theorem rationalLieInclusion_integer_combination [Fintype κ] (v : κ → L) (z : κ → ℤ) (m : ℕ) :
    rationalLieInclusion (∑ j, ((z j : ℚ) * (m : ℚ)) • v j) =
      ∑ j, ((z j : ℝ) * (m : ℝ)) • rationalLieInclusion (v j) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  rw [← algebraMap_smul ℝ ((z j : ℚ) * (m : ℚ))]
  simp only [map_mul, map_intCast, map_natCast]

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι κ η L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

theorem real_span_family_coordinates (e : Basis ι ℚ L) (v : κ → L) :
    (Submodule.span ℝ (Set.range (fun j => rationalLieInclusion (v j)))).map
        (e.baseChange ℝ).equivFun.toLinearMap =
      Submodule.span ℝ (Set.range (fun j i => (e.repr (v j) i : ℝ))) := by
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext j i
  exact rationalLieInclusion_coordinates e (v j) i

theorem real_span_family_mem_iff_coordinates (e : Basis ι ℚ L) (v : κ → L)
    (x : ℝ ⊗[ℚ] L) :
    x ∈ Submodule.span ℝ (Set.range (fun j => rationalLieInclusion (v j))) ↔
      (e.baseChange ℝ).equivFun x ∈
        Submodule.span ℝ (Set.range (fun j i => (e.repr (v j) i : ℝ))) := by
  rw [← real_span_family_coordinates e v, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply]

theorem real_span_sum_family (v : κ → L) (w : η → L) :
    Submodule.span ℝ (Set.range (fun j => rationalLieInclusion (Sum.elim v w j))) =
      Submodule.span ℝ (Set.range (fun j => rationalLieInclusion (v j))) ⊔
        Submodule.span ℝ (Set.range (fun j => rationalLieInclusion (w j))) := by
  have heq : (fun j => rationalLieInclusion (Sum.elim v w j)) =
      Sum.elim (fun j => rationalLieInclusion (v j)) (fun j => rationalLieInclusion (w j)) := by
    funext j
    cases j <;> rfl
  rw [heq, Set.Sum.elim_range, Submodule.span_union]

omit [Fintype ι] in
theorem span_conditional_basis (e : Basis ι ℚ L) (S : Set ι) [DecidablePred (· ∈ S)] :
    Submodule.span ℚ (Set.range (fun i => if i ∈ S then e i else 0)) =
      Submodule.span ℚ (e '' S) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (if i ∈ S then e i else 0) ∈ _
    split_ifs with h
    · exact Submodule.subset_span ⟨i, h, rfl⟩
    · exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    apply Submodule.subset_span
    exact ⟨i, by simp only [hi, ↓reduceIte]⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.DualLieAlgebra
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

abbrev DualLieAlgebra (L : Type*) [LieRing L] [LieAlgebra ℚ L] := DualNumber ℚ ⊗[ℚ] L

noncomputable def dualBaseLinear : DualLieAlgebra L →ₗ[ℚ] L :=
  (TensorProduct.lid ℚ L).toLinearMap.comp
    ((TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap.rTensor L)

noncomputable def dualTangentLinear : DualLieAlgebra L →ₗ[ℚ] L :=
  (TensorProduct.lid ℚ L).toLinearMap.comp ((TrivSqZeroExt.sndHom ℚ ℚ).rTensor L)

@[simp] theorem dualBaseLinear_tmul (r : DualNumber ℚ) (x : L) :
    dualBaseLinear (r ⊗ₜ[ℚ] x) = r.fst • x := rfl

@[simp] theorem dualTangentLinear_tmul (r : DualNumber ℚ) (x : L) :
    dualTangentLinear (r ⊗ₜ[ℚ] x) = r.snd • x := rfl

noncomputable def dualConstantLie : L →ₗ⁅ℚ⁆ DualLieAlgebra L where
  toLinearMap := TensorProduct.mk ℚ (DualNumber ℚ) L 1
  map_lie' {x y} := by simp [LieAlgebra.ExtendScalars.bracket_tmul]

noncomputable def dualInfinitesimal : L →ₗ[ℚ] DualLieAlgebra L :=
  TensorProduct.mk ℚ (DualNumber ℚ) L DualNumber.eps

@[simp] theorem dualBaseLinear_constant (x : L) : dualBaseLinear (dualConstantLie x) = x := by
  change (1 : ℚ) • x = x
  exact one_smul ℚ x

@[simp] theorem dualTangentLinear_constant (x : L) : dualTangentLinear (dualConstantLie x) = 0 := by
  change (0 : ℚ) • x = 0
  exact zero_smul ℚ x

@[simp] theorem dualBaseLinear_infinitesimal (x : L) : dualBaseLinear (dualInfinitesimal x) = 0 := by
  change (0 : ℚ) • x = 0
  exact zero_smul ℚ x

@[simp] theorem dualTangentLinear_infinitesimal (x : L) : dualTangentLinear (dualInfinitesimal x) = x := by
  change (1 : ℚ) • x = x
  exact one_smul ℚ x

theorem dualInfinitesimal_injective : Function.Injective (dualInfinitesimal (L := L)) := by
  intro x y h
  simpa only [dualTangentLinear_infinitesimal] using congrArg dualTangentLinear h

theorem dualLie_decomposition (z : DualLieAlgebra L) :
    z = dualConstantLie (dualBaseLinear z) + dualInfinitesimal (dualTangentLinear z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r x =>
    have hr : r = r.fst • (1 : DualNumber ℚ) + r.snd • DualNumber.eps := by
      ext <;> simp
    change r ⊗ₜ[ℚ] x = (1 : DualNumber ℚ) ⊗ₜ[ℚ] (r.fst • x) +
      DualNumber.eps ⊗ₜ[ℚ] (r.snd • x)
    calc
      _ = (r.fst • (1 : DualNumber ℚ) + r.snd • DualNumber.eps) ⊗ₜ[ℚ] x :=
        congrArg (fun a : DualNumber ℚ => a ⊗ₜ[ℚ] x) hr
      _ = _ := by rw [TensorProduct.add_tmul]; simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  | add x y hx hy =>
    calc
      _ = (dualConstantLie (dualBaseLinear x) + dualInfinitesimal (dualTangentLinear x)) +
          (dualConstantLie (dualBaseLinear y) + dualInfinitesimal (dualTangentLinear y)) :=
        congrArg₂ (· + ·) hx hy
      _ = _ := by simp only [map_add]; abel

private theorem ring_zero_lie {K : Type*} [LieRing K] (x : K) : ⁅(0 : K), x⁆ = 0 := zero_lie x
private theorem ring_lie_zero {K : Type*} [LieRing K] (x : K) : ⁅x, (0 : K)⁆ = 0 := lie_zero x

theorem dualBaseLinear_lie (x y : DualLieAlgebra L) :
    dualBaseLinear ⁅x, y⁆ = ⁅dualBaseLinear x, dualBaseLinear y⁆ := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | tmul q y =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, dualBaseLinear_tmul,
        TrivSqZeroExt.fst_mul, smul_lie, lie_smul, smul_smul, mul_comm]
    | add y z hy hz =>
      rw [LieRing.lie_add (r ⊗ₜ[ℚ] x) y z, map_add, hy, hz, map_add, LieRing.lie_add]
  | add x z hx hz => rw [LieRing.add_lie x z y, map_add, hx, hz, map_add, LieRing.add_lie]

noncomputable def dualBaseLie : DualLieAlgebra L →ₗ⁅ℚ⁆ L where
  toLinearMap := dualBaseLinear
  map_lie' {x y} := dualBaseLinear_lie x y

theorem dualInfinitesimal_lie (x y : L) : ⁅dualInfinitesimal x, dualInfinitesimal y⁆ = 0 := by
  change ⁅DualNumber.eps ⊗ₜ[ℚ] x, DualNumber.eps ⊗ₜ[ℚ] y⁆ = 0
  rw [LieAlgebra.ExtendScalars.bracket_tmul, DualNumber.eps_mul_eps, TensorProduct.zero_tmul]

theorem dualLie_lowerCentralSeries_eq_bot {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) :
    LieModule.lowerCentralSeries ℚ (DualLieAlgebra L) (DualLieAlgebra L) s = ⊥ := by
  have hdual : LieModule.lowerCentralSeries (DualNumber ℚ) (DualLieAlgebra L) (DualLieAlgebra L) s = ⊥ := by
    rw [LieSubmodule.lowerCentralSeries_tensor_eq_baseChange, hnil, LieSubmodule.baseChange_bot]
  apply SetLike.coe_injective
  change (LieModule.lowerCentralSeries ℚ (DualLieAlgebra L) (DualLieAlgebra L) s : Set (DualLieAlgebra L)) = {0}
  rw [LieModule.coe_lowerCentralSeries_eq_int,
    ← LieModule.coe_lowerCentralSeries_eq_int (DualNumber ℚ) (DualLieAlgebra L) (DualLieAlgebra L) s,
    hdual]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.SmoothSplitSampling
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

noncomputable def smoothSampleSum (S : ℝ) : ℝ :=
  ∑' k : ℤ, smoothProbabilityProfile ((k : ℝ) / S)

theorem smoothProfileSamples_summable {S : ℝ} (hS : 0 < S) :
    Summable (fun k : ℤ => smoothProbabilityProfile ((k : ℝ) / S)) := by
  have h : Summable (sampledWeight smoothProbabilityProfile 0 S) :=
    (hasSum_sum_of_ne_finset_zero (sampledWeight_zero_off_indices smoothProbabilityProfile
      (a := 0) hS smoothProbabilityProfile_zero_outside)).summable
  change Summable (fun k : ℤ => smoothProbabilityProfile (((k : ℝ) - 0) / S)) at h
  simpa only [sub_zero] using h

theorem smoothSampleSum_pos {S : ℝ} (hS : 0 < S) : 0 < smoothSampleSum S := by
  have h := (smoothProfileSamples_summable hS).le_tsum 0
    (fun k _ => (smoothProbabilityProfile_range _).1)
  simp only [Int.cast_zero, zero_div] at h
  exact smoothProbabilityProfile_pos_zero.trans_le h

theorem smoothSampleSum_error {S : ℝ} (hS : 1 ≤ S) :
    |smoothSampleSum S / S - 1| ≤ 4 * (probabilityProfileLipschitz : ℝ) / S := by
  have h := sampledWeightSum_error smoothProbabilityProfile smoothProbabilityProfile_lipschitz
    (a := 0) zero_le_one hS smoothProbabilityProfile_zero_outside
  rw [sampledWeightSum_eq_tsum _ (zero_lt_one.trans_le hS)
    smoothProbabilityProfile_zero_outside] at h
  simpa only [sub_zero, smoothSampleSum, smoothProbabilityProfile_integral,
    show (2 : ℝ) * 1 + 2 = 4 by norm_num] using h

noncomputable def smoothCoefficientPMF (S : ℝ) (hS : 0 < S) : PMF ℤ :=
  realWeightPMF (fun k => smoothProbabilityProfile ((k : ℝ) / S))
    (fun _ => (smoothProbabilityProfile_range _).1)
    (smoothProfileSamples_summable hS) (smoothSampleSum_pos hS)

theorem smoothCoefficientPMF_apply (S : ℝ) (hS : 0 < S) (k : ℤ) :
    (smoothCoefficientPMF S hS k).toReal = smoothProbabilityProfile ((k : ℝ) / S) / smoothSampleSum S :=
  realWeightPMF_apply _ _ _ _ k

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem smoothProductSamples_summable {I : Type*} [Fintype I]
    (S : I → ℝ) (hS : ∀ i, 0 < S i) :
    Summable (fun z : I → ℤ => smoothProductProfile I (fun i => (z i : ℝ) / S i)) := by
  have h := rectangularWeight_summable (smoothProductProfile I) (fun _ => 0) S hS
    (smoothProductProfile_zero_outside I)
  change Summable (fun z : I → ℤ =>
    smoothProductProfile I (fun i => ((z i : ℝ) - 0) / S i)) at h
  simpa only [sub_zero] using h

theorem smoothProductSamples_sum {I : Type*} [Fintype I]
    (S : I → ℝ) (hS : ∀ i, 0 < S i) :
    (∑' z : I → ℤ, smoothProductProfile I (fun i => (z i : ℝ) / S i)) =
      ∏ i, smoothSampleSum (S i) := by
  classical
  have h := rectangularWeightSum_eq_tsum (smoothProductProfile I) (fun _ => 0) S hS
    (smoothProductProfile_zero_outside I)
  change rectangularWeightSum (smoothProductProfile I) (fun _ => 0) S 1 =
    ∑' z : I → ℤ, smoothProductProfile I (fun i => ((z i : ℝ) - 0) / S i) at h
  simp only [sub_zero] at h
  rw [← h]
  simp only [rectangularWeightSum, rectangularWeightIndices, rectangularWeight,
    rectangularLatticePoint, sub_zero, smoothProductProfile]
  rw [← Finset.prod_univ_sum (fun i => sampledWeightIndices 0 (S i) 1)
    (fun i k => smoothProbabilityProfile ((k : ℝ) / S i))]
  apply Finset.prod_congr rfl
  intro i _
  have hi := sampledWeightSum_eq_tsum smoothProbabilityProfile (a := 0) (hS i)
    smoothProbabilityProfile_zero_outside
  simpa only [sampledWeightSum, sampledWeight, sub_zero, smoothSampleSum] using hi

theorem smoothProductSamples_sum_pos {I : Type*} [Fintype I]
    (S : I → ℝ) (hS : ∀ i, 0 < S i) :
    0 < ∑' z : I → ℤ, smoothProductProfile I (fun i => (z i : ℝ) / S i) := by
  rw [smoothProductSamples_sum S hS]
  exact Finset.prod_pos (fun i _ => smoothSampleSum_pos (hS i))

noncomputable def smoothProductPMF {I : Type*} [Fintype I]
    (S : I → ℝ) (hS : ∀ i, 0 < S i) : PMF (I → ℤ) :=
  realWeightPMF (fun z => smoothProductProfile I (fun i => (z i : ℝ) / S i))
    (fun _ => (smoothProductProfile_range I _).1)
    (smoothProductSamples_summable S hS) (smoothProductSamples_sum_pos S hS)

theorem smoothProductPMF_apply {I : Type*} [Fintype I]
    (S : I → ℝ) (hS : ∀ i, 0 < S i) (z : I → ℤ) :
    (smoothProductPMF S hS z).toReal = ∏ i, (smoothCoefficientPMF (S i) (hS i) (z i)).toReal := by
  rw [smoothProductPMF, realWeightPMF_apply, smoothProductSamples_sum S hS]
  simp only [smoothProductProfile, smoothCoefficientPMF_apply, Finset.prod_div_distrib]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

noncomputable def shiftedSmoothSampleSum (a S : ℝ) : ℝ :=
  ∑' k : ℤ, smoothProbabilityProfile (((k : ℝ) - a) / S)

theorem shiftedSmoothSamples_summable (a : ℝ) {S : ℝ} (hS : 0 < S) :
    Summable (fun k : ℤ => smoothProbabilityProfile (((k : ℝ) - a) / S)) :=
  (hasSum_sum_of_ne_finset_zero (sampledWeight_zero_off_indices smoothProbabilityProfile
    (a := a) hS smoothProbabilityProfile_zero_outside)).summable

theorem shiftedSmoothSampleSum_error (a : ℝ) {S : ℝ} (hS : 1 ≤ S) :
    |shiftedSmoothSampleSum a S / S - 1| ≤ 4 * (probabilityProfileLipschitz : ℝ) / S := by
  have he := sampledWeightSum_error smoothProbabilityProfile smoothProbabilityProfile_lipschitz
    (a := a) zero_le_one hS smoothProbabilityProfile_zero_outside
  rw [sampledWeightSum_eq_tsum _ (zero_lt_one.trans_le hS) smoothProbabilityProfile_zero_outside] at he
  simpa only [shiftedSmoothSampleSum, smoothProbabilityProfile_integral,
    show (2 : ℝ) * 1 + 2 = 4 by norm_num] using he

theorem shiftedSmoothSampleSum_pos (a : ℝ) {S : ℝ}
    (hS : 8 * (probabilityProfileLipschitz : ℝ) ≤ S) : 0 < shiftedSmoothSampleSum a S := by
  have hA : (1 : ℝ) ≤ probabilityProfileLipschitz := probabilityProfileLipschitz_one_le
  have hS1 : 1 ≤ S := by linarith
  have he := shiftedSmoothSampleSum_error a hS1
  have hsmall : 4 * (probabilityProfileLipschitz : ℝ) / S ≤ 1 / 2 :=
    (div_le_iff₀ (zero_lt_one.trans_le hS1)).mpr (by linarith)
  have hlo := (abs_le.mp (he.trans hsmall)).1
  have hpos : 0 < shiftedSmoothSampleSum a S / S := by linarith
  rcases div_pos_iff.mp hpos with h | h
  · exact h.1
  · linarith [h.2]

noncomputable def shiftedSmoothCoefficientPMF (a S : ℝ) (hS : 0 < S)
    (hZ : 0 < shiftedSmoothSampleSum a S) : PMF ℤ :=
  realWeightPMF (fun k => smoothProbabilityProfile (((k : ℝ) - a) / S))
    (fun _ => (smoothProbabilityProfile_range _).1) (shiftedSmoothSamples_summable a hS) hZ

theorem shiftedSmoothCoefficientPMF_apply (a S : ℝ) (hS : 0 < S)
    (hZ : 0 < shiftedSmoothSampleSum a S) (k : ℤ) :
    (shiftedSmoothCoefficientPMF a S hS hZ k).toReal =
      smoothProbabilityProfile (((k : ℝ) - a) / S) / shiftedSmoothSampleSum a S :=
  realWeightPMF_apply _ _ _ _ k

theorem shiftedSmoothProductSamples_sum {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) :
    (∑' z : I → ℤ, smoothProductProfile I (fun i => ((z i : ℝ) - a i) / S i)) =
      ∏ i, shiftedSmoothSampleSum (a i) (S i) := by
  classical
  have he := rectangularWeightSum_eq_tsum (smoothProductProfile I) a S hS
    (smoothProductProfile_zero_outside I)
  change rectangularWeightSum (smoothProductProfile I) a S 1 =
    ∑' z : I → ℤ, smoothProductProfile I (fun i => ((z i : ℝ) - a i) / S i) at he
  rw [← he]
  simp only [rectangularWeightSum, rectangularWeightIndices, rectangularWeight,
    rectangularLatticePoint, smoothProductProfile]
  rw [← Finset.prod_univ_sum (fun i => sampledWeightIndices (a i) (S i) 1)
    (fun i k => smoothProbabilityProfile (((k : ℝ) - a i) / S i))]
  apply Finset.prod_congr rfl
  intro i _
  have hi := sampledWeightSum_eq_tsum smoothProbabilityProfile (a := a i) (hS i)
    smoothProbabilityProfile_zero_outside
  exact hi

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem scaledInputWeightSum_splitSmoothProductProfile {I J : Type*}
    [Fintype I] [Fintype J] (S : I → ℝ) (T : J → ℝ)
    (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j) :
    scaledInputWeightSum (splitSmoothProductProfile J I) S T =
      (∏ i, smoothSampleSum (S i)) * ∏ j, smoothSampleSum (T j) := by
  have hscale : ∀ k, 0 < Sum.elim T S k := by intro k; cases k <;> simp [hS, hT]
  unfold scaledInputWeightSum
  rw [← splitInputProfile_sample_sum, splitSmoothProductProfile_join,
    smoothProductSamples_sum _ hscale]
  simp [Fintype.prod_sum_type, mul_comm]

theorem scaledInputMass_splitSmoothProductProfile_pos {I J : Type*}
    [Fintype I] [Fintype J] (S : I → ℝ) (T : J → ℝ)
    (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j) :
    0 < scaledInputMass (splitSmoothProductProfile J I) S T := by
  rw [scaledInputMass, scaledInputWeightSum_splitSmoothProductProfile S T hS hT]
  exact div_pos
    (mul_pos (Finset.prod_pos (fun i _ => smoothSampleSum_pos (hS i)))
      (Finset.prod_pos (fun j _ => smoothSampleSum_pos (hT j))))
    (mul_pos (Finset.prod_pos (fun i _ => hS i)) (Finset.prod_pos (fun j _ => hT j)))

theorem scaledInputPMF_splitSmoothProductProfile {I J : Type*}
    [Fintype I] [Fintype J] (S : I → ℝ) (T : J → ℝ)
    (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j)
    (hM : 0 < scaledInputMass (splitSmoothProductProfile J I) S T)
    (p : (I → ℤ) × (J → ℤ)) :
    (scaledInputPMF (splitSmoothProductProfile J I) (fun z => (splitSmoothProductProfile_range J I z).1)
      S T hS hT (splitSmoothProductProfile_zero_outside J I) hM p).toReal =
      (smoothProductPMF S hS p.1).toReal * (smoothProductPMF T hT p.2).toReal := by
  rw [scaledInputPMF_apply, scaledInputWeightSum_splitSmoothProductProfile S T hS hT]
  simp only [smoothProductPMF, realWeightPMF_apply, smoothProductSamples_sum S hS,
    smoothProductSamples_sum T hT,
    scaledIntegerWeight, splitSmoothProductProfile]
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem splitInputProfile_smooth (J I : Type*) [Fintype J] [Fintype I] :
    splitInputProfile (smoothSplitProfile J I) = smoothProductProfile (J ⊕ I) := by
  funext x
  unfold splitInputProfile
  rw [smoothSplitProfile_join]
  congr 1
  funext k
  cases k <;> rfl

theorem smoothSplit_weight_sum {I J : Type*} [Fintype I] [Fintype J]
    (S : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j) :
    scaledInputWeightSum (smoothSplitProfile J I) S T =
      (∏ i, smoothSampleSum (S i)) * (∏ j, smoothSampleSum (T j)) := by
  have hST : ∀ k, 0 < Sum.elim T S k := by
    intro k
    cases k with
    | inl j => exact hT j
    | inr i => exact hS i
  unfold scaledInputWeightSum
  rw [← splitInputProfile_sample_sum, splitInputProfile_smooth,
    smoothProductSamples_sum _ hST]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, mul_comm]

theorem smoothSplit_mass_pos {I J : Type*} [Fintype I] [Fintype J]
    (S : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j) :
    0 < scaledInputMass (smoothSplitProfile J I) S T := by
  rw [scaledInputMass, smoothSplit_weight_sum S T hS hT]
  exact div_pos
    (mul_pos (Finset.prod_pos (fun i _ => smoothSampleSum_pos (hS i)))
      (Finset.prod_pos (fun j _ => smoothSampleSum_pos (hT j))))
    (mul_pos (Finset.prod_pos (fun i _ => hS i)) (Finset.prod_pos (fun j _ => hT j)))

theorem smoothSplit_mass_product {I J : Type*} [Fintype I] [Fintype J]
    (S : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j) :
    scaledInputMass (smoothSplitProfile J I) S T =
      (∏ i, smoothSampleSum (S i) / S i) * (∏ j, smoothSampleSum (T j) / T j) := by
  rw [scaledInputMass, smoothSplit_weight_sum S T hS hT]
  simp only [Finset.prod_div_distrib, div_mul_div_comm]

theorem smoothSplit_inputPMF_apply {I J : Type*} [Fintype I] [Fintype J]
    (S : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j)
    (p : (I → ℤ) × (J → ℤ)) :
    (scaledInputPMF (smoothSplitProfile J I) (fun p => (smoothSplitProfile_range J I p).1)
      S T hS hT (smoothSplitProfile_zero_outside J I) (smoothSplit_mass_pos S T hS hT) p).toReal =
      (∏ i, (smoothCoefficientPMF (S i) (hS i) (p.1 i)).toReal) *
        (∏ j, (smoothCoefficientPMF (T j) (hT j) (p.2 j)).toReal) := by
  rw [scaledInputPMF_apply, smoothSplit_weight_sum S T hS hT]
  simp only [scaledIntegerWeight, smoothSplitProfile, smoothProductProfile,
    smoothCoefficientPMF_apply, Finset.prod_div_distrib, div_mul_div_comm]
  rw [mul_comm (∏ j, smoothProbabilityProfile ((p.2 j : ℝ) / T j))]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NormalizedSpatialReplacement
noncomputable section
namespace OAI


namespace Erdos3

open scoped BigOperators

theorem norm_weighted_density_mean_sub_le {X : Type*} (s : Finset X)
    (D a b : X → ℝ) (φ : X → ℂ) {ε : ℝ}
    (hD : ∀ x ∈ s, 0 ≤ D x) (hφ : ∀ x ∈ s, ‖φ x‖ ≤ 1)
    (hab : ∀ x ∈ s, |a x - b x| ≤ ε) :
    ‖(𝔼 x ∈ s, ((D x * a x : ℝ) : ℂ) * φ x) -
      (𝔼 x ∈ s, ((D x * b x : ℝ) : ℂ) * φ x)‖ ≤ ε * (𝔼 x ∈ s, D x) := by
  rw [← Finset.expect_sub_distrib]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  calc
    _ ≤ 𝔼 x ∈ s, ε * D x := by
      apply Finset.expect_le_expect
      intro x hx
      have heq : ((D x * a x : ℝ) : ℂ) * φ x - ((D x * b x : ℝ) : ℂ) * φ x =
          ((D x * (a x - b x) : ℝ) : ℂ) * φ x := by push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hD x hx)]
      calc
        _ ≤ D x * |a x - b x| * 1 :=
          mul_le_mul_of_nonneg_left (hφ x hx) (mul_nonneg (hD x hx) (abs_nonneg _))
        _ ≤ ε * D x := by
          rw [mul_one, mul_comm ε]
          exact mul_le_mul_of_nonneg_left (hab x hx) (hD x hx)
    _ = _ := (Finset.mul_expect s D ε).symm

theorem norm_weighted_density_mean_sub_le_of_mass {X : Type*} (s : Finset X)
    (D a b : X → ℝ) (φ : X → ℂ) {ε M : ℝ} (hε : 0 ≤ ε)
    (hD : ∀ x ∈ s, 0 ≤ D x) (hφ : ∀ x ∈ s, ‖φ x‖ ≤ 1)
    (hab : ∀ x ∈ s, |a x - b x| ≤ ε) (hM : (𝔼 x ∈ s, D x) ≤ M) :
    ‖(𝔼 x ∈ s, ((D x * a x : ℝ) : ℂ) * φ x) -
      (𝔼 x ∈ s, ((D x * b x : ℝ) : ℂ) * φ x)‖ ≤ ε * M :=
  (norm_weighted_density_mean_sub_le s D a b φ hD hφ hab).trans
    (mul_le_mul_of_nonneg_left hM hε)

theorem masked_density_replacement_error {X : Type*} (s : Finset X)
    (D m a b : X → ℝ) (φ : X → ℂ) {ε G : ℝ} (hG : 0 ≤ G)
    (hD : ∀ x ∈ s, 0 ≤ D x) (hm : ∀ x ∈ s, |m x| ≤ G)
    (hφ : ∀ x ∈ s, ‖φ x‖ ≤ 1) (hab : ∀ x ∈ s, |a x - b x| ≤ ε) :
    ‖(𝔼 x ∈ s, ((D x * (m x * a x) : ℝ) : ℂ) * φ x) -
      (𝔼 x ∈ s, ((D x * (m x * b x) : ℝ) : ℂ) * φ x)‖ ≤
        (G * ε) * (𝔼 x ∈ s, D x) := by
  apply norm_weighted_density_mean_sub_le s D _ _ φ hD hφ
  intro x hx
  rw [← mul_sub, abs_mul]
  exact mul_le_mul (hm x hx) (hab x hx) (abs_nonneg _) hG

end Erdos3


namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem normalizedSpatial_probability_comparison {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ) (C : Matrix I N ℤ)
    (S P : I → ℝ) (T : J → ℝ) (Q : N → ℝ)
    (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) (hFree : ∀ j, 0 < Sum.elim T Q j)
    (f : (J → ℝ) × (I → ℝ) → ℝ) (g : (N → ℝ) → ℝ)
    (hf0 : ∀ p, 0 ≤ f p) (hg0 : ∀ n, 0 ≤ g n)
    {K Kfull : ℝ≥0} (hf : LipschitzWith K f) (hg : Continuous g)
    (hfull : LipschitzWith Kfull (splitFreeProfile f g))
    {R Rn δ G U V D L ρ H : ℝ} (h : ℕ)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hH : 0 ≤ H)
    (hscaleS : ∀ i, ρ ≤ S i) (hscaleFree : ∀ j, ρ ≤ Sum.elim T Q j)
    (hsmall : (A.det.natAbs : ℝ) ≤ ρ) (hcoeff : ∀ i j, |(A i j : ℝ)| ≤ D * L ^ h)
    (hfs : ∀ p, R < ‖p‖ → f p = 0) (hgs : ∀ n, Rn < ‖n‖ → g n = 0)
    (hfmass : (∫ p, f p) = 1) (hgmass : (∫ n, g n) = 1)
    (hsmallMass : (2 * max R Rn + 2) ^ (Fintype.card I + Fintype.card (J ⊕ N)) * Kfull *
      ((A.det.natAbs : ℝ) / ρ) ≤ 1 / 2)
    (hbound : ∀ p, ‖splitFreeProfile f g p‖ ≤ H)
    (hindex : ((pivotFullImage A (Matrix.fromCols B C)).toAddSubgroup.index : ℝ) ≤ G)
    (hinv : ‖(normalizedPivotEquiv A hA S P hS hP).symm.toContinuousLinearMap‖ ≤ U)
    (hcol : ‖matrixSupCLM (normalizedIntegerColumns (Matrix.fromCols B C) (Sum.elim T Q) P)‖ ≤ V)
    (hmove : ∀ n, g n ≠ 0 → ‖matrixSupCLM (normalizedIntegerColumns C Q P) n‖ ≤ δ) :
    ∃ hM : 0 < scaledInputMass (splitFreeProfile f g) S (Sum.elim T Q),
      let p := integerImagePMF A (Matrix.fromCols B C) (splitFreeProfile f g)
        (splitFreeProfile_nonneg hf0 hg0) S (Sum.elim T Q) hS hFree
        (splitFreeProfile_zero_outside hfs hgs) hM
      let w := maskedIntegerImageDensity A (Matrix.fromCols B C) P
        (normalizedFiberDensity A hA B S P T hS hP f)
      let E := (normalizedFiberErrorConstant (Fintype.card I) (Fintype.card (J ⊕ N))
          G U V (max R Rn) H Kfull * ((Fintype.card I).factorial * D ^ Fintype.card I)) *
          L ^ (h * Fintype.card I) / ρ +
        G * (spatialKernelErrorConstant (Fintype.card I) (Fintype.card J) U R K * δ)
      (∀ v, |(∏ i, P i) * (p v).toReal - w v| ≤ E) ∧
      (∀ (s : Finset (I → ℤ)) (weight : (I → ℤ) → ℝ) (φ : (I → ℤ) → ℂ),
        (∀ v ∈ s, 0 ≤ weight v) → (∀ v ∈ s, ‖φ v‖ ≤ 1) →
        ‖(𝔼 v ∈ s, ((weight v * ((∏ i, P i) * (p v).toReal) : ℝ) : ℂ) * φ v) -
          (𝔼 v ∈ s, ((weight v * w v : ℝ) : ℂ) * φ v)‖ ≤ E * (𝔼 v ∈ s, weight v)) := by
  have hmass : (∫ p, splitFreeProfile f g p) = 1 := by
    rw [splitFreeProfile_integral hf.continuous hg hfs hgs, hfmass, hgmass, one_mul]
  obtain ⟨hM, hdiscrete⟩ := normalizedIntegerImage_polynomial_error A hA (Matrix.fromCols B C)
    S P (Sum.elim T Q) hS hP hFree (splitFreeProfile f g) (splitFreeProfile_nonneg hf0 hg0)
    hfull h (hR.trans (le_max_left _ _)) hρ hH hscaleS hscaleFree hsmall hcoeff
    (splitFreeProfile_zero_outside hfs hgs) hmass hsmallMass hbound hindex hinv hcol
  refine ⟨hM, ?_⟩
  dsimp only
  have hU : 0 ≤ U := (norm_nonneg _).trans hinv
  have hreal := normalizedSplitDensity_displacement A hA B C S P T Q hS hP
    hf hg hR hδ hfs hgs hg0 hgmass hinv hmove
  have hmasked := maskedIntegerImageDensity_error A (Matrix.fromCols B C) P
    (normalizedFiberDensity A hA (Matrix.fromCols B C) S P (Sum.elim T Q) hS hP (splitFreeProfile f g))
    (normalizedFiberDensity A hA B S P T hS hP f)
    (mul_nonneg (spatialKernelErrorConstant_nonneg _ _ K hU hR) hδ) hindex hreal
  have hpoint (v : I → ℤ) := (abs_sub_le
    ((∏ i, P i) * (integerImagePMF A (Matrix.fromCols B C) (splitFreeProfile f g)
      (splitFreeProfile_nonneg hf0 hg0) S (Sum.elim T Q) hS hFree
      (splitFreeProfile_zero_outside hfs hgs) hM v).toReal)
    (maskedIntegerImageDensity A (Matrix.fromCols B C) P
      (normalizedFiberDensity A hA (Matrix.fromCols B C) S P (Sum.elim T Q) hS hP
        (splitFreeProfile f g)) v)
    (maskedIntegerImageDensity A (Matrix.fromCols B C) P
      (normalizedFiberDensity A hA B S P T hS hP f) v)).trans
        (add_le_add (hdiscrete v) (hmasked v))
  refine ⟨hpoint, ?_⟩
  intro s weight φ hw hφ
  exact norm_weighted_density_mean_sub_le s weight _ _ φ hw hφ (fun v _ => hpoint v)

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BCHChartCutoffSmooth
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥} [TopologicalSpace L]

instance : TopologicalSpace (NilpotentLieBCHGroup L s hnil) :=
  TopologicalSpace.induced coord inferInstance

@[fun_prop]
theorem continuous_coord : Continuous (coord : NilpotentLieBCHGroup L s hnil → L) :=
  continuous_induced_dom

@[fun_prop]
theorem continuous_mk : Continuous (fun x : L => (⟨x⟩ : NilpotentLieBCHGroup L s hnil)) :=
  continuous_induced_rng.mpr continuous_id

def coordHomeomorph : NilpotentLieBCHGroup L s hnil ≃ₜ L where
  toFun := coord
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_coord
  continuous_invFun := continuous_mk

instance [T2Space L] : T2Space (NilpotentLieBCHGroup L s hnil) :=
  (coordHomeomorph (hnil := hnil)).isEmbedding.t2Space

instance [ContractibleSpace L] : ContractibleSpace (NilpotentLieBCHGroup L s hnil) :=
  (coordHomeomorph (hnil := hnil)).contractibleSpace

theorem isTopologicalGroup_of_continuous_lie [IsTopologicalAddGroup L] [ContinuousConstSMul ℚ L]
    (hlie : Continuous (fun z : L × L => ⁅z.1, z.2⁆)) :
    IsTopologicalGroup (NilpotentLieBCHGroup L s hnil) where
  continuous_mul := by
    change Continuous (fun z : NilpotentLieBCHGroup L s hnil × NilpotentLieBCHGroup L s hnil =>
      (⟨lieBCH s z.1.coord z.2.coord⟩ : NilpotentLieBCHGroup L s hnil))
    have hcoords : Continuous
        (fun z : NilpotentLieBCHGroup L s hnil × NilpotentLieBCHGroup L s hnil =>
          (z.1.coord, z.2.coord)) :=
      (continuous_coord.comp continuous_fst).prodMk (continuous_coord.comp continuous_snd)
    have hbch : Continuous
        (fun z : NilpotentLieBCHGroup L s hnil × NilpotentLieBCHGroup L s hnil =>
          lieBCH s z.1.coord z.2.coord) :=
      Continuous.comp
        (g := fun z : L × L => lieBCH s z.1 z.2)
        (f := fun z : NilpotentLieBCHGroup L s hnil × NilpotentLieBCHGroup L s hnil =>
          (z.1.coord, z.2.coord))
        (continuous_lieBCH (L := L) hlie s) hcoords
    exact (continuous_mk (hnil := hnil)).comp hbch
  continuous_inv := by
    change Continuous (fun z : NilpotentLieBCHGroup L s hnil =>
      (⟨-z.coord⟩ : NilpotentLieBCHGroup L s hnil))
    exact (continuous_mk (hnil := hnil)).comp (continuous_coord (hnil := hnil)).neg

theorem continuous_map_of_continuous {M : Type*} [LieRing M] [LieAlgebra ℚ M]
    [TopologicalSpace M] {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : Continuous φ) :
    Continuous (map (hnil := hnil) (hM := hM) φ) :=
  continuous_mk.comp (hφ.comp continuous_coord)

section Real

variable [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L] [FiniteDimensional ℝ L]

instance : IsTopologicalGroup (NilpotentLieBCHGroup L s hnil) := by
  let : ContinuousConstSMul ℚ L := ⟨fun q => by
    simpa only [algebraMap_smul] using
      (continuous_const_smul (algebraMap ℚ ℝ q) : Continuous (fun x : L => algebraMap ℚ ℝ q • x))⟩
  exact isTopologicalGroup_of_continuous_lie continuous_lie_finiteDimensional

omit [IsScalarTower ℚ ℝ L] [T2Space L] [FiniteDimensional ℝ L] in

theorem connected_simplyConnected :
    ConnectedSpace (NilpotentLieBCHGroup L s hnil) ∧
      SimplyConnectedSpace (NilpotentLieBCHGroup L s hnil) := by
  constructor <;> infer_instance

end Real

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Topology

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def basisHomeomorph (e : Basis ι ℝ L) :
    NilpotentLieBCHGroup L s hnil ≃ₜ (ι → ℝ) :=
  (coordHomeomorph (hnil := hnil)).trans e.equivFunL.toHomeomorph

@[simp]
theorem basisHomeomorph_apply (e : Basis ι ℝ L) (g : NilpotentLieBCHGroup L s hnil) :
    basisHomeomorph e g = e.equivFun g.coord := rfl

theorem closed_discrete_subgroup_of_grid (e : Basis ι ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l) :
    IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)) ∧
      IsDiscrete (Γ : Set (NilpotentLieBCHGroup L s hnil)) := by
  let f := basisHomeomorph (hnil := hnil) e
  have hsub : (Γ : Set (NilpotentLieBCHGroup L s hnil)) ⊆ f ⁻¹' realDenominatorGrid l :=
    fun g hg => hgrid g hg
  have hd : IsDiscrete (f ⁻¹' realDenominatorGrid l) :=
    (isDiscrete_realDenominatorGrid l hl).preimage f.continuous.continuousOn f.injective
  have hc : IsClosed (f ⁻¹' realDenominatorGrid l) :=
    (isClosed_realDenominatorGrid l).preimage f.continuous
  exact ⟨isClosed_of_subset_discrete_closed hsub hd hc, hd.mono hsub⟩

theorem discreteTopology_subgroup_of_grid (e : Basis ι ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l) :
    DiscreteTopology Γ :=
  isDiscrete_iff_discreteTopology.mp (closed_discrete_subgroup_of_grid e Γ l hl hgrid).2

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]

noncomputable def realLieSubalgebraOverRat (K : LieSubalgebra ℝ L) : LieSubalgebra ℚ L :=
  { K.toSubmodule.restrictScalars ℚ with lie_mem' := K.lie_mem }

namespace NilpotentLieBCHGroup

variable {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def realLieSubgroup (K : LieSubalgebra ℝ L) : Subgroup (NilpotentLieBCHGroup L s hnil) :=
  subgroup (realLieSubalgebraOverRat K)

theorem mem_realLieSubgroup (K : LieSubalgebra ℝ L) (g : NilpotentLieBCHGroup L s hnil) :
    g ∈ realLieSubgroup K ↔ g.coord ∈ K := Iff.rfl

variable [TopologicalSpace L]

def realLieSubgroupCoordHomeomorph (K : LieSubalgebra ℝ L) :
    realLieSubgroup (hnil := hnil) K ≃ₜ K.toSubmodule where
  toFun g := ⟨g.1.coord, g.2⟩
  invFun v := ⟨⟨v.1⟩, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_coord.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_mk.comp continuous_subtype_val).subtype_mk _

variable [IsTopologicalAddGroup L] [ContinuousSMul ℝ L]

theorem realLieSubgroup_contractible (K : LieSubalgebra ℝ L) :
    ContractibleSpace (realLieSubgroup (hnil := hnil) K) :=
  (realLieSubgroupCoordHomeomorph K).contractibleSpace

theorem realLieSubgroup_connected_simplyConnected (K : LieSubalgebra ℝ L) :
    ConnectedSpace (realLieSubgroup (hnil := hnil) K) ∧
      SimplyConnectedSpace (realLieSubgroup (hnil := hnil) K) := by
  let := realLieSubgroup_contractible (hnil := hnil) K
  exact ⟨inferInstance, inferInstance⟩

theorem realLieSubgroup_closed [T2Space L] [FiniteDimensional ℝ L] (K : LieSubalgebra ℝ L) :
    IsClosed (realLieSubgroup (hnil := hnil) K : Set (NilpotentLieBCHGroup L s hnil)) :=
  K.toSubmodule.closed_of_finiteDimensional.preimage continuous_coord

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

def coordinateBox (e : Basis ι ℝ L) (B : ℝ) : Set (NilpotentLieBCHGroup L s hnil) :=
  {g | ∀ i, |e.repr g.coord i| ≤ B}

variable [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]

theorem isCompact_coordinateBox (e : Basis ι ℝ L) (B : ℝ) :
    IsCompact (coordinateBox (hnil := hnil) e B) := by
  let f := basisHomeomorph (hnil := hnil) e
  have heq : coordinateBox (hnil := hnil) e B =
      f.symm '' Set.univ.pi (fun _ : ι => Set.Icc (-B) B) := by
    ext g
    constructor
    · intro hg
      refine ⟨f g, ?_, f.symm_apply_apply g⟩
      intro i _
      exact abs_le.mp (hg i)
    · rintro ⟨v, hv, rfl⟩ i
      apply abs_le.mpr
      have hi : e.repr (f.symm v).coord i = v i := congrFun (f.apply_symm_apply v) i
      rw [hi]
      exact hv i (Set.mem_univ i)
  rw [heq]
  exact (isCompact_univ_pi (fun _ : ι => isCompact_Icc)).image f.symm.continuous

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

@[instance_reducible]
noncomputable def basisChartedSpace (e : Basis ι ℝ L) :
    ChartedSpace (ι → ℝ) (NilpotentLieBCHGroup L s hnil) :=
  (basisHomeomorph (hnil := hnil) e).isOpenEmbedding.singletonChartedSpace

variable (e : Basis ι ℝ L)

theorem isManifold_basis (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    IsManifold 𝓘(ℝ, ι → ℝ) n (NilpotentLieBCHGroup L s hnil) :=
  (basisHomeomorph e).isOpenEmbedding.isManifold_singleton

theorem contMDiff_basisHomeomorph (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n (basisHomeomorph (hnil := hnil) e) :=
  contMDiff_isOpenEmbedding (basisHomeomorph e).isOpenEmbedding

theorem contMDiff_basisHomeomorph_symm (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n (basisHomeomorph (hnil := hnil) e).symm := by
  let := basisChartedSpace (hnil := hnil) e
  apply ContMDiff.of_comp_isOpenEmbedding (basisHomeomorph e).isOpenEmbedding
  have heq : (basisHomeomorph (hnil := hnil) e) ∘ (basisHomeomorph e).symm = id :=
    funext (fun x => (basisHomeomorph e).apply_symm_apply x)
  rw [heq]
  exact contMDiff_id

noncomputable def basisDiffeomorph (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    (NilpotentLieBCHGroup L s hnil) ≃ₘ^n⟮𝓘(ℝ, ι → ℝ), 𝓘(ℝ, ι → ℝ)⟯ (ι → ℝ) := by
  letI := basisChartedSpace (hnil := hnil) e
  exact
    { toEquiv := (basisHomeomorph e).toEquiv
      contMDiff_toFun := contMDiff_basisHomeomorph e n
      contMDiff_invFun := contMDiff_basisHomeomorph_symm e n }

variable [IsScalarTower ℚ ℝ L]

theorem lieGroup_basis (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    LieGroup 𝓘(ℝ, ι → ℝ) n (NilpotentLieBCHGroup L s hnil) := by
  let := basisChartedSpace (hnil := hnil) e
  refine
    { __ := isManifold_basis (hnil := hnil) e n
      contMDiff_mul := ?_
      contMDiff_inv := ?_ }
  · apply ContMDiff.of_comp_isOpenEmbedding (basisHomeomorph e).isOpenEmbedding
    have hcoords : ContMDiff (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, ι → ℝ))
        𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) n
        (fun z : NilpotentLieBCHGroup L s hnil × NilpotentLieBCHGroup L s hnil =>
          (basisHomeomorph e z.1, basisHomeomorph e z.2)) :=
      ((contMDiff_basisHomeomorph e n).comp contMDiff_fst).prodMk_space
        ((contMDiff_basisHomeomorph e n).comp contMDiff_snd)
    have hbch := (contDiff_coordinateBCH (n := n) e s).contMDiff.comp hcoords
    convert hbch using 1; try rfl
    funext z
    simp only [Function.comp_apply, basisHomeomorph_apply, LinearEquiv.symm_apply_apply]
    rfl
  · apply ContMDiff.of_comp_isOpenEmbedding (basisHomeomorph e).isOpenEmbedding
    have hneg := (contDiff_neg (𝕜 := ℝ) (F := ι → ℝ) (n := n)).contMDiff.comp
      (contMDiff_basisHomeomorph (hnil := hnil) e n)
    have heq : (basisHomeomorph (hnil := hnil) e) ∘ (fun z => z⁻¹) =
        (fun z => -z) ∘ (basisHomeomorph e) := by
      funext z i
      change e.equivFun (-z.coord) i = -(e.equivFun z.coord i)
      simp only [map_neg, Pi.neg_apply]
    rw [heq]
    exact hneg

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]

local notation "E" => ℝ ⊗[ℚ] L
local notation "G" => NilpotentLieBCHGroup E s (realification_lowerCentralSeries_eq_bot hnil)

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] in

theorem realification_layer_reduction_in_cell {κ : Type*} [Fintype κ] (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) (n : ℕ) (v : κ → L)
    (hspan : Submodule.span ℚ (Set.range v) = (LieModule.lowerCentralSeries ℚ L L n).toSubmodule) :
    ∀ g : G, g.coord ∈ LieModule.lowerCentralSeries ℚ E E n →
      ∃ r ∈ (fun x : E => (⟨x⟩ : G)) ''
        boundedSpanCell (fun j => rationalLieInclusion (v j)) (rationalSpanGridStep e v l : ℝ),
      ∃ w ∈ Γ.map NilpotentLieBCHGroup.realificationHom,
        (r⁻¹ * g * w⁻¹).coord ∈ LieModule.lowerCentralSeries ℚ E E (n + 1) := by
  classical
  let m := rationalSpanGridStep e v l
  have hm : 0 < m := rationalSpanGridStep_pos e v l hl
  let vR : κ → E := fun j => rationalLieInclusion (v j)
  intro g hg
  have hspanreal : (LieModule.lowerCentralSeries ℚ E E n : Set E) =
      (Submodule.span ℝ (Set.range vR) : Set E) := realification_layer_eq_span n v hspan
  have hgspan : g.coord ∈ Submodule.span ℝ (Set.range vR) :=
    (Set.ext_iff.mp hspanreal g.coord).mp hg
  obtain ⟨r, hr, z, hdecomp⟩ := exists_bounded_span_remainder vR (m : ℝ)
    (by exact_mod_cast hm) g.coord hgspan
  let wQ : L := ∑ j, ((z j : ℚ) * (m : ℚ)) • v j
  have hwQ : (⟨wQ⟩ : NilpotentLieBCHGroup L s hnil) ∈ Γ := by
    have h := hinner (rationalSpanGridStep_combination e v l z)
    change (⟨e.equivFun.symm (e.equivFun wQ)⟩ : NilpotentLieBCHGroup L s hnil) ∈ Γ at h
    simpa only [LinearEquiv.symm_apply_apply] using h
  have hdecomp' : g.coord = r + rationalLieInclusion wQ := by
    change g.coord = r + rationalLieInclusion (∑ j, ((z j : ℚ) * (m : ℚ)) • v j)
    rw [rationalLieInclusion_integer_combination v z m]
    exact hdecomp
  have hrLayer : r ∈ LieModule.lowerCentralSeries ℚ E E n :=
    (Set.ext_iff.mp hspanreal r).mpr (boundedSpanCell_subset_span vR (m : ℝ) hr)
  have hwLayer : rationalLieInclusion wQ ∈ LieModule.lowerCentralSeries ℚ E E n := by
    have h := (LieModule.lowerCentralSeries ℚ E E n).sub_mem hg hrLayer
    rwa [hdecomp', add_sub_cancel_left] at h
  have hbracket : ⁅r, rationalLieInclusion wQ⁆ ∈ LieModule.lowerCentralSeries ℚ E E (n + 1) := by
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (by simp) hwLayer
  refine ⟨⟨r⟩, ⟨r, hr, rfl⟩, NilpotentLieBCHGroup.realificationHom ⟨wQ⟩,
    Subgroup.mem_map.mpr ⟨⟨wQ⟩, hwQ, rfl⟩, ?_⟩
  have hg' : g = (⟨r + rationalLieInclusion wQ⟩ : G) := NilpotentLieBCHGroup.ext hdecomp'
  rw [hg']
  exact NilpotentLieBCHGroup.additive_remainder_mem (realification_lowerCentralSeries_eq_bot hnil)
    (LieModule.lowerCentralSeries ℚ E E (n + 1)) r (rationalLieInclusion wQ) hbracket

theorem exists_realification_layer_reduction (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) (n : ℕ) :
    ∃ K : Set G, IsCompact K ∧
      ∀ g : G, g.coord ∈ LieModule.lowerCentralSeries ℚ E E n →
        ∃ r ∈ K, ∃ w ∈ Γ.map NilpotentLieBCHGroup.realificationHom,
          (r⁻¹ * g * w⁻¹).coord ∈ LieModule.lowerCentralSeries ℚ E E (n + 1) := by
  obtain ⟨d, _, v, hspan⟩ := exists_finite_layer_spanning e n
  refine ⟨(fun x : E => (⟨x⟩ : G)) ''
    boundedSpanCell (fun j => rationalLieInclusion (v j)) (rationalSpanGridStep e v l : ℝ),
    (isCompact_boundedSpanCell _ _).image NilpotentLieBCHGroup.continuous_mk, ?_⟩
  exact realification_layer_reduction_in_cell e Γ l hl hinner n v hspan

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem realificationHom_coordinates (e : Basis ι ℚ L) (g : NilpotentLieBCHGroup L s hnil) :
    (e.baseChange ℝ).equivFun (realificationHom g).coord = fun i => (e.repr g.coord i : ℝ) := by
  funext i
  exact rationalLieInclusion_coordinates e g.coord i

theorem realification_subgroup_grid (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ)
    (hgrid : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    ∀ g ∈ Γ.map realificationHom,
      (e.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid l := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hg
  rw [realificationHom_coordinates, real_cast_mem_denominatorGrid_iff]
  apply hgrid
  change (⟨e.equivFun.symm (e.equivFun a.coord)⟩ : NilpotentLieBCHGroup L s hnil) ∈ Γ
  simpa only [LinearEquiv.symm_apply_apply] using ha

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem realification_subgroup_closed_discrete (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    IsClosed (Γ.map realificationHom : Set
      (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))) ∧
    IsDiscrete (Γ.map realificationHom : Set
      (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))) :=
  closed_discrete_subgroup_of_grid (e.baseChange ℝ) (Γ.map realificationHom) l hl
    (realification_subgroup_grid e Γ l hgrid)

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem rational_inclusion_mem_realLayer_iff (i : ℕ) (a : L) :
    rationalLieInclusion a ∈ F.realLayer i ↔ a ∈ F.layer i :=
  one_tmul_mem_real_baseChange_iff (F.layer i) a

theorem realificationHom_mem_subgroup_iff (i : ℕ) (g : F.Group) :
    NilpotentLieBCHGroup.realificationHom g ∈ F.realification.subgroup i ↔ g ∈ F.subgroup i :=
  F.rational_inclusion_mem_realLayer_iff i g.coord

theorem realification_subgroup_eq_realLieSubgroup (i : ℕ) :
    F.realification.subgroup i = NilpotentLieBCHGroup.realLieSubgroup
      (F.realLayer i).toLieSubalgebra := rfl

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]

theorem realification_subgroup_contractible (i : ℕ) :
    ContractibleSpace (F.realification.subgroup i) :=
  NilpotentLieBCHGroup.realLieSubgroup_contractible (F.realLayer i).toLieSubalgebra

theorem realification_subgroup_connected_simplyConnected (i : ℕ) :
    ConnectedSpace (F.realification.subgroup i) ∧ SimplyConnectedSpace (F.realification.subgroup i) :=
  NilpotentLieBCHGroup.realLieSubgroup_connected_simplyConnected (F.realLayer i).toLieSubalgebra

theorem realification_subgroup_closed [T2Space (ℝ ⊗[ℚ] L)]
    [FiniteDimensional ℚ L] (i : ℕ) :
    IsClosed (F.realification.subgroup i : Set F.realification.Group) :=
  NilpotentLieBCHGroup.realLieSubgroup_closed (F.realLayer i).toLieSubalgebra

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Set Manifold
open scoped Manifold ContDiff Topology

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem eventuallyEq_quotient_chartInverse
    (e : Basis ι ℝ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (z : NilpotentLieBCHGroup L s hnil) (φ : OpenPartialHomeomorph (ι → ℝ) (_ ⧸ Γ))
    (hφ : ∀ v, φ v = QuotientGroup.mk (z * (basisHomeomorph e).symm v))
    (g : NilpotentLieBCHGroup L s hnil) (hg : (QuotientGroup.mk g : _ ⧸ Γ) ∈ φ.target) :
    ∃ γ : Γ, (fun h : NilpotentLieBCHGroup L s hnil => φ.symm (QuotientGroup.mk h)) =ᶠ[𝓝 g]
      (fun h => basisHomeomorph e (z⁻¹ * (h * (γ : NilpotentLieBCHGroup L s hnil)))) := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let v := φ.symm (QuotientGroup.mk g)
  let a := z * (basisHomeomorph e).symm v
  have ha : (QuotientGroup.mk a : _ ⧸ Γ) = QuotientGroup.mk g :=
    (hφ v).symm.trans (φ.right_inv hg)
  let γ : Γ := ⟨g⁻¹ * a, QuotientGroup.eq.mp ha.symm⟩
  have hga : g * (γ : NilpotentLieBCHGroup L s hnil) = a := by
    simp only [γ, mul_inv_cancel_left]
  let f := fun h : NilpotentLieBCHGroup L s hnil =>
    basisHomeomorph e (z⁻¹ * (h * (γ : NilpotentLieBCHGroup L s hnil)))
  have hf : Continuous f := (basisHomeomorph e).continuous.comp
    (continuous_const.mul (continuous_id.mul continuous_const))
  have hfg : f g = v := by
    dsimp only [f]
    rw [hga]
    simp only [a, inv_mul_cancel_left, Homeomorph.apply_symm_apply]
  have hnear : ∀ᶠ h in 𝓝 g, f h ∈ φ.source :=
    hf.continuousAt (φ.open_source.mem_nhds (hfg ▸ φ.map_target hg))
  refine ⟨γ, ?_⟩
  filter_upwards [hnear] with h hh
  have hφf : φ (f h) = (QuotientGroup.mk h : _ ⧸ Γ) := by
    rw [hφ]
    dsimp only [f]
    rw [Homeomorph.symm_apply_apply, mul_inv_cancel_left]
    exact quotient_mk_mul_mem Γ h γ
  change φ.symm (QuotientGroup.mk h) = f h
  rw [← hφf, φ.left_inv hh]

theorem contMDiffAt_quotient_chartInverse
    (e : Basis ι ℝ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (z : NilpotentLieBCHGroup L s hnil) (φ : OpenPartialHomeomorph (ι → ℝ) (_ ⧸ Γ))
    (hφ : ∀ v, φ v = QuotientGroup.mk (z * (basisHomeomorph e).symm v))
    (n : ℕ∞ω) (g : NilpotentLieBCHGroup L s hnil) (hg : (QuotientGroup.mk g : _ ⧸ Γ) ∈ φ.target) :
    letI := basisChartedSpace (hnil := hnil) e
    ContMDiffAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n
      (fun h : NilpotentLieBCHGroup L s hnil => φ.symm (QuotientGroup.mk h)) g := by
  let := basisChartedSpace (hnil := hnil) e
  let := lieGroup_basis (hnil := hnil) e n
  obtain ⟨γ, hγ⟩ := eventuallyEq_quotient_chartInverse e Γ z φ hφ g hg
  have hsmooth : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n
      (fun h : NilpotentLieBCHGroup L s hnil =>
        basisHomeomorph e (z⁻¹ * (h * (γ : NilpotentLieBCHGroup L s hnil)))) :=
    (contMDiff_basisHomeomorph e n).comp (contMDiff_const.mul (contMDiff_id.mul contMDiff_const))
  exact hsmooth.contMDiffAt.congr_of_eventuallyEq hγ

theorem contDiffOn_quotient_chart_transition
    (e : Basis ι ℝ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (z w : NilpotentLieBCHGroup L s hnil) (φ ψ : OpenPartialHomeomorph (ι → ℝ) (_ ⧸ Γ))
    (hφ : ∀ v, φ v = QuotientGroup.mk (z * (basisHomeomorph e).symm v))
    (hψ : ∀ v, ψ v = QuotientGroup.mk (w * (basisHomeomorph e).symm v)) (n : ℕ∞ω) :
    ContDiffOn ℝ n (φ.trans ψ.symm) (φ.trans ψ.symm).source := by
  let := basisChartedSpace (hnil := hnil) e
  let := lieGroup_basis (hnil := hnil) e n
  intro v hv
  have htarget : (QuotientGroup.mk (z * (basisHomeomorph e).symm v) : _ ⧸ Γ) ∈ ψ.target := by
    rw [← hφ]
    exact hv.2
  have hi := contMDiffAt_quotient_chartInverse e Γ w ψ hψ n
    (z * (basisHomeomorph e).symm v) htarget
  have hz : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n
      (fun u : ι → ℝ => z * (basisHomeomorph e).symm u) :=
    contMDiff_const.mul (contMDiff_basisHomeomorph_symm e n)
  have ht := (hi.comp v hz.contMDiffAt).contDiffAt.contDiffWithinAt (s := (φ.trans ψ.symm).source)
  simpa only [Function.comp_def, OpenPartialHomeomorph.coe_trans, hφ] using ht

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem exists_realification_topology_of_grid (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    ∃ τ : TopologicalSpace (ℝ ⊗[ℚ] L),
      letI := τ
      IsTopologicalAddGroup (ℝ ⊗[ℚ] L) ∧ ContinuousSMul ℝ (ℝ ⊗[ℚ] L) ∧ T2Space (ℝ ⊗[ℚ] L) ∧
      IsTopologicalGroup (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) ∧
      ConnectedSpace (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) ∧
      SimplyConnectedSpace (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) ∧
      IsClosed (Γ.map NilpotentLieBCHGroup.realificationHom : Set
        (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))) ∧
      IsDiscrete (Γ.map NilpotentLieBCHGroup.realificationHom : Set
        (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))) := by
  let τ := moduleTopology ℝ (ℝ ⊗[ℚ] L)
  let : TopologicalSpace (ℝ ⊗[ℚ] L) := τ
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] L) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (e.baseChange ℝ).finiteDimensional_of_finite
  have hcoord : Continuous (e.baseChange ℝ).equivFun :=
    IsModuleTopology.continuous_of_linearMap (e.baseChange ℝ).equivFun.toLinearMap
  let : T2Space (ℝ ⊗[ℚ] L) :=
    T2Space.of_injective_continuous (e.baseChange ℝ).equivFun.injective hcoord
  refine ⟨τ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  exact NilpotentLieBCHGroup.realification_subgroup_closed_discrete e Γ l hl hgrid

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Set Manifold
open scoped Manifold ContDiff Topology

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem contMDiff_quotient_chartCutoff
    (e : Basis ι ℝ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (z : NilpotentLieBCHGroup L s hnil)
    (φ : OpenPartialHomeomorph (ι → ℝ) (_ ⧸ Γ))
    (hφ : ∀ v, φ v = QuotientGroup.mk (z * (basisHomeomorph e).symm v))
    (ψ : (ι → ℝ) → ℝ) (hsmooth : ContDiff ℝ ∞ ψ)
    (hsupport : tsupport (chartCutoff φ ψ) ⊆ φ.target) :
    letI := basisChartedSpace (hnil := hnil) e
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ℝ) ∞
      (fun g : NilpotentLieBCHGroup L s hnil => chartCutoff φ ψ (QuotientGroup.mk g)) := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let := basisChartedSpace (hnil := hnil) e
  apply contMDiff_of_tsupport
  intro g hg
  have hgt : (QuotientGroup.mk g : _ ⧸ Γ) ∈ φ.target :=
    hsupport (tsupport_comp_subset_preimage (chartCutoff φ ψ) QuotientGroup.continuous_mk hg)
  have hi := contMDiffAt_quotient_chartInverse e Γ z φ hφ ∞ g hgt
  have hnear : ∀ᶠ h in 𝓝 g, (QuotientGroup.mk h : _ ⧸ Γ) ∈ φ.target :=
    QuotientGroup.continuous_mk.continuousAt (φ.open_target.mem_nhds hgt)
  apply (hsmooth.contMDiff.contMDiffAt.comp g hi).congr_of_eventuallyEq
  filter_upwards [hnear] with h hh
  exact dite_eq_left hh

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.DualBCHDifferential
noncomputable section
namespace OAI


namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

abbrev DualGroup (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) :=
  NilpotentLieBCHGroup (DualLieAlgebra L) s (dualLie_lowerCentralSeries_eq_bot hnil)

noncomputable def dualConstantHom : NilpotentLieBCHGroup L s hnil →* DualGroup hnil :=
  map dualConstantLie

noncomputable def dualBaseHom : DualGroup hnil →* NilpotentLieBCHGroup L s hnil :=
  map dualBaseLie

noncomputable def dualTangentElement (x : L) : DualGroup hnil := ⟨dualInfinitesimal x⟩

@[simp] theorem dualBaseHom_constant (g : NilpotentLieBCHGroup L s hnil) :
    dualBaseHom (dualConstantHom g) = g := by
  apply ext
  exact dualBaseLinear_constant g.coord

@[simp] theorem dualBaseHom_tangent (x : L) :
    dualBaseHom (dualTangentElement (hnil := hnil) x) = 1 := by
  apply ext
  exact dualBaseLinear_infinitesimal x

theorem dualTangentElement_injective : Function.Injective (dualTangentElement (hnil := hnil)) := by
  intro x y h
  exact dualInfinitesimal_injective (congrArg coord h)

@[simp] theorem dualTangentElement_zero : dualTangentElement (hnil := hnil) (0 : L) = 1 := by
  apply ext
  exact map_zero dualInfinitesimal

theorem dualTangentElement_mul (x y : L) :
    dualTangentElement (hnil := hnil) x * dualTangentElement y = dualTangentElement (x + y) := by
  apply ext
  change lieBCH s (dualInfinitesimal x) (dualInfinitesimal y) = dualInfinitesimal (x + y)
  rw [lieBCH_eq_add_of_lie_eq_zero (dualLie_lowerCentralSeries_eq_bot hnil) (dualInfinitesimal_lie x y),
    map_add]

theorem dualTangentElement_neg (x : L) :
    dualTangentElement (hnil := hnil) (-x) = (dualTangentElement x)⁻¹ := by
  apply ext
  exact map_neg dualInfinitesimal x

theorem dualBaseHom_eq_one_iff (g : DualGroup hnil) :
    dualBaseHom g = 1 ↔ g = dualTangentElement (dualTangentLinear g.coord) := by
  constructor
  · intro hg
    have hb : dualBaseLinear g.coord = 0 := congrArg coord hg
    apply ext
    change g.coord = dualInfinitesimal (dualTangentLinear g.coord)
    conv_lhs => rw [dualLie_decomposition g.coord, hb, map_zero, zero_add]
  · intro hg
    rw [hg, dualBaseHom_tangent]

end Erdos3.NilpotentLieBCHGroup


namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def dualAdjoint (g : NilpotentLieBCHGroup L s hnil) (x : L) : L :=
  dualTangentLinear
    (dualConstantHom g * dualTangentElement x * (dualConstantHom g)⁻¹).coord

theorem dualAdjoint_spec (g : NilpotentLieBCHGroup L s hnil) (x : L) :
    dualConstantHom g * dualTangentElement x * (dualConstantHom g)⁻¹ =
      dualTangentElement (dualAdjoint g x) := by
  apply (dualBaseHom_eq_one_iff _).mp
  simp only [map_mul, map_inv, dualBaseHom_constant, dualBaseHom_tangent, mul_one, mul_inv_cancel]

theorem dualAdjoint_neg_spec (g : NilpotentLieBCHGroup L s hnil) (x : L) :
    dualConstantHom g * dualTangentElement (-x) * (dualConstantHom g)⁻¹ =
      dualTangentElement (-dualAdjoint g x) := by
  calc
    _ = (dualConstantHom g * dualTangentElement x * (dualConstantHom g)⁻¹)⁻¹ := by
      rw [dualTangentElement_neg]
      group
    _ = _ := by rw [dualAdjoint_spec, dualTangentElement_neg]

noncomputable def dualLogDerivative (z : DualGroup hnil) : L :=
  dualTangentLinear (z * (dualConstantHom (dualBaseHom z))⁻¹).coord

theorem dualLogDerivative_spec (z : DualGroup hnil) :
    z * (dualConstantHom (dualBaseHom z))⁻¹ = dualTangentElement (dualLogDerivative z) := by
  apply (dualBaseHom_eq_one_iff _).mp
  simp only [map_mul, map_inv, dualBaseHom_constant, mul_inv_cancel]

theorem dualLogDerivative_factorization (z : DualGroup hnil) :
    z = dualTangentElement (dualLogDerivative z) * dualConstantHom (dualBaseHom z) := by
  calc
    _ = (z * (dualConstantHom (dualBaseHom z))⁻¹) * dualConstantHom (dualBaseHom z) := by group
    _ = _ := by rw [dualLogDerivative_spec]

theorem dualLogDerivative_tangent_mul_constant (x : L) (g : NilpotentLieBCHGroup L s hnil) :
    dualLogDerivative (dualTangentElement x * dualConstantHom g) = x := by
  simp only [dualLogDerivative, map_mul, dualBaseHom_tangent, dualBaseHom_constant, one_mul,
    mul_inv_cancel_right]
  exact dualTangentLinear_infinitesimal x

theorem dualLogDerivative_mul (z w : DualGroup hnil) :
    dualLogDerivative (z * w) = dualLogDerivative z + dualAdjoint (dualBaseHom z) (dualLogDerivative w) := by
  have h : z * w =
      dualTangentElement (dualLogDerivative z + dualAdjoint (dualBaseHom z) (dualLogDerivative w)) *
        dualConstantHom (dualBaseHom z * dualBaseHom w) := by
    calc
      _ = (dualTangentElement (dualLogDerivative z) * dualConstantHom (dualBaseHom z)) *
          (dualTangentElement (dualLogDerivative w) * dualConstantHom (dualBaseHom w)) :=
        congrArg₂ (· * ·) (dualLogDerivative_factorization z) (dualLogDerivative_factorization w)
      _ = dualTangentElement (dualLogDerivative z) *
          (dualConstantHom (dualBaseHom z) * dualTangentElement (dualLogDerivative w) *
            (dualConstantHom (dualBaseHom z))⁻¹) *
          (dualConstantHom (dualBaseHom z) * dualConstantHom (dualBaseHom w)) := by group
      _ = _ := by rw [dualAdjoint_spec, dualTangentElement_mul, map_mul]
  rw [h, dualLogDerivative_tangent_mul_constant]

theorem dualBCH_insertion_identity (z : DualGroup hnil) (e m : L) :
    dualTangentElement (-e) * z * dualTangentElement (-m) *
        (dualConstantHom (dualBaseHom z))⁻¹ =
      dualTangentElement (dualLogDerivative z - e - dualAdjoint (dualBaseHom z) m) := by
  calc
    _ = dualTangentElement (-e) *
        (dualTangentElement (dualLogDerivative z) * dualConstantHom (dualBaseHom z)) *
        dualTangentElement (-m) * (dualConstantHom (dualBaseHom z))⁻¹ :=
      congrArg (fun a => dualTangentElement (-e) * a * dualTangentElement (-m) *
        (dualConstantHom (dualBaseHom z))⁻¹) (dualLogDerivative_factorization z)
    _ = dualTangentElement (-e) * dualTangentElement (dualLogDerivative z) *
        (dualConstantHom (dualBaseHom z) * dualTangentElement (-m) *
          (dualConstantHom (dualBaseHom z))⁻¹) := by group
    _ = dualTangentElement (-e + dualLogDerivative z + -dualAdjoint (dualBaseHom z) m) := by
      rw [dualAdjoint_neg_spec, dualTangentElement_mul, dualTangentElement_mul]
    _ = _ := by congr 1; abel

end Erdos3.NilpotentLieBCHGroup

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MultiaffineExpansion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

def multiaffineExpansion {R : Type*} [CommRing R] {n : ℕ}
    (c : Finset (Fin n) → R) (x : Fin n → R) : R :=
  ∑ S : Finset (Fin n), c S * ∏ i, if i ∈ S then x i else 1

theorem multiaffineExpansion_box_difference {R Z : Type*} [CommRing R]
    (n : ℕ) {X : Fin n → Type*} (c : Finset (Fin n) → Z → R)
    (f : ∀ i, X i → R) (u v : ∀ i, X i) (z : Z) :
    additiveBoxDifference n
      (fun x t => multiaffineExpansion (fun S => c S t) (fun i => f i (x i))) u v z =
      c Finset.univ z * ∏ i, (f i (u i)-f i (v i)) := by
  unfold multiaffineExpansion
  rw [additiveBoxDifference_sum]
  have hprod (S : Finset (Fin n)) :
      additiveBoxDifference n (fun x t => c S t * ∏ i, if i ∈ S then f i (x i) else 1) u v z =
        c S z * ∏ i, ((if i ∈ S then f i (u i) else 1)-(if i ∈ S then f i (v i) else 1)) :=
    additiveBoxDifference_product n (c S) (fun i x => if i ∈ S then f i x else 1) u v z
  simp_rw [hprod]
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin n))]
  · simp
  · intro S _ hS
    have hmissing : ∃ i, i ∉ S := by
      by_contra h
      apply hS
      apply Finset.eq_univ_of_forall
      intro i
      by_contra hi
      exact h ⟨i,hi⟩
    obtain ⟨i,hi⟩ := hmissing
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · exact mul_zero _
    · simp only [hi, ite_false, sub_self]
  · simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.BoxDifferenceCharacter
noncomputable section
namespace OAI

section

namespace Erdos3

open CircleFourier

theorem character_real_sub (a b : ℝ) :
    character ((a-b : ℝ) : CircleFourier.Circle) =
      character (a : CircleFourier.Circle) * star (character (b : CircleFourier.Circle)) := by
  rw [sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg, character_add, character_neg]

theorem iteratedBoxDifference_character (n : ℕ) {X : Fin n → Type*} {Z : Type*}
    (F : (∀ i, X i) → Z → ℝ) (u v : ∀ i, X i) (z : Z) :
    iteratedBoxDifference n (fun x t => character (F x t : CircleFourier.Circle)) u v z =
      character ((additiveBoxDifference n F u v z : ℝ) : CircleFourier.Circle) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iteratedBoxDifference, additiveBoxDifference, ← character_real_sub]
    exact ih _ (Fin.tail u) (Fin.tail v)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SmoothProfileReindexing
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem pmf_map_equiv_apply {X Y : Type*} (p : PMF X) (e : X ≃ Y) (y : Y) :
    (p.map e) y = p (e.symm y) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp
  · intro z hz
    have he : y ≠ e z := by
      intro he
      apply hz
      apply e.injective
      simpa only [e.apply_symm_apply] using he.symm
    simp only [ite_eq_right_iff]
    exact fun h => (he h).elim

theorem smoothProductPMF_reindex_apply {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (S : J → ℝ) (hS : ∀ j, 0 < S j) (z : J → ℤ) :
    smoothProductPMF (S ∘ e) (fun i => hS (e i)) (z ∘ e) = smoothProductPMF S hS z := by
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [smoothProductPMF_apply, smoothProductPMF_apply]
  exact Equiv.prod_comp e (fun j => (smoothCoefficientPMF (S j) (hS j) (z j)).toReal)

theorem smoothProductPMF_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (S : J → ℝ) (hS : ∀ j, 0 < S j) :
    (smoothProductPMF (S ∘ e) (fun i => hS (e i))).map
      (fun z => z ∘ e.symm) = smoothProductPMF S hS := by
  let E : (I → ℤ) ≃ (J → ℤ) := Equiv.arrowCongr e (Equiv.refl ℤ)
  change (smoothProductPMF (S ∘ e) (fun i => hS (e i))).map E = _
  ext z
  rw [pmf_map_equiv_apply]
  exact smoothProductPMF_reindex_apply e S hS z

theorem smoothSplit_inputPMF_join {I J : Type*} [Fintype I] [Fintype J]
    (S : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j) :
    (scaledInputPMF (smoothSplitProfile J I) (fun p => (smoothSplitProfile_range J I p).1)
      S T hS hT (smoothSplitProfile_zero_outside J I) (smoothSplit_mass_pos S T hS hT)).map
        (fun p => Sum.elim p.1 p.2) =
      smoothProductPMF (Sum.elim S T) (fun k => Sum.rec hS hT k) := by
  let E := (Equiv.sumPiEquivProdPi (fun _ : I ⊕ J => ℤ)).symm
  change (scaledInputPMF _ _ _ _ _ _ _ _).map E = _
  ext z
  rw [pmf_map_equiv_apply]
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [smoothSplit_inputPMF_apply, smoothProductPMF_apply]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SmoothAffinePairLaw
noncomputable section
namespace OAI


namespace Erdos3

open scoped BigOperators Matrix Classical

def affinePairMatrix {J : Type*} (t u : J → ℤ) : Matrix (Fin 2) (Option J) ℤ :=
  fun i c => match c with
    | none => 1
    | some j => ![t j, u j] i

theorem affinePairMatrix_mulVec {J : Type*} [Fintype J] (t u : J → ℤ)
    (w : Option J → ℤ) :
    affinePairMatrix t u *ᵥ w =
      ![w none + ∑ j, t j * w (some j), w none + ∑ j, u j * w (some j)] := by
  ext i
  fin_cases i <;> simp [affinePairMatrix, Matrix.mulVec, dotProduct, Fintype.sum_option]

def affinePairImage {J : Type*} [Fintype J] (t u : J → ℤ) : Submodule ℤ (Fin 2 → ℤ) :=
  (affinePairMatrix t u).mulVecLin.range

theorem mem_affinePairImage_iff {J : Type*} [Fintype J] (t u : J → ℤ) (v : Fin 2 → ℤ) :
    v ∈ affinePairImage t u ↔ ∃ x : ℤ, ∃ V : J → ℤ,
      x + ∑ j, t j * V j = v 0 ∧ x + ∑ j, u j * V j = v 1 := by
  constructor
  · rintro ⟨w, hw⟩
    change affinePairMatrix t u *ᵥ w = v at hw
    rw [affinePairMatrix_mulVec] at hw
    exact ⟨w none, (fun j => w (some j)), congrFun hw 0, congrFun hw 1⟩
  · rintro ⟨x, V, h0, h1⟩
    refine ⟨(fun c => Option.elim c x V), ?_⟩
    change affinePairMatrix t u *ᵥ (fun c => Option.elim c x V) = v
    rw [affinePairMatrix_mulVec]
    ext i
    fin_cases i
    · exact h0
    · exact h1

theorem affinePairImage_iff_content_dvd {J : Type*} [Fintype J]
    (t u : J → ℤ) (v : Fin 2 → ℤ) :
    v ∈ affinePairImage t u ↔ BohrLattice.Primitive.content (fun j => u j - t j) ∣ v 1 - v 0 := by
  rw [mem_affinePairImage_iff]
  constructor
  · rintro ⟨x, V, h0, h1⟩
    have he : v 1 - v 0 = ∑ j, (u j - t j) * V j := by
      rw [← h0, ← h1]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [he]
    exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_left
      (BohrLattice.Primitive.content_dvd (fun j => u j - t j) j) (V j))
  · rintro ⟨c, hc⟩
    obtain ⟨b, hb⟩ := BohrLattice.Primitive.exists_bezout_finset Finset.univ (fun j => u j - t j)
    have hb' : ∑ j, b j * (u j - t j) = BohrLattice.Primitive.content (fun j => u j - t j) := hb
    have he : (∑ j, u j * (c * b j)) - (∑ j, t j * (c * b j)) =
        BohrLattice.Primitive.content (fun j => u j - t j) * c := by
      calc
        _ = ∑ j, (u j * (c * b j) - t j * (c * b j)) := by rw [Finset.sum_sub_distrib]
        _ = c * ∑ j, b j * (u j - t j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by rw [hb']; ring
    refine ⟨v 0 - ∑ j, t j * (c * b j), (fun j => c * b j), ?_, ?_⟩
    · ring
    · linarith

end Erdos3


namespace Erdos3

open scoped Matrix

def pairDifferenceMod (m : ℕ) : (Fin 2 → ℤ) →+ ZMod m where
  toFun v := ((v 1 - v 0 : ℤ) : ZMod m)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, Int.cast_sub, Int.cast_add]; ring

theorem pairDifferenceMod_surjective (m : ℕ) : Function.Surjective (pairDifferenceMod m) := by
  intro r
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective r
  refine ⟨![0, z], ?_⟩
  simpa [pairDifferenceMod] using hz

theorem pairDifferenceMod_ker (m : ℕ) (v : Fin 2 → ℤ) :
    v ∈ (pairDifferenceMod m).ker ↔ (m : ℤ) ∣ v 1 - v 0 := by
  change (((v 1 - v 0 : ℤ) : ZMod m) = 0) ↔ _
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

theorem affinePairImage_eq_congruence_kernel {J : Type*} [Fintype J] (t u : J → ℤ) :
    (affinePairImage t u).toAddSubgroup =
      (pairDifferenceMod (BohrLattice.Primitive.content (fun j => u j - t j)).natAbs).ker := by
  ext v
  rw [Submodule.mem_toAddSubgroup, affinePairImage_iff_content_dvd, pairDifferenceMod_ker,
    Int.natAbs_dvd]

theorem pairDifferenceMod_index (m : ℕ) : (pairDifferenceMod m).ker.index = m := by
  rw [AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr (pairDifferenceMod_surjective m)]
  simpa only [Nat.card_zmod] using
    (Nat.card_congr (AddSubgroup.topEquiv : (⊤ : AddSubgroup (ZMod m)) ≃+ ZMod m).toEquiv)

theorem affinePairImage_index {J : Type*} [Fintype J] (t u : J → ℤ) :
    (affinePairImage t u).toAddSubgroup.index =
      (BohrLattice.Primitive.content (fun j => u j - t j)).natAbs := by
  rw [affinePairImage_eq_congruence_kernel, pairDifferenceMod_index]

end Erdos3


namespace Erdos3

open scoped Matrix

theorem integerResidueMatrix_fromCols {I J N : Type*}
    (B : Matrix I J ℤ) (C : Matrix I N ℤ) (m : ℕ) :
    integerResidueMatrix (Matrix.fromCols B C) m =
      Matrix.fromCols (integerResidueMatrix B m) (integerResidueMatrix C m) := by
  ext i k
  cases k <;> rfl

theorem integerMatrix_fromCols_range {I J N : Type*} [Fintype J] [Fintype N]
    (B : Matrix I J ℤ) (C : Matrix I N ℤ) :
    (Matrix.fromCols B C).mulVecLin.range = B.mulVecLin.range ⊔ C.mulVecLin.range := by
  ext v
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨B *ᵥ (fun j => x (.inl j)), ⟨_, rfl⟩,
      C *ᵥ (fun n => x (.inr n)), ⟨_, rfl⟩, ?_⟩
    exact (Matrix.fromCols_mulVec B C x).symm.trans hx
  · rintro ⟨b, ⟨x, rfl⟩, c, ⟨y, rfl⟩, h⟩
    refine ⟨Sum.elim x y, ?_⟩
    change Matrix.fromCols B C *ᵥ Sum.elim x y = v
    rw [Matrix.fromCols_mulVec_sumElim]
    exact h

theorem pivotFullImage_eq_range {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) :
    pivotFullImage A B = (Matrix.fromCols A B).mulVecLin.range :=
  (integerMatrix_fromCols_range A B).symm

theorem pivotFullImage_split {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (C : Matrix I N ℤ) :
    pivotFullImage A (Matrix.fromCols B C) = pivotFullImage A B ⊔ C.mulVecLin.range := by
  unfold pivotFullImage
  rw [integerMatrix_fromCols_range, sup_assoc]

theorem pivotFullImage_eq_of_kernel_residues {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (C D : Matrix I N ℤ) (m : ℕ)
    (hperiod : integerScalarLattice I (m : ℤ) ≤ pivotFullImage A B)
    (hCD : integerResidueMatrix C m = integerResidueMatrix D m) :
    pivotFullImage A (Matrix.fromCols B C) = pivotFullImage A (Matrix.fromCols B D) := by
  have hc : integerScalarLattice I (m : ℤ) ≤ (Matrix.fromCols A (Matrix.fromCols B C)).mulVecLin.range := by
    rw [← pivotFullImage_eq_range, pivotFullImage_split]
    exact hperiod.trans le_sup_left
  have hd : integerScalarLattice I (m : ℤ) ≤ (Matrix.fromCols A (Matrix.fromCols B D)).mulVecLin.range := by
    rw [← pivotFullImage_eq_range, pivotFullImage_split]
    exact hperiod.trans le_sup_left
  rw [pivotFullImage_eq_range, pivotFullImage_eq_range]
  apply integerMatrixImage_eq_of_residueMatrix _ _ m hc hd
  simp only [integerResidueMatrix_fromCols, hCD]

theorem maskedIntegerImageDensity_eq_of_kernel_residues {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (C D : Matrix I N ℤ) (m : ℕ)
    (hperiod : integerScalarLattice I (m : ℤ) ≤ pivotFullImage A B)
    (hCD : integerResidueMatrix C m = integerResidueMatrix D m)
    (P : I → ℝ) (f : (I → ℝ) → ℝ) :
    maskedIntegerImageDensity A (Matrix.fromCols B C) P f =
      maskedIntegerImageDensity A (Matrix.fromCols B D) P f := by
  classical
  funext v
  have h := pivotFullImage_eq_of_kernel_residues A B C D m hperiod hCD
  exact congrArg (fun L : Submodule ℤ (I → ℤ) =>
    if v ∈ L then (L.toAddSubgroup.index : ℝ) * f (fun i => (v i : ℝ) / P i) else 0) h

end Erdos3


namespace Erdos3

open scoped Matrix Classical

def affinePairPivot {J : Type*} (t u : J → ℤ) (k : J) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, t k; 1, u k]

def affinePairFree {J : Type*} (t u : J → ℤ) (k : J) :
    Matrix (Fin 2) {j : J // j ≠ k} ℤ := fun i j => ![t j.val, u j.val] i

def affinePairColumnEquiv {J : Type*} [DecidableEq J] (k : J) :
    (Fin 2 ⊕ {j : J // j ≠ k}) ≃ Option J where
  toFun c := match c with
    | Sum.inl i => if i = 0 then none else some k
    | Sum.inr j => some j.val
  invFun c := match c with
    | none => Sum.inl 0
    | some j => if h : j = k then Sum.inl 1 else Sum.inr ⟨j, h⟩
  left_inv c := by
    rcases c with i | j
    · fin_cases i <;> simp
    · simp [j.property]
  right_inv c := by
    cases c with
    | none => rfl
    | some j => by_cases h : j = k <;> simp [h]

theorem affinePairPivot_det {J : Type*} (t u : J → ℤ) (k : J) :
    (affinePairPivot t u k).det = u k - t k := by
  simp [affinePairPivot, Matrix.det_fin_two]

theorem affinePairPivot_columns {J : Type*} [DecidableEq J] (t u : J → ℤ) (k : J) :
    Matrix.fromCols (affinePairPivot t u k) (affinePairFree t u k) =
      (affinePairMatrix t u).submatrix id (affinePairColumnEquiv k) := by
  ext i c
  rcases c with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [affinePairPivot, affinePairMatrix, affinePairColumnEquiv, Matrix.submatrix]
  · rfl

theorem affinePairPivot_image {J : Type*} [Fintype J] [DecidableEq J]
    (t u : J → ℤ) (k : J) :
    pivotFullImage (affinePairPivot t u k) (affinePairFree t u k) = affinePairImage t u := by
  rw [pivotFullImage_eq_range, affinePairPivot_columns]
  ext v
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w ∘ (affinePairColumnEquiv k).symm, ?_⟩
    change (affinePairMatrix t u).submatrix id (affinePairColumnEquiv k) *ᵥ w = v at hw
    rw [Matrix.submatrix_mulVec_equiv] at hw
    change affinePairMatrix t u *ᵥ (w ∘ (affinePairColumnEquiv k).symm) = v
    simpa only [Function.comp_id] using hw
  · rintro ⟨w, hw⟩
    change affinePairMatrix t u *ᵥ w = v at hw
    refine ⟨w ∘ affinePairColumnEquiv k, ?_⟩
    change (affinePairMatrix t u).submatrix id (affinePairColumnEquiv k) *ᵥ
      (w ∘ affinePairColumnEquiv k) = v
    rw [Matrix.submatrix_mulVec_equiv]
    simpa only [Function.comp_def, Equiv.apply_symm_apply, id_eq] using hw

theorem affinePairPivot_index {J : Type*} [Fintype J] [DecidableEq J]
    (t u : J → ℤ) (k : J) :
    (pivotFullImage (affinePairPivot t u k) (affinePairFree t u k)).toAddSubgroup.index =
      (BohrLattice.Primitive.content (fun j => u j - t j)).natAbs := by
  rw [affinePairPivot_image, affinePairImage_index]

end Erdos3


namespace Erdos3

open scoped Classical

noncomputable def latticeStarMask {I : Type*}
    (L : Submodule ℤ ((Unit ⊕ I) → ℤ)) (m : ℕ) (a : (Unit ⊕ I) → ZMod m) : ℂ := by
  classical
  exact if spatialUnstar a ∈ residueLatticeImage L m then (L.toAddSubgroup.index : ℂ) else 0

theorem latticeStarMask_bound {I : Type*} (L : Submodule ℤ ((Unit ⊕ I) → ℤ)) (m : ℕ)
    {G : ℝ} (hindex : (L.toAddSubgroup.index : ℝ) ≤ G) (a : (Unit ⊕ I) → ZMod m) :
    ‖latticeStarMask L m a‖ ≤ G := by
  classical
  unfold latticeStarMask
  split_ifs
  · simpa using hindex
  · simpa using (Nat.cast_nonneg L.toAddSubgroup.index).trans hindex

theorem latticeStarMask_eval {I : Type*} [Fintype I]
    (L : Submodule ℤ ((Unit ⊕ I) → ℤ)) (m : ℕ)
    (hperiod : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤ L) (v : (Unit ⊕ I) → ℤ) :
    latticeStarMask L m (fun i => ((spatialStar v i : ℤ) : ZMod m)) =
      if v ∈ L then (L.toAddSubgroup.index : ℂ) else 0 := by
  classical
  simp only [latticeStarMask, spatialUnstar_residue_star, ← residueLatticeImage_mem_iff L m hperiod]

theorem maskedIntegerImageDensity_star {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : Matrix (Unit ⊕ I) J ℤ) (m : ℕ)
    (hperiod : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤ pivotFullImage A B)
    (H : ℝ) (f : ((Unit ⊕ I) → ℝ) → ℝ) (v : (Unit ⊕ I) → ℤ) :
    (maskedIntegerImageDensity A B (fun _ => H) f v : ℂ) =
      latticeStarMask (pivotFullImage A B) m (fun i => ((spatialStar v i : ℤ) : ZMod m)) *
        (f (spatialUnstar (fun i => ((spatialStar v i : ℤ) : ℝ) / H)) : ℂ) := by
  classical
  rw [latticeStarMask_eval _ _ hperiod, spatialUnstar_scaled_star]
  by_cases hv : v ∈ pivotFullImage A B
  · simp only [maskedIntegerImageDensity, hv, ite_true, Complex.ofReal_mul, Complex.ofReal_natCast]
  · simp only [maskedIntegerImageDensity, hv, ite_false, Complex.ofReal_zero, zero_mul]

end Erdos3


namespace Erdos3

open scoped BigOperators

noncomputable def liftResidueMatrix {I N : Type*} {m : ℕ} (r : Matrix I N (ZMod m)) : Matrix I N ℤ :=
  fun i n => (ZMod.intCast_surjective (r i n)).choose

theorem liftResidueMatrix_residue {I N : Type*} {m : ℕ} (r : Matrix I N (ZMod m)) :
    integerResidueMatrix (liftResidueMatrix r) m = r := by
  ext i n
  exact (ZMod.intCast_surjective (r i n)).choose_spec

noncomputable def residueSpatialWeight {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (P : I → ℝ) (f : (I → ℝ) → ℝ)
    {m : ℕ} (r : Matrix I N (ZMod m)) : (I → ℤ) → ℝ :=
  maskedIntegerImageDensity A (Matrix.fromCols B (liftResidueMatrix r)) P f

theorem maskedIntegerImageDensity_eq_residueWeight {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (C : Matrix I N ℤ)
    (P : I → ℝ) (f : (I → ℝ) → ℝ) (m : ℕ)
    (hperiod : integerScalarLattice I (m : ℤ) ≤ pivotFullImage A B) :
    maskedIntegerImageDensity A (Matrix.fromCols B C) P f =
      residueSpatialWeight A B P f (integerResidueMatrix C m) := by
  apply maskedIntegerImageDensity_eq_of_kernel_residues A B C _ m hperiod
  rw [liftResidueMatrix_residue]

theorem residueSpatialWeight_factor_average {X I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (s : Finset X) (A : Matrix I I ℤ) (B : Matrix I J ℤ) (C : X → Matrix I N ℤ)
    (P : I → ℝ) (f : (I → ℝ) → ℝ) (m : ℕ) (r : Matrix I N (ZMod m))
    (hperiod : integerScalarLattice I (m : ℤ) ≤ pivotFullImage A B)
    (hresidue : ∀ x ∈ s, integerResidueMatrix (C x) m = r)
    (D : X → ℝ) (v : I → ℤ) :
    (𝔼 x ∈ s, maskedIntegerImageDensity A (Matrix.fromCols B (C x)) P f v * D x) =
      residueSpatialWeight A B P f r v * (𝔼 x ∈ s, D x) := by
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro x hx
  rw [maskedIntegerImageDensity_eq_residueWeight A B (C x) P f m hperiod, hresidue x hx]

end Erdos3


namespace Erdos3

open scoped Matrix

noncomputable def affinePairScale (H L : ℝ) : Fin 2 → ℝ := ![H, H / L]

theorem affinePairScale_pos {H L : ℝ} (hH : 0 < H) (hL : 0 < L) :
    ∀ i, 0 < affinePairScale H L i := by
  intro i
  fin_cases i
  · exact hH
  · exact div_pos hH hL

theorem normalized_affinePairPivot {J : Type*} (t u : J → ℤ) (k : J)
    {H L : ℝ} (hH : H ≠ 0) (hL : L ≠ 0) :
    normalizedIntegerPivot (affinePairPivot t u k) (affinePairScale H L) (fun _ => H) =
      !![1, (t k : ℝ) / L; 1, (u k : ℝ) / L] := by
  ext i j
  rw [normalizedIntegerPivot_entry]
  fin_cases i <;> fin_cases j <;> simp [affinePairPivot, affinePairScale, hH] <;> field_simp

theorem normalized_affinePairFree {J : Type*} [Fintype J] [DecidableEq J]
    (t u : J → ℤ) (k : J) {H L : ℝ} (hH : H ≠ 0) (hL : L ≠ 0) :
    normalizedIntegerColumns (affinePairFree t u k) (fun _ => H / L) (fun _ => H) =
      (fun i j => ![(t j.val : ℝ) / L, (u j.val : ℝ) / L] i) := by
  ext i j
  fin_cases i <;>
    simp [normalizedIntegerColumns, Matrix.mul_diagonal, Matrix.diagonal_mul, affinePairFree] <;>
    field_simp

theorem normalized_affinePairPivot_det {J : Type*} (t u : J → ℤ) (k : J)
    {H L : ℝ} (hH : H ≠ 0) (hL : L ≠ 0) :
    (normalizedIntegerPivot (affinePairPivot t u k) (affinePairScale H L) (fun _ => H)).det =
      ((u k - t k : ℤ) : ℝ) / L := by
  rw [normalized_affinePairPivot t u k hH hL]
  simp [Matrix.det_fin_two, sub_div]

theorem normalized_affinePairPivot_inverse {J : Type*} (t u : J → ℤ) (k : J)
    {H L C κ : ℝ} (hH : H ≠ 0) (hL : L ≠ 0) (hC : 1 ≤ C) (hκ : 0 < κ)
    (ht : |(t k : ℝ) / L| ≤ C) (hu : |(u k : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|) :
    ‖(matrixSupCLM (normalizedIntegerPivot (affinePairPivot t u k)
      (affinePairScale H L) (fun _ => H))).inverse‖ ≤ 4 * C / κ := by
  have hentry : ∀ i j, |normalizedIntegerPivot (affinePairPivot t u k)
      (affinePairScale H L) (fun _ => H) i j| ≤ C := by
    rw [normalized_affinePairPivot t u k hH hL]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using hC
    · exact ht
    · simpa using hC
    · exact hu
  have hd : κ ≤ |(normalizedIntegerPivot (affinePairPivot t u k)
      (affinePairScale H L) (fun _ => H)).det| := by
    rwa [normalized_affinePairPivot_det t u k hH hL]
  have h := (matrixSupCLM_inverse_norm_le _ (zero_le_one.trans hC) hentry hκ hd).2
  norm_num [mul_div_assoc, ← mul_assoc] at h
  simpa only [mul_div_assoc] using h

theorem normalized_affinePairFree_norm {J : Type*} [Fintype J] [DecidableEq J]
    (t u : J → ℤ) (k : J) {H L C : ℝ} (hH : H ≠ 0) (hL : L ≠ 0) (hC : 0 ≤ C)
    (ht : ∀ j, |(t j : ℝ) / L| ≤ C) (hu : ∀ j, |(u j : ℝ) / L| ≤ C) :
    ‖matrixSupCLM (normalizedIntegerColumns (affinePairFree t u k)
      (fun _ => H / L) (fun _ => H))‖ ≤ (Fintype.card J : ℝ) * C := by
  apply (matrixSupCLM_norm_le _ hC ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fintype.card_subtype_le _)) hC)
  rw [normalized_affinePairFree t u k hH hL]
  intro i j
  fin_cases i
  · exact ht j.val
  · exact hu j.val

end Erdos3


namespace Erdos3

open scoped BigOperators

theorem residueSpatialWeight_average_functional {X I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (s : Finset X) (outputs : Finset (I → ℤ))
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (C : X → Matrix I N ℤ)
    (P : I → ℝ) (f : (I → ℝ) → ℝ) (m : ℕ) (r : Matrix I N (ZMod m))
    (hperiod : integerScalarLattice I (m : ℤ) ≤ pivotFullImage A B)
    (hresidue : ∀ x ∈ s, integerResidueMatrix (C x) m = r)
    (D : X → (I → ℤ) → ℝ) (φ : (I → ℤ) → ℂ) :
    (𝔼 x ∈ s, 𝔼 v ∈ outputs,
      ((D x v * maskedIntegerImageDensity A (Matrix.fromCols B (C x)) P f v : ℝ) : ℂ) * φ v) =
    (𝔼 v ∈ outputs, ((residueSpatialWeight A B P f r v * (𝔼 x ∈ s, D x v) : ℝ) : ℂ) * φ v) := by
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro v _
  rw [← Finset.expect_mul]
  congr 1
  have hcast := map_expect (algebraMap ℝ ℂ)
    (fun x => D x v * maskedIntegerImageDensity A (Matrix.fromCols B (C x)) P f v) s
  simp only [Complex.coe_algebraMap] at hcast
  rw [← hcast]
  congr 1
  have h := residueSpatialWeight_factor_average s A B C P f m r hperiod hresidue (fun x => D x v) v
  convert h using 1
  apply Finset.expect_congr rfl
  intro x _
  ring

theorem residueSpatialWeight_average_comparison {X I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (s : Finset X) (outputs : Finset (I → ℤ))
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (C : X → Matrix I N ℤ)
    (P : I → ℝ) (f : (I → ℝ) → ℝ) (m : ℕ) (r : Matrix I N (ZMod m))
    (hperiod : integerScalarLattice I (m : ℤ) ≤ pivotFullImage A B)
    (hresidue : ∀ x ∈ s, integerResidueMatrix (C x) m = r)
    (mass D : X → (I → ℤ) → ℝ) (φ : (I → ℤ) → ℂ) {ε : ℝ}
    (hD : ∀ x ∈ s, ∀ v ∈ outputs, 0 ≤ D x v)
    (hφ : ∀ v ∈ outputs, ‖φ v‖ ≤ 1)
    (herror : ∀ x ∈ s, ∀ v ∈ outputs,
      |mass x v - maskedIntegerImageDensity A (Matrix.fromCols B (C x)) P f v| ≤ ε) :
    ‖(𝔼 x ∈ s, 𝔼 v ∈ outputs, ((D x v * mass x v : ℝ) : ℂ) * φ v) -
      (𝔼 v ∈ outputs, ((residueSpatialWeight A B P f r v * (𝔼 x ∈ s, D x v) : ℝ) : ℂ) * φ v)‖ ≤
        ε * (𝔼 x ∈ s, 𝔼 v ∈ outputs, D x v) := by
  classical
  rw [← residueSpatialWeight_average_functional s outputs A B C P f m r hperiod hresidue D φ]
  have h := norm_weighted_density_mean_sub_le (s.product outputs)
    (fun p => D p.1 p.2) (fun p => mass p.1 p.2)
    (fun p => maskedIntegerImageDensity A (Matrix.fromCols B (C p.1)) P f p.2)
    (fun p => φ p.2)
    (fun p hp => hD p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2)
    (fun p hp => hφ p.2 (Finset.mem_product.mp hp).2)
    (fun p hp => herror p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2)
  simp only [Finset.product_eq_sprod, Finset.expect_product] at h
  exact h

end Erdos3


namespace Erdos3

open scoped BigOperators

theorem weightedResidueSpatial_mixture_functional {X I J N : Type*}
    [Fintype X] [Fintype I] [DecidableEq I] [Fintype J] [Fintype N] [DecidableEq N]
    (p : FiniteProbabilityWeights X) (outputs : Finset (I → ℤ))
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (C : X → Matrix I N ℤ)
    (P : I → ℝ) (f : (I → ℝ) → ℝ) (m : ℕ) [NeZero m]
    (hperiod : integerScalarLattice I (m : ℤ) ≤ pivotFullImage A B)
    (D : X → (I → ℤ) → ℝ) (φ : (I → ℤ) → ℂ) :
    p.complexMean (fun x => 𝔼 v ∈ outputs,
      ((D x v * maskedIntegerImageDensity A (Matrix.fromCols B (C x)) P f v : ℝ) : ℂ) * φ v) =
    ∑ r : Matrix I N (ZMod m), 𝔼 v ∈ outputs,
      ((p.fiberMean (fun x => integerResidueMatrix (C x) m) r (fun x => D x v) *
        residueSpatialWeight A B P f r v : ℝ) : ℂ) * φ v := by
  classical
  calc
    _ = 𝔼 v ∈ outputs, ∑ r : Matrix I N (ZMod m),
        ((p.fiberMean (fun x => integerResidueMatrix (C x) m) r (fun x => D x v) *
          residueSpatialWeight A B P f r v : ℝ) : ℂ) * φ v := by
      rw [p.complexMean_finset_expect]
      apply Finset.expect_congr rfl
      intro v _
      simp_rw [maskedIntegerImageDensity_eq_residueWeight A B _ P f m hperiod]
      simpa only [Complex.ofReal_mul, mul_assoc] using
        p.complexMean_fiber_factor (fun x => integerResidueMatrix (C x) m) (fun x => D x v)
          (fun r => (residueSpatialWeight A B P f r v : ℂ) * φ v)
    _ = _ := Finset.expect_sum_comm _ _ _

theorem weightedResidueSpatial_mixture_comparison {X I J N : Type*}
    [Fintype X] [Fintype I] [DecidableEq I] [Fintype J] [Fintype N] [DecidableEq N]
    (p : FiniteProbabilityWeights X) (outputs : Finset (I → ℤ))
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (C : X → Matrix I N ℤ)
    (P : I → ℝ) (f : (I → ℝ) → ℝ) (m : ℕ) [NeZero m]
    (hperiod : integerScalarLattice I (m : ℤ) ≤ pivotFullImage A B)
    (mass D : X → (I → ℤ) → ℝ) (φ : (I → ℤ) → ℂ) {ε : ℝ}
    (hD : ∀ x, p.weight x ≠ 0 → ∀ v ∈ outputs, 0 ≤ D x v)
    (hφ : ∀ v ∈ outputs, ‖φ v‖ ≤ 1)
    (herror : ∀ x, p.weight x ≠ 0 → ∀ v ∈ outputs,
      |mass x v - maskedIntegerImageDensity A (Matrix.fromCols B (C x)) P f v| ≤ ε) :
    ‖p.complexMean (fun x => 𝔼 v ∈ outputs, ((D x v * mass x v : ℝ) : ℂ) * φ v) -
      ∑ r : Matrix I N (ZMod m), 𝔼 v ∈ outputs,
        ((p.fiberMean (fun x => integerResidueMatrix (C x) m) r (fun x => D x v) *
          residueSpatialWeight A B P f r v : ℝ) : ℂ) * φ v‖ ≤
      ε * p.mean (fun x => 𝔼 v ∈ outputs, D x v) := by
  rw [← weightedResidueSpatial_mixture_functional p outputs A B C P f m hperiod D φ]
  apply (p.norm_complexMean_sub_le _ _ (fun x => ε * (𝔼 v ∈ outputs, D x v)) ?_).trans_eq
    (p.mean_const_mul ε _)
  intro x hx
  exact norm_weighted_density_mean_sub_le outputs (D x) (mass x) _ φ
    (hD x hx) hφ (herror x hx)

end Erdos3


namespace Erdos3

open MeasureTheory
open scoped Matrix NNReal BigOperators

theorem affinePair_mesh_bound {d : ℤ} (hd : d ≠ 0) {H L δ : ℝ}
    (hH : 0 < H) (hL : 1 ≤ L) (hmesh : (d.natAbs : ℝ) * L / H ≤ δ) :
    (∀ i, 1 / affinePairScale H L i ≤ δ) ∧ (d.natAbs : ℝ) / (H / L) ≤ δ := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hd1 : (1 : ℝ) ≤ d.natAbs := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hd))
  constructor
  · intro i
    fin_cases i
    · change 1 / H ≤ δ
      apply (div_le_div_of_nonneg_right (show (1 : ℝ) ≤ d.natAbs * L by nlinarith) hH.le).trans hmesh
    · change 1 / (H / L) ≤ δ
      have he : 1 / (H / L) = L / H := by field_simp
      rw [he]
      exact (div_le_div_of_nonneg_right (show L ≤ (d.natAbs : ℝ) * L by nlinarith) hH.le).trans hmesh
  · have he : (d.natAbs : ℝ) / (H / L) = (d.natAbs : ℝ) * L / H := by field_simp
    rwa [he]

noncomputable def affinePairRowDensity {J : Type*} [Fintype J] [DecidableEq J]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0) (H L : ℝ) (hH : 0 < H) (hL : 0 < L)
    (f : ({j : J // j ≠ k} → ℝ) × (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  normalizedFiberDensity (affinePairPivot t u k) (by rwa [affinePairPivot_det])
    (affinePairFree t u k) (affinePairScale H L) (fun _ => H) (fun _ => H / L)
    (affinePairScale_pos hH hL) (fun _ => hH) f

theorem affinePair_probability_error {J : Type*} [Fintype J] [DecidableEq J]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0) (v : Fin 2 → ℤ)
    (hcong : BohrLattice.Primitive.content (fun j => u j - t j) ∣ v 1 - v 0)
    {H L C κ R F δ : ℝ} (Q : ℕ) (K : ℝ≥0)
    (hH : 0 < H) (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ)
    (hR : 0 ≤ R) (hF : 0 ≤ F) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : ∀ j, |(t j : ℝ) / L| ≤ C) (hu : ∀ j, |(u j : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|)
    (hQ : (BohrLattice.Primitive.content (fun j => u j - t j)).natAbs ≤ Q)
    (hmesh : ((u k - t k).natAbs : ℝ) * L / H ≤ δ)
    (f : ({j : J // j ≠ k} → ℝ) × (Fin 2 → ℝ) → ℝ)
    (hf0 : ∀ z, 0 ≤ f z) (hf : LipschitzWith K f)
    (hsupport : ∀ z, R < ‖z‖ → f z = 0) (hmass : (∫ z, f z) = 1)
    (hsmall : (2 * R + 2) ^ (2 + Fintype.card {j : J // j ≠ k}) * K * δ ≤ 1 / 2)
    (hbound : ∀ z, ‖f z‖ ≤ F) :
    ∃ hM : 0 < scaledInputMass f (affinePairScale H L) (fun _ => H / L),
      |H ^ 2 * (integerImagePMF (affinePairPivot t u k) (affinePairFree t u k) f hf0
          (affinePairScale H L) (fun _ => H / L)
          (affinePairScale_pos hH (zero_lt_one.trans_le hL))
          (fun _ => div_pos hH (zero_lt_one.trans_le hL)) hsupport hM v).toReal -
        ((BohrLattice.Primitive.content (fun j => u j - t j)).natAbs : ℝ) *
          affinePairRowDensity t u k hne H L hH (zero_lt_one.trans_le hL) f
            (fun i => (v i : ℝ) / H)| ≤
        normalizedFiberErrorConstant 2 (Fintype.card {j : J // j ≠ k}) Q
          (4 * C / κ) ((Fintype.card J : ℝ) * C) R F K * δ := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hA : (affinePairPivot t u k).det ≠ 0 := by rwa [affinePairPivot_det]
  have hv : v ∈ pivotFullImage (affinePairPivot t u k) (affinePairFree t u k) := by
    rwa [affinePairPivot_image, affinePairImage_iff_content_dvd]
  have hm : (0 : ℤ) < (u k - t k).natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr hne
  have hdiv : (affinePairPivot t u k).det ∣ ((u k - t k).natAbs : ℤ) := by
    rw [affinePairPivot_det]
    exact Int.dvd_natAbs_self
  have hmeshes := affinePair_mesh_bound hne hH hL hmesh
  have hi : ((pivotFullImage (affinePairPivot t u k) (affinePairFree t u k)).toAddSubgroup.index : ℝ) ≤ Q := by
    rw [affinePairPivot_index]
    exact_mod_cast hQ
  have hinv : ‖(normalizedPivotEquiv (affinePairPivot t u k) hA
      (affinePairScale H L) (fun _ => H) (affinePairScale_pos hH hL0) (fun _ => hH)).symm.toContinuousLinearMap‖ ≤
      4 * C / κ := by
    rw [normalizedPivotEquiv_inverse_eq]
    exact normalized_affinePairPivot_inverse t u k hH.ne' hL0.ne' hC hκ (ht k) (hu k) hgap
  have hcol := normalized_affinePairFree_norm t u k hH.ne' hL0.ne' (zero_le_one.trans hC) ht hu
  have h := normalizedIntegerFiber_uniform_error (affinePairPivot t u k) hA (affinePairFree t u k)
    (m := ((u k - t k).natAbs : ℤ)) v hv hm hdiv (affinePairScale H L) (fun _ => H) (fun _ => H / L)
    (affinePairScale_pos hH hL0) (fun _ => hH) (fun _ => div_pos hH hL0)
    f hf hR hδ hδ1 hF hmeshes.1 (fun _ => by
      rw [Int.cast_natCast]
      exact hmeshes.2)
    hsupport hmass (by simpa only [Fintype.card_fin] using hsmall) hbound hi hinv hcol
  obtain ⟨hM, he⟩ := h
  refine ⟨hM, ?_⟩
  rw [normalizedIntegerFiberOutputMass_pmf _ _ f hf0 _ _ _ (affinePairScale_pos hH hL0)
    (fun _ => div_pos hH hL0) hsupport hM v, affinePairPivot_index] at he
  simpa only [Fin.prod_univ_two, Fintype.card_fin, pow_two, affinePairRowDensity] using he

theorem affinePair_probability_law {J : Type*} [Fintype J] [DecidableEq J]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    {H L C κ R F δ : ℝ} (Q : ℕ) (K : ℝ≥0)
    (hH : 0 < H) (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ)
    (hR : 0 ≤ R) (hF : 0 ≤ F) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : ∀ j, |(t j : ℝ) / L| ≤ C) (hu : ∀ j, |(u j : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|)
    (hQ : (BohrLattice.Primitive.content (fun j => u j - t j)).natAbs ≤ Q)
    (hmesh : ((u k - t k).natAbs : ℝ) * L / H ≤ δ)
    (f : ({j : J // j ≠ k} → ℝ) × (Fin 2 → ℝ) → ℝ)
    (hf0 : ∀ z, 0 ≤ f z) (hf : LipschitzWith K f)
    (hsupport : ∀ z, R < ‖z‖ → f z = 0) (hmass : (∫ z, f z) = 1)
    (hsmall : (2 * R + 2) ^ (2 + Fintype.card {j : J // j ≠ k}) * K * δ ≤ 1 / 2)
    (hbound : ∀ z, ‖f z‖ ≤ F) :
    ∃ hM : 0 < scaledInputMass f (affinePairScale H L) (fun _ => H / L), ∀ v,
      |H ^ 2 * (integerImagePMF (affinePairPivot t u k) (affinePairFree t u k) f hf0
          (affinePairScale H L) (fun _ => H / L)
          (affinePairScale_pos hH (zero_lt_one.trans_le hL))
          (fun _ => div_pos hH (zero_lt_one.trans_le hL)) hsupport hM v).toReal -
        (if BohrLattice.Primitive.content (fun j => u j - t j) ∣ v 1 - v 0 then
          ((BohrLattice.Primitive.content (fun j => u j - t j)).natAbs : ℝ) *
          affinePairRowDensity t u k hne H L hH (zero_lt_one.trans_le hL) f
            (fun i => (v i : ℝ) / H) else 0)| ≤
        normalizedFiberErrorConstant 2 (Fintype.card {j : J // j ≠ k}) Q
          (4 * C / κ) ((Fintype.card J : ℝ) * C) R F K * δ := by
  classical
  obtain ⟨hM, hzero⟩ := affinePair_probability_error t u k hne 0 (by simp) Q K
    hH hL hC hκ hR hF hδ hδ1 ht hu hgap hQ hmesh f hf0 hf hsupport hmass hsmall hbound
  refine ⟨hM, fun v => ?_⟩
  by_cases hc : BohrLattice.Primitive.content (fun j => u j - t j) ∣ v 1 - v 0
  · obtain ⟨hM', hv⟩ := affinePair_probability_error t u k hne v hc Q K
      hH hL hC hκ hR hF hδ hδ1 ht hu hgap hQ hmesh f hf0 hf hsupport hmass hsmall hbound
    simpa only [hc, ite_true] using hv
  · have hnot : v ∉ pivotFullImage (affinePairPivot t u k) (affinePairFree t u k) := by
      simpa only [affinePairPivot_image, affinePairImage_iff_content_dvd] using hc
    have hz := integerImagePMF_zero_off_image (affinePairPivot t u k) (affinePairFree t u k)
      f hf0 (affinePairScale H L) (fun _ => H / L)
      (affinePairScale_pos hH (zero_lt_one.trans_le hL))
      (fun _ => div_pos hH (zero_lt_one.trans_le hL)) hsupport hM v hnot
    simp only [hc, ite_false, hz, ENNReal.toReal_zero, mul_zero, sub_self, abs_zero]
    exact (abs_nonneg _).trans hzero

end Erdos3


namespace Erdos3

open scoped NNReal Matrix

noncomputable def smoothPairRowLipschitz {J : Type*} [Fintype J] [DecidableEq J] (k : J) : ℝ≥0 :=
  ((Fintype.card {j : J // j ≠ k} + 2 : ℕ) : ℝ≥0) * probabilityProfileLipschitz

theorem smooth_affinePair_probability_law {J : Type*} [Fintype J] [DecidableEq J]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    {H L C κ δ : ℝ} (Q : ℕ) (hH : 0 < H) (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : ∀ j, |(t j : ℝ) / L| ≤ C) (hu : ∀ j, |(u j : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|)
    (hQ : (BohrLattice.Primitive.content (fun j => u j - t j)).natAbs ≤ Q)
    (hmesh : ((u k - t k).natAbs : ℝ) * L / H ≤ δ)
    (hsmall : (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k}) *
      smoothPairRowLipschitz k * δ ≤ 1 / 2) :
    let f := splitSmoothProductProfile {j : J // j ≠ k} (Fin 2)
    ∃ hM : 0 < scaledInputMass f (affinePairScale H L) (fun _ => H / L), ∀ v,
      |H ^ 2 * (integerImagePMF (affinePairPivot t u k) (affinePairFree t u k) f
          (fun z => (splitSmoothProductProfile_range _ _ z).1)
          (affinePairScale H L) (fun _ => H / L)
          (affinePairScale_pos hH (zero_lt_one.trans_le hL))
          (fun _ => div_pos hH (zero_lt_one.trans_le hL))
          (splitSmoothProductProfile_zero_outside _ _) hM v).toReal -
        (if BohrLattice.Primitive.content (fun j => u j - t j) ∣ v 1 - v 0 then
          ((BohrLattice.Primitive.content (fun j => u j - t j)).natAbs : ℝ) *
            affinePairRowDensity t u k hne H L hH (zero_lt_one.trans_le hL) f
              (fun i => (v i : ℝ) / H) else 0)| ≤
        normalizedFiberErrorConstant 2 (Fintype.card {j : J // j ≠ k}) Q
          (4 * C / κ) ((Fintype.card J : ℝ) * C) 1 1 (smoothPairRowLipschitz k) * δ := by
  dsimp only
  have hLip : LipschitzWith (smoothPairRowLipschitz k)
      (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2)) := by
    simpa only [smoothPairRowLipschitz, Fintype.card_fin] using
      splitSmoothProductProfile_lipschitz {j : J // j ≠ k} (Fin 2)
  have hbound (z : ({j : J // j ≠ k} → ℝ) × (Fin 2 → ℝ)) :
      ‖splitSmoothProductProfile {j : J // j ≠ k} (Fin 2) z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (splitSmoothProductProfile_range _ _ z).1]
    exact (splitSmoothProductProfile_range _ _ z).2
  exact affinePair_probability_law t u k hne Q (smoothPairRowLipschitz k)
    hH hL hC hκ (by norm_num) (by norm_num) hδ hδ1 ht hu hgap hQ hmesh
    (splitSmoothProductProfile {j : J // j ≠ k} (Fin 2))
    (fun z => (splitSmoothProductProfile_range _ _ z).1) hLip
    (splitSmoothProductProfile_zero_outside _ _) (splitSmoothProductProfile_integral _ _)
    (by simpa only [show 2 * (1 : ℝ) + 2 = 4 by norm_num] using hsmall) hbound

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SquarefreeSplitCount
noncomputable section
namespace OAI

section

namespace Erdos3

variable {ι σ : Type*} [Fintype ι]

noncomputable def SquarefreeIndex.ofFinset (S : Finset ι) : SquarefreeIndex ι := by
  classical
  exact ⟨Finsupp.equivFunOnFinite.symm (fun i => if i ∈ S then 1 else 0),
    fun i => by
      change (if i ∈ S then 1 else 0) ≤ 1
      split_ifs <;> omega⟩

theorem SquarefreeIndex.ofFinset_apply [DecidableEq ι] (S : Finset ι) (i : ι) :
    (ofFinset S).val i = if i ∈ S then 1 else 0 := by
  classical
  simp [ofFinset]

theorem SquarefreeIndex.support_ofFinset (S : Finset ι) : (ofFinset S).val.support = S := by
  classical
  ext i
  simp only [Finsupp.mem_support_iff, ofFinset_apply]
  split_ifs <;> simp_all

theorem SquarefreeIndex.ofFinset_support (a : SquarefreeIndex ι) : ofFinset a.val.support = a := by
  classical
  apply Subtype.ext
  ext i
  rw [ofFinset_apply]
  have hi := a.property i
  split_ifs with h
  · have := Finsupp.mem_support_iff.mp h
    omega
  · exact (Finsupp.notMem_support_iff.mp h).symm

theorem SquarefreeIndex.ofFinset_add_complement [DecidableEq ι] (S T : Finset ι) (hST : S ⊆ T) :
    (ofFinset S).val + (ofFinset (T \ S)).val = (ofFinset T).val := by
  classical
  ext i
  simp only [Finsupp.add_apply, ofFinset_apply, Finset.mem_sdiff]
  by_cases hi : i ∈ S
  · simp only [hi, hST hi, not_true_eq_false, and_false, ite_true, ite_false, add_zero]
  · by_cases hj : i ∈ T <;> simp [hi, hj]

theorem SquarefreeIndex.blockDegree_ofFinset [DecidableEq σ] (π : ι → σ)
    (S : Finset ι) (i : σ) :
    blockDegree π (ofFinset S).val i = (S.filter fun j => π j = i).card := by
  classical
  rw [blockDegree_apply]
  simp only [ofFinset_apply]
  have h : (fun j => if π j = i then (if j ∈ S then 1 else 0) else 0) =
      (fun j => if j ∈ S ∧ π j = i then 1 else 0) := by
    funext j
    split_ifs <;> simp_all
  rw [h]
  have hs : (Finset.univ.filter fun j => j ∈ S ∧ π j = i) =
      S.filter (fun j => π j = i) := by ext j; simp
  simpa only [Finset.sum_boole, Nat.cast_id] using congrArg Finset.card hs

theorem SquarefreeIndex.blockDegree_support [DecidableEq σ] (π : ι → σ)
    (a : SquarefreeIndex ι) (i : σ) :
    blockDegree π a.val i = (a.val.support.filter fun j => π j = i).card := by
  rw [← blockDegree_ofFinset π a.val.support i, ofFinset_support]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def fullShiftExponent (n : ℕ) : Fin n →₀ ℕ :=
  (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin n))).val

theorem fullShiftExponent_apply (n : ℕ) (i : Fin n) : fullShiftExponent n i = 1 := by
  simp only [fullShiftExponent, SquarefreeIndex.ofFinset_apply, Finset.mem_univ, ite_true]

theorem fullShiftExponent_sum (n : ℕ) : (fullShiftExponent n).sum (fun _ e => e) = n := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [fullShiftExponent_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

theorem exponent_eq_full_or_missing {n : ℕ} (d : Fin n →₀ ℕ)
    (hd : d.sum (fun _ e => e) ≤ n) : d = fullShiftExponent n ∨ ∃ i, d i = 0 := by
  by_cases hz : ∃ i, d i = 0
  · exact Or.inr hz
  left
  have hpos (i : Fin n) : 1 ≤ d i := by
    have hn : d i ≠ 0 := fun hi => hz ⟨i, hi⟩
    omega
  have hsum : (∑ i, d i) ≤ n := by
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd
  ext i
  rw [fullShiftExponent_apply]
  by_contra hi
  have hstrict : (1 : ℕ) < d i := by have := hpos i; omega
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hpos j)
    ⟨i, Finset.mem_univ i, hstrict⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
  omega

end Erdos3

end

section

namespace Erdos3

variable {ι σ : Type*} [Fintype ι]

omit [Fintype ι] in
theorem SquarefreeIndex.support_subset_of_add (a b c : SquarefreeIndex ι)
    (h : a.val + b.val = c.val) : a.val.support ⊆ c.val.support := by
  intro i hi
  apply Finsupp.mem_support_iff.mpr
  have ha := Finsupp.mem_support_iff.mp hi
  have hs := congrArg (fun u : ι →₀ ℕ => u i) h
  simp only [Finsupp.add_apply] at hs
  omega

abbrev SquarefreeSplit (π : ι → σ) (c : SquarefreeIndex ι) (a b : σ → ℕ) :=
  {p : SquarefreeIndex ι × SquarefreeIndex ι //
    p.1.val + p.2.val = c.val ∧ blockDegree π p.1.val = a ∧ blockDegree π p.2.val = b}

theorem squarefreeSplit_ext (π : ι → σ) (c : SquarefreeIndex ι) (a b : σ → ℕ)
    (p q : SquarefreeSplit π c a b) (h : p.val.1 = q.val.1) : p = q := by
  apply Subtype.ext
  apply Prod.ext h
  apply Subtype.ext
  have hs := p.property.1.trans q.property.1.symm
  rw [h] at hs
  exact add_left_cancel hs

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι κ σ : Type*}

def SquarefreeIndex.permute (e : ι ≃ κ) : SquarefreeIndex ι ≃ SquarefreeIndex κ where
  toFun a := ⟨Finsupp.equivMapDomain e a.val, fun j => a.property (e.symm j)⟩
  invFun b := ⟨Finsupp.equivMapDomain e.symm b.val, fun i => b.property (e i)⟩
  left_inv a := Subtype.ext ((Finsupp.equivCongrLeft e).left_inv a.val)
  right_inv b := Subtype.ext ((Finsupp.equivCongrLeft e).right_inv b.val)

@[simp] theorem SquarefreeIndex.permute_apply (e : ι ≃ κ) (a : SquarefreeIndex ι) (j : κ) :
    (permute e a).val j = a.val (e.symm j) := rfl

theorem SquarefreeIndex.permute_symm (e : ι ≃ κ) : (permute e).symm = permute e.symm := rfl

theorem SquarefreeIndex.permute_disjoint (e : ι ≃ κ) (a b : SquarefreeIndex ι) :
    Disjoint (permute e a).val.support (permute e b).val.support ↔
      Disjoint a.val.support b.val.support := Finset.disjoint_map e.toEmbedding

theorem SquarefreeIndex.permute_disjointAdd (e : ι ≃ κ) (a b : SquarefreeIndex ι)
    (hab : Disjoint a.val.support b.val.support) :
    permute e (a.disjointAdd b hab) =
      (permute e a).disjointAdd (permute e b) ((permute_disjoint e a b).mpr hab) := by
  apply Subtype.ext
  ext j
  rfl

theorem SquarefreeIndex.permute_zero_iff (e : ι ≃ κ) (a : SquarefreeIndex ι) :
    (permute e a).val = 0 ↔ a.val = 0 := by
  constructor
  · intro h
    ext i
    have hi := congrArg (fun c : κ →₀ ℕ => c (e i)) h
    simpa only [permute_apply, Equiv.symm_apply_apply, Finsupp.zero_apply] using hi
  · intro h
    ext j
    simp only [permute_apply, h, Finsupp.zero_apply]

theorem SquarefreeIndex.permute_total [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (a : SquarefreeIndex ι) :
    (∑ j, (permute e a).val j) = ∑ i, a.val i :=
  Equiv.sum_comp e.symm (fun i => a.val i)

theorem SquarefreeIndex.permute_blockDegree [Fintype ι] (π : ι → σ)
    (e : ι ≃ ι) (he : ∀ i, π (e i) = π i) (a : SquarefreeIndex ι) :
    blockDegree π (permute e a).val = blockDegree π a.val := by
  classical
  ext i
  simp only [blockDegree_apply, permute_apply]
  calc
    (∑ j, if π j = i then a.val (e.symm j) else 0) =
        ∑ j, if π (e j) = i then a.val j else 0 := by
      simpa only [Equiv.symm_apply_apply] using
        (Equiv.sum_comp e (fun j => if π j = i then a.val (e.symm j) else 0)).symm
    _ = _ := by simp only [he]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

noncomputable def blockExponent (π : ι → σ) (a : ι →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (blockDegree π a)

@[simp] theorem blockExponent_apply (π : ι → σ) (a : ι →₀ ℕ) (i : σ) :
    blockExponent π a i = blockDegree π a i := rfl

@[simp] theorem blockExponent_zero (π : ι → σ) : blockExponent π 0 = 0 := by
  ext i
  simp only [blockExponent_apply, blockDegree_zero, Pi.zero_apply, Finsupp.zero_apply]

theorem blockExponent_permute (π : ι → σ) (e : Equiv.Perm ι)
    (he : ∀ i, π (e i) = π i) (a : SquarefreeIndex ι) :
    blockExponent π (SquarefreeIndex.permute e a).val = blockExponent π a.val := by
  ext i
  simp only [blockExponent_apply, SquarefreeIndex.permute_blockDegree π e he a]

def multidegreeFactorial (a : σ → ℕ) : ℕ := ∏ i, (a i).factorial

theorem multidegreeFactorial_pos (a : σ → ℕ) : 0 < multidegreeFactorial a :=
  Finset.prod_pos fun i _ => Nat.factorial_pos (a i)

end Erdos3

end

section

namespace Erdos3

theorem SquarefreeIndex.permute_weight {ι κ : Type*} (e : ι ≃ κ)
    (a : SquarefreeIndex ι) (x : ι → ℚ) :
    ((permute e a).val.prod fun j n => x (e.symm j) ^ n) =
      a.val.prod (fun i n => x i ^ n) := by
  change (Finsupp.equivMapDomain e a.val).prod _ = _
  rw [Finsupp.prod_equivMapDomain]
  simp only [Equiv.symm_apply_apply]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {σ : Type*} [Fintype σ]

def blockSplitMultiplicity (a b : σ → ℕ) : ℕ := ∏ i, (a i + b i).choose (a i)

theorem multidegreeFactorial_split (a b : σ → ℕ) :
    multidegreeFactorial a * multidegreeFactorial b * blockSplitMultiplicity a b =
      multidegreeFactorial (a + b) := by
  simp only [multidegreeFactorial, blockSplitMultiplicity, ← Finset.prod_mul_distrib, Pi.add_apply]
  apply Finset.prod_congr rfl
  intro i _
  have h := Nat.add_choose_mul_factorial_mul_factorial (b i) (a i)
  rw [Nat.add_comm (b i) (a i)] at h
  calc
    (a i).factorial * (b i).factorial * (a i + b i).choose (a i) =
        (a i + b i).choose (a i) * (b i).factorial * (a i).factorial := by ac_rfl
    _ = _ := h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

noncomputable def squarefreeSplitSubsetEquiv (π : ι → σ) (c : SquarefreeIndex ι)
    (a b : σ → ℕ) (hc : blockDegree π c.val = a + b) :
    SquarefreeSplit π c a b ≃
      {T : Finset ι // T ⊆ c.val.support ∧ ∀ i, (T.filter fun j => π j = i).card = a i} where
  toFun p := ⟨p.val.1.val.support, by
    refine ⟨SquarefreeIndex.support_subset_of_add _ _ _ p.property.1, ?_⟩
    intro i
    rw [← SquarefreeIndex.blockDegree_support π p.val.1 i, p.property.2.1]⟩
  invFun T := by
    let u := SquarefreeIndex.ofFinset T.val
    let v := SquarefreeIndex.ofFinset (c.val.support \ T.val)
    have huv : u.val + v.val = c.val := by
      have h := SquarefreeIndex.ofFinset_add_complement T.val c.val.support T.property.1
      simpa only [SquarefreeIndex.ofFinset_support] using h
    have hu : blockDegree π u.val = a := by
      ext i
      exact (SquarefreeIndex.blockDegree_ofFinset π T.val i).trans (T.property.2 i)
    have hv : blockDegree π v.val = b := by
      have h := congrArg (blockDegree π) huv
      rw [blockDegree_add, hu, hc] at h
      exact add_left_cancel h
    exact ⟨(u, v), huv, hu, hv⟩
  left_inv p := squarefreeSplit_ext π c a b _ _ (SquarefreeIndex.ofFinset_support p.val.1)
  right_inv T := Subtype.ext (SquarefreeIndex.support_ofFinset T.val)

theorem card_squarefreeSplit (π : ι → σ) (c : SquarefreeIndex ι) (a b : σ → ℕ)
    (hc : blockDegree π c.val = a + b) :
    Fintype.card (SquarefreeSplit π c a b) = blockSplitMultiplicity a b := by
  classical
  rw [Fintype.card_congr (squarefreeSplitSubsetEquiv π c a b hc), card_blockSubsets]
  unfold blockSplitMultiplicity
  apply Finset.prod_congr rfl
  intro i _
  rw [← SquarefreeIndex.blockDegree_support π c i, hc, Pi.add_apply]

omit [Fintype σ] [DecidableEq ι] [DecidableEq σ] in
theorem squarefreeSplit_degree (π : ι → σ) (c : SquarefreeIndex ι) (a b : σ → ℕ)
    (p : SquarefreeSplit π c a b) : blockDegree π c.val = a + b := by
  rw [← p.property.1, blockDegree_add, p.property.2.1, p.property.2.2]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.DualAdjointAction
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

@[simp] theorem dualAdjoint_zero (g : NilpotentLieBCHGroup L s hnil) :
    dualAdjoint g 0 = 0 := by
  apply dualTangentElement_injective (hnil := hnil)
  rw [← dualAdjoint_spec, dualTangentElement_zero, mul_one, mul_inv_cancel]

theorem dualAdjoint_add (g : NilpotentLieBCHGroup L s hnil) (x y : L) :
    dualAdjoint g (x + y) = dualAdjoint g x + dualAdjoint g y := by
  apply dualTangentElement_injective (hnil := hnil)
  rw [← dualAdjoint_spec, ← dualTangentElement_mul, ← dualTangentElement_mul,
    ← dualAdjoint_spec, ← dualAdjoint_spec]
  group

@[simp] theorem dualAdjoint_neg (g : NilpotentLieBCHGroup L s hnil) (x : L) :
    dualAdjoint g (-x) = -dualAdjoint g x := by
  apply dualTangentElement_injective (hnil := hnil)
  rw [← dualAdjoint_spec, dualAdjoint_neg_spec]

theorem dualAdjoint_sub (g : NilpotentLieBCHGroup L s hnil) (x y : L) :
    dualAdjoint g (x - y) = dualAdjoint g x - dualAdjoint g y := by
  simp only [sub_eq_add_neg, dualAdjoint_add, dualAdjoint_neg]

@[simp] theorem dualAdjoint_one (x : L) :
    dualAdjoint (1 : NilpotentLieBCHGroup L s hnil) x = x := by
  apply dualTangentElement_injective (hnil := hnil)
  rw [← dualAdjoint_spec, map_one, one_mul, inv_one, mul_one]

theorem dualAdjoint_mul (g h : NilpotentLieBCHGroup L s hnil) (x : L) :
    dualAdjoint (g * h) x = dualAdjoint g (dualAdjoint h x) := by
  apply dualTangentElement_injective (hnil := hnil)
  rw [← dualAdjoint_spec, ← dualAdjoint_spec, ← dualAdjoint_spec, map_mul]
  group

@[simp] theorem dualAdjoint_inv_cancel (g : NilpotentLieBCHGroup L s hnil) (x : L) :
    dualAdjoint g⁻¹ (dualAdjoint g x) = x := by
  rw [← dualAdjoint_mul, inv_mul_cancel, dualAdjoint_one]

@[simp] theorem dualAdjoint_cancel_inv (g : NilpotentLieBCHGroup L s hnil) (x : L) :
    dualAdjoint g (dualAdjoint g⁻¹ x) = x := by
  rw [← dualAdjoint_mul, mul_inv_cancel, dualAdjoint_one]

theorem dualAdjoint_injective (g : NilpotentLieBCHGroup L s hnil) :
    Function.Injective (dualAdjoint g) := by
  intro x y h
  simpa only [dualAdjoint_inv_cancel] using congrArg (dualAdjoint g⁻¹) h

noncomputable def dualAdjointAddEquiv (g : NilpotentLieBCHGroup L s hnil) : L ≃+ L where
  toFun := dualAdjoint g
  invFun := dualAdjoint g⁻¹
  left_inv := dualAdjoint_inv_cancel g
  right_inv := dualAdjoint_cancel_inv g
  map_add' := dualAdjoint_add g

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MultiaffinePhaseDifference
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical
open CircleFourier

theorem norm_affine_fin_phase_mean (M : ℕ) (a b : ℝ) :
    ‖𝔼 t : Fin M, character ((a*(t.val : ℝ)+b : ℝ) : CircleFourier.Circle)‖ =
      ‖geometricCharacterMean M (a : CircleFourier.Circle)‖ := by
  have he (t : Fin M) :
      character ((a*(t.val : ℝ)+b : ℝ) : CircleFourier.Circle) =
        character (b : CircleFourier.Circle) * character (t.val • (a : CircleFourier.Circle)) := by
    have hr : a*(t.val : ℝ)+b = b+t.val • a := by simp only [nsmul_eq_mul]; ring
    rw [hr, AddCircle.coe_add, AddCircle.coe_nsmul, character_add]
  simp_rw [he]
  rw [← Finset.mul_expect, norm_mul, norm_character, one_mul]
  rfl

noncomputable def multiaffineIntervalPhase {n : ℕ} {N : Fin n → ℕ} {M : ℕ}
    (a b : Finset (Fin n) → ℝ) (u : Fin n → ℝ) (w : ℝ)
    (x : ∀ i, Fin (N i)) (t : Fin M) : ℂ :=
  character ((multiaffineExpansion (fun S => a S*(w+(t.val : ℝ))+b S)
    (fun i => u i+((x i).val : ℝ)) : ℝ) : CircleFourier.Circle)

theorem multiaffine_phase_difference_mean {n : ℕ} (N : Fin n → ℕ) (M : ℕ)
    (a b : Finset (Fin n) → ℝ) (u : Fin n → ℝ) (w : ℝ)
    (x y : ∀ i, Fin (N i)) :
    ‖𝔼 t : Fin M, iteratedBoxDifference n (multiaffineIntervalPhase a b u w) x y t‖ =
      ‖geometricCharacterMean M
        ((a Finset.univ * ∏ i, (((x i).val : ℝ)-((y i).val : ℝ)) : ℝ) : CircleFourier.Circle)‖ := by
  unfold multiaffineIntervalPhase
  simp_rw [iteratedBoxDifference_character,
    multiaffineExpansion_box_difference n
      (fun S (t : Fin M) => a S*(w+(t.val : ℝ))+b S)
      (fun i (j : Fin (N i)) => u i+(j.val : ℝ)), add_sub_add_left_eq_sub]
  let D := ∏ i, (((x i).val : ℝ)-((y i).val : ℝ))
  change ‖𝔼 t : Fin M,
    character (((a Finset.univ*(w+(t.val : ℝ))+b Finset.univ)*D : ℝ) : CircleFourier.Circle)‖ =
      ‖geometricCharacterMean M (a Finset.univ*D : CircleFourier.Circle)‖
  have he (t : Fin M) : (a Finset.univ*(w+(t.val : ℝ))+b Finset.univ)*D =
      (a Finset.univ*D)*(t.val : ℝ)+(a Finset.univ*w+b Finset.univ)*D := by ring
  simp_rw [he]
  exact norm_affine_fin_phase_mean M _ _

theorem multiaffine_phase_box_bias {n : ℕ} (N : Fin n → ℕ) (hN : ∀ i, 0 < N i)
    (M : ℕ) (hM : 0 < M) (a b : Finset (Fin n) → ℝ) (u : Fin n → ℝ) (w : ℝ)
    {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hbias : ζ ≤ ‖𝔼 x : ∀ i, Fin (N i), 𝔼 t : Fin M, multiaffineIntervalPhase a b u w x t‖) :
    ζ^(2^n) ≤ 𝔼 y : (∀ i, Fin (N i)), 𝔼 x : (∀ i, Fin (N i)),
      ‖geometricCharacterMean M
        ((a Finset.univ * ∏ i, (((x i).val : ℝ)-((y i).val : ℝ)) : ℝ) : CircleFourier.Circle)‖ := by
  let : ∀ i, Nonempty (Fin (N i)) := fun i => ⟨⟨0, hN i⟩⟩
  let : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  have h := (pow_le_pow_left₀ hζ hbias (2^n)).trans
    (iterated_box_cauchy_schwarz n (multiaffineIntervalPhase a b u w))
  simp_rw [multiaffine_phase_difference_mean] at h
  rwa [Finset.expect_comm] at h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ShiftedSmoothLawBounds
noncomputable section
namespace OAI

section

namespace Erdos3

theorem smoothSamplingScale_pos {S : ℝ}
    (hS : 8 * (probabilityProfileLipschitz : ℝ) ≤ S) : 0 < S := by
  have hA : (1 : ℝ) ≤ probabilityProfileLipschitz := probabilityProfileLipschitz_one_le
  linarith

theorem shiftedSmoothSampleSum_bounds (a : ℝ) {S : ℝ}
    (hS : 8 * (probabilityProfileLipschitz : ℝ) ≤ S) :
    S / 2 ≤ shiftedSmoothSampleSum a S ∧ shiftedSmoothSampleSum a S ≤ 3 * S / 2 := by
  have hA : (1 : ℝ) ≤ probabilityProfileLipschitz := probabilityProfileLipschitz_one_le
  have hS1 : 1 ≤ S := by linarith
  have hS0 := smoothSamplingScale_pos hS
  have he := shiftedSmoothSampleSum_error a hS1
  have hsmall : 4 * (probabilityProfileLipschitz : ℝ) / S ≤ 1 / 2 :=
    (div_le_iff₀ hS0).mpr (by linarith)
  have hb := abs_le.mp (he.trans hsmall)
  have hlo : (1 / 2 : ℝ) ≤ shiftedSmoothSampleSum a S / S := by linarith [hb.1]
  have hhi : shiftedSmoothSampleSum a S / S ≤ (3 / 2 : ℝ) := by linarith [hb.2]
  constructor
  · linarith [(le_div_iff₀ hS0).mp hlo]
  · linarith [(div_le_iff₀ hS0).mp hhi]

theorem shiftedSmoothCoefficientPMF_le (a : ℝ) {S : ℝ}
    (hS : 8 * (probabilityProfileLipschitz : ℝ) ≤ S) (k : ℤ) :
    (shiftedSmoothCoefficientPMF a S (smoothSamplingScale_pos hS)
      (shiftedSmoothSampleSum_pos a hS) k).toReal ≤ 2 / S := by
  rw [shiftedSmoothCoefficientPMF_apply]
  have hZ := shiftedSmoothSampleSum_pos a hS
  calc
    _ ≤ 1 / shiftedSmoothSampleSum a S :=
      div_le_div_of_nonneg_right (smoothProbabilityProfile_range _).2 hZ.le
    _ ≤ 2 / S := (div_le_div_iff₀ hZ (smoothSamplingScale_pos hS)).mpr
      (by linarith [(shiftedSmoothSampleSum_bounds a hS).1])

theorem shiftedSmoothCoefficientPMF_support (a : ℝ) {S : ℝ} (hS : 0 < S)
    (hZ : 0 < shiftedSmoothSampleSum a S) {k : ℤ}
    (hk : k ∈ (shiftedSmoothCoefficientPMF a S hS hZ).support) :
    |(k : ℝ) - a| < 3 * S / 4 := by
  by_contra! h
  have hz : smoothProbabilityProfile (((k : ℝ) - a) / S) = 0 := by
    apply smoothProbabilityProfile_zero
    rw [abs_div, abs_of_pos hS]
    apply (le_div_iff₀ hS).mpr
    linarith
  apply hk
  change ENNReal.ofReal (smoothProbabilityProfile (((k : ℝ) - a) / S) /
    shiftedSmoothSampleSum a S) = 0
  simp only [hz, zero_div, ENNReal.ofReal_zero]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ShiftedSmoothProductLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

theorem rectangular_profile_mass_lower {I : Type*} [Fintype I]
    (f : (I → ℝ) → ℝ) {L : ℝ≥0} (hf : LipschitzWith L f)
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) {R δ : ℝ} (hR : 0 ≤ R)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ i, 1 / S i ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) (hintegral : (∫ x, f x) = 1)
    (hsmall : (2 * R + 2) ^ Fintype.card I * L * δ ≤ 1 / 2) :
    (∏ i, S i) / 2 ≤ ∑' k, rectangularWeight f a S k := by
  have he := rectangularLattice_quadrature f hf a S hS hR hδ hδ1 hmesh hsupport
  rw [hintegral] at he
  have hp : 0 < ∏ i, S i := Finset.prod_pos (fun i _ => hS i)
  have hnorm : (1 / 2 : ℝ) ≤ (∑' k, rectangularWeight f a S k) / ∏ i, S i := by
    have hh := (abs_le.mp he).1
    change -((2 * R + 2) ^ Fintype.card I * L * δ) ≤
      (∑' k, rectangularWeight f a S k) / (∏ i, S i) - 1 at hh
    linarith
  have h := (le_div_iff₀ hp).mp hnorm
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def shiftedSmoothProductMass {I : Type*} [Fintype I]
    (a S : I → ℝ) : ℝ := ∑' x, rectangularWeight (smoothProductProfile I) a S x

theorem shiftedSmoothProductMass_eq_prod {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) :
    shiftedSmoothProductMass a S = ∏ i, shiftedSmoothSampleSum (a i) (S i) :=
  shiftedSmoothProductSamples_sum a S hS

theorem shiftedSmoothProductMass_lower {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ i, 1 / S i ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card I *
      ((Fintype.card I : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2) :
    (∏ i, S i) / 2 ≤ shiftedSmoothProductMass a S := by
  apply rectangular_profile_mass_lower (smoothProductProfile I) (smoothProductProfile_lipschitz I)
    a S hS zero_le_one hδ hδ1 hmesh (smoothProductProfile_zero_outside I)
    (smoothProductProfile_integral I)
  simpa only [NNReal.coe_mul, NNReal.coe_natCast, show 2 * (1 : ℝ) + 2 = 4 by norm_num] using hsmall

noncomputable def shiftedSmoothProductPMF {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S) : PMF (I → ℤ) :=
  realWeightPMF (rectangularWeight (smoothProductProfile I) a S)
    (fun _ => (smoothProductProfile_range I _).1)
    (rectangularWeight_summable _ a S hS (smoothProductProfile_zero_outside I)) hZ

theorem shiftedSmoothProductPMF_toReal {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S) (x : I → ℤ) :
    (shiftedSmoothProductPMF a S hS hZ x).toReal =
      rectangularWeight (smoothProductProfile I) a S x / shiftedSmoothProductMass a S :=
  realWeightPMF_apply _ _ _ _ x

theorem shiftedSmoothProductPMF_toReal_sum {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S) :
    (∑' x, (shiftedSmoothProductPMF a S hS hZ x).toReal) = 1 := by
  simp only [shiftedSmoothProductPMF_toReal, tsum_div_const]
  exact div_self hZ.ne'

theorem shiftedSmoothProductPMF_toReal_zero_off {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (x : I → ℤ) (hx : x ∉ rectangularWeightIndices a S 1) :
    (shiftedSmoothProductPMF a S hS hZ x).toReal = 0 := by
  rw [shiftedSmoothProductPMF_toReal,
    rectangularWeight_zero_off_indices _ a S hS (smoothProductProfile_zero_outside I) x hx,
    zero_div]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerNormalizedJetColumns
noncomputable section
namespace OAI


namespace Erdos3

open scoped BigOperators

theorem real_monomial_eval_div_scale {K : Type*} (e : K →₀ ℕ) (x T : K → ℝ) :
    MvPolynomial.eval (fun k => x k / T k) (MvPolynomial.monomial e (1 : ℝ)) =
      MvPolynomial.eval x (MvPolynomial.monomial e (1 : ℝ)) / monomialScale T e := by
  classical
  simp only [MvPolynomial.eval_monomial, one_mul, monomialScale, Finsupp.prod,
    div_pow, Finset.prod_div_distrib]

theorem integer_monomial_eval_cast {K : Type*} (e : K →₀ ℕ) (x : K → ℤ) :
    (MvPolynomial.eval x (MvPolynomial.monomial e (1 : ℤ)) : ℝ) =
      MvPolynomial.eval (fun k => (x k : ℝ)) (MvPolynomial.monomial e (1 : ℝ)) := by
  classical
  simp only [MvPolynomial.eval_monomial, one_mul, Finsupp.prod, Int.cast_prod, Int.cast_pow]

theorem normalizedIntegerMonomialJetMatrix_eq {α K O J : Type*} [DecidableEq α]
    [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J]
    (e : J → K →₀ ℕ) (vertices : Finset α → K → ℤ) (rows : O → Finset α)
    (T : K → ℝ) {H : ℝ} (hH : H ≠ 0) :
    normalizedIntegerColumns
      (integerJetMatrix (fun j => MvPolynomial.monomial (e j) 1) vertices rows)
      (fun j => H / monomialScale T (e j)) (fun _ => H) =
    realJetMatrix (fun j => MvPolynomial.monomial (e j) 1)
      (fun t k => (vertices t k : ℝ) / T k) rows := by
  ext o j
  rw [normalizedIntegerColumns_entry_div]
  change ((booleanCoefficient (fun t => MvPolynomial.eval (vertices t)
    (MvPolynomial.monomial (e j) (1 : ℤ))) (rows o) : ℤ) : ℝ) *
      (H / monomialScale T (e j)) / H =
    booleanCoefficient (fun t => MvPolynomial.eval (fun k => (vertices t k : ℝ) / T k)
      (MvPolynomial.monomial (e j) (1 : ℝ))) (rows o)
  have hcast := booleanCoefficient_map (Int.castRingHom ℝ)
    (fun t => MvPolynomial.eval (vertices t) (MvPolynomial.monomial (e j) (1 : ℤ))) (rows o)
  change ((booleanCoefficient _ (rows o) : ℤ) : ℝ) =
    booleanCoefficient (fun t => (MvPolynomial.eval (vertices t)
      (MvPolynomial.monomial (e j) (1 : ℤ)) : ℝ)) (rows o) at hcast
  rw [hcast]
  simp only [real_monomial_eval_div_scale, integer_monomial_eval_cast]
  rw [booleanCoefficient_div]
  simp [div_eq_mul_inv, hH, mul_assoc, mul_comm]

theorem realAffineCube_normalized_integer {α K : Type*}
    (root : K → ℤ) (difference : α → K → ℤ) (T : K → ℝ) (t : Finset α) (k : K) :
    realAffineCube (fun k => (root k : ℝ) / T k)
      (fun r k => (difference r k : ℝ) / T k) t k =
        (integerAffineCube root difference t k : ℝ) / T k := by
  simp only [realAffineCube, integerAffineCube, Int.cast_add, Int.cast_sum,
    add_div, Finset.sum_div]

theorem normalizedBoundedIntegerJetMatrix_eq {α K O : Type*}
    [DecidableEq α] [Fintype K] [Fintype O] [DecidableEq O]
    (root : K → ℤ) (difference : Matrix α K ℤ) (h : ℕ) (rows : O → Finset α)
    (T : K → ℝ) {H : ℝ} (hH : H ≠ 0) :
    normalizedIntegerColumns (boundedDegreeIntegerJetMatrix root difference h rows)
      (fun e => H / monomialScale T e.val) (fun _ => H) =
    boundedDegreeRealJetMatrix (fun k => (root k : ℝ) / T k)
      (fun r k => (difference r k : ℝ) / T k) h rows := by
  have hv : (fun t k => (integerAffineCube root difference t k : ℝ) / T k) =
      realAffineCube (fun k => (root k : ℝ) / T k)
        (fun r k => (difference r k : ℝ) / T k) := by
    funext t k
    exact (realAffineCube_normalized_integer root difference T t k).symm
  have he := normalizedIntegerMonomialJetMatrix_eq
    (fun e : BoundedIntegerExponent K h => e.val) (integerAffineCube root difference) rows T hH
  rw [hv] at he
  exact he

end Erdos3


namespace Erdos3

open scoped BigOperators Matrix

theorem normalizedJetColumns_eq_realJetMatrix {Z P K α I N : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [Fintype N]
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ P) (z : Z → ℝ)
    (rows : I → Finset α) (x : P → ℝ) :
    polynomialColumns (fun i n => normalizedJetColumn (e n) input z (rows i)) x =
      matrixSupCLM (realJetMatrix (fun n => MvPolynomial.monomial (e n) 1)
        (normalizedCubeTuple input z x) rows) := by
  unfold polynomialColumns
  congr 1
  funext i n
  simp only [normalizedJetColumn, booleanJetColumnPolynomial_eval, frozenTupleCoordinate_eval,
    realJetMatrix, MvPolynomial.eval_monomial, one_mul, Finsupp.prod, normalizedCubeTuple]

theorem normalizedIntegerJetColumns_eq {Z P K α I N : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ P) (z : Z → ℝ)
    (rows : I → Finset α) (x : P → ℝ) (vertices : Finset α → K → ℤ) (T : K → ℝ)
    (hcoords : ∀ t k, (vertices t k : ℝ) / T k = normalizedCubeTuple input z x t k)
    {H : ℝ} (hH : H ≠ 0) :
    matrixSupCLM (normalizedIntegerColumns
      (integerJetMatrix (fun n => MvPolynomial.monomial (e n) 1) vertices rows)
      (fun n => H / monomialScale T (e n)) (fun _ => H)) =
      polynomialColumns (fun i n => normalizedJetColumn (e n) input z (rows i)) x := by
  rw [normalizedIntegerMonomialJetMatrix_eq e vertices rows T hH]
  simp_rw [hcoords]
  exact (normalizedJetColumns_eq_realJetMatrix e input z rows x).symm

theorem normalizedCubeTuple_eq_integerAffineCube {Z P K α : Type*}
    [Fintype α] [DecidableEq α] (input : K → Option α → Z ⊕ P) (z : Z → ℝ) (x : P → ℝ)
    (root : K → ℤ) (difference : α → K → ℤ) (T : K → ℝ)
    (hroot : ∀ k, Sum.elim z x (input k none) = (root k : ℝ) / T k)
    (hdiff : ∀ i k, Sum.elim z x (input k (some i)) = (difference i k : ℝ) / T k)
    (t : Finset α) (k : K) :
    normalizedCubeTuple input z x t k = (integerAffineCube root difference t k : ℝ) / T k := by
  rw [← realAffineCube_normalized_integer]
  simp only [normalizedCubeTuple, Fintype.sum_option, booleanFeature, one_mul, hroot, hdiff,
    ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, realAffineCube]

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SmoothIntegerImage
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

noncomputable def smoothMatrixImagePMF {O J : Type*} [Fintype J]
    (A : Matrix O J ℤ) (S : J → ℝ) (hS : ∀ j, 0 < S j) : PMF (O → ℤ) :=
  (smoothProductPMF S hS).map (fun z => A *ᵥ z)

noncomputable def smoothIntegerImagePMF {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (S : I → ℝ) (T : J → ℝ)
    (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j) : PMF (I → ℤ) :=
  integerImagePMF A B (smoothSplitProfile J I)
    (fun p => (smoothSplitProfile_range J I p).1) S T hS hT
    (smoothSplitProfile_zero_outside J I) (smoothSplit_mass_pos S T hS hT)

theorem smoothIntegerImagePMF_eq_matrix {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (S : I → ℝ) (T : J → ℝ)
    (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j) :
    smoothIntegerImagePMF A B S T hS hT =
      smoothMatrixImagePMF (Matrix.fromCols A B) (Sum.elim S T) (fun k => Sum.rec hS hT k) := by
  unfold smoothIntegerImagePMF integerImagePMF smoothMatrixImagePMF
  rw [← smoothSplit_inputPMF_join S T hS hT, PMF.map_comp]
  congr 1
  funext p
  simp only [Function.comp_def, Matrix.fromCols_mulVec, Sum.elim_inl, Sum.elim_inr]

theorem smoothMatrixImagePMF_reindex {O I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix O J ℤ) (e : I ≃ J) (S : J → ℝ) (hS : ∀ j, 0 < S j) :
    smoothMatrixImagePMF (A.submatrix id e) (S ∘ e) (fun i => hS (e i)) =
      smoothMatrixImagePMF A S hS := by
  unfold smoothMatrixImagePMF
  rw [← smoothProductPMF_reindex e S hS, PMF.map_comp]
  congr 1
  funext z
  exact Matrix.submatrix_mulVec_equiv A z id e

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ScalarSpatialScaleBounds
noncomputable section
namespace OAI


namespace Erdos3

theorem integerColumnEquiv_range {I J K : Type*} [Fintype J] [Fintype K]
    (A : Matrix I J ℤ) (e : K ≃ J) : (A.submatrix id e).mulVecLin.range = A.mulVecLin.range := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  change Submodule.span ℤ (Set.range (fun k => fun i => A i (e k))) =
    Submodule.span ℤ (Set.range (fun j => fun i => A i j))
  congr 1
  ext v
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨e k, hk⟩
  · rintro ⟨j, hj⟩
    exact ⟨e.symm j, by simpa only [e.apply_symm_apply] using hj⟩

theorem selectedSpatial_full_image {I J : Type*} [Fintype I] [Fintype J]
    (root : J → ℤ) (D : Matrix I J ℤ) (s : I ↪ J) :
    pivotFullImage (selectedSpatialPivot root D s) (selectedSpatialFreeColumns root D s) =
      (rootDifferenceMatrix root D).mulVecLin.range := by
  rw [pivotFullImage_eq_range, selectedSpatial_fromCols]
  exact integerColumnEquiv_range _ _

theorem selectedSpatial_extended_period {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
    (root : J → ℤ) (D : Matrix I J ℤ) (s : I ↪ J) (C : Matrix (Unit ⊕ I) N ℤ)
    {B : ℕ} (hperiod : HasBoundedScalarPeriod D.mulVecLin.range B) :
    HasBoundedScalarPeriod
      (pivotFullImage (selectedSpatialPivot root D s) (Matrix.fromCols (selectedSpatialFreeColumns root D s) C)) B := by
  obtain ⟨a, ha, haB, hp⟩ := rootDifferenceMatrix_bounded_period root D hperiod
  refine ⟨a, ha, haB, ?_⟩
  rw [pivotFullImage_split, selectedSpatial_full_image]
  exact hp.trans le_sup_left

theorem selectedSpatial_extended_index {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
    (root : J → ℤ) (D : Matrix I J ℤ) (s : I ↪ J) (C : Matrix (Unit ⊕ I) N ℤ)
    {B : ℕ} (hperiod : HasBoundedScalarPeriod D.mulVecLin.range B) :
    (pivotFullImage (selectedSpatialPivot root D s)
      (Matrix.fromCols (selectedSpatialFreeColumns root D s) C)).toAddSubgroup.index ≤
        B^(Fintype.card I + 1) := by
  simpa only [Fintype.card_sum, Fintype.card_unit, Nat.add_comm] using
    hasBoundedScalarPeriod_index_le _ B (selectedSpatial_extended_period root D s C hperiod)


theorem goodScalarKernelTuple_spatial_det_ne_zero {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] {L B : ℕ} {κ : ℝ}
    (s : I ↪ J) (x : J → IntegerScalarCubeBox I L) (root : J → ℤ)
    (hκ : 0 < κ) (hx : GoodScalarKernelTuple s κ B x) :
    (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s).det ≠ 0 := by
  rw [selectedSpatialPivot, rootDifferenceMatrix_det]
  intro hz
  have h := hx.1
  rw [normalizedScalarCubeMinor, hz, Int.cast_zero, zero_div, abs_zero] at h
  exact (not_lt_of_ge hκ.le) h

theorem scalarSpatialPivot_normalized {I J : Type*}
    [Fintype I] [DecidableEq I] {L : ℕ} {H : ℝ}
    (s : I ↪ J) (x : J → IntegerScalarCubeBox I L) (root : J → ℤ)
    (hH : H ≠ 0) (hL : 0 < L) :
    normalizedIntegerPivot (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s)
      (spatialPivotScale I H L) (fun _ => H) =
      rootDifferenceMatrix (fun i => (root (s i) : ℝ) / L) (normalizedScalarCubePivot s x) := by
  exact normalized_selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s hH (by exact_mod_cast hL.ne')

theorem scalarSpatialPivot_coeff_bound {I J : Type*} {L : ℕ}
    (s : I ↪ J) (x : J → IntegerScalarCubeBox I L) (root : J → ℤ)
    (hL : 0 < L) (hroot : ∀ j, |root j| ≤ (L : ℤ)) :
    ∀ i j, |(selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s i j : ℤ)| ≤ L := by
  rintro (i | i) (j | j)
  · cases i; cases j
    simpa [selectedSpatialPivot, rootDifferenceMatrix, Matrix.fromBlocks] using
      (show (1 : ℤ) ≤ L by exact_mod_cast hL)
  · exact hroot (s j)
  · change |(0 : ℤ)| ≤ L
    simp
  · change |(x (s j) (some i) : ℤ)| ≤ L
    have hi := Finset.mem_Ico.mp (x (s j) (some i)).property
    exact abs_le.mpr ⟨hi.1, hi.2.le⟩

theorem scalarSpatialPivot_inverse_bound {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {L B : ℕ} {κ H : ℝ}
    (s : I ↪ J) (x : J → IntegerScalarCubeBox I L) (root : J → ℤ)
    (hκ : 0 < κ) (hx : GoodScalarKernelTuple s κ B x) (hH : 0 < H) (hL : 0 < L)
    (hroot : ∀ j, |root j| ≤ (L : ℤ)) :
    ‖(normalizedPivotEquiv (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s)
      (goodScalarKernelTuple_spatial_det_ne_zero s x root hκ hx)
      (spatialPivotScale I H L) (fun _ => H) (spatialPivotScale_pos I hH (by exact_mod_cast hL))
      (fun _ => hH)).symm.toContinuousLinearMap‖ ≤
        (Fintype.card I + 1 : ℝ) * ((Fintype.card I + 1).factorial : ℝ) / κ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hr : ∀ i, |(root (s i) : ℝ) / L| ≤ 1 := by
    intro i
    rw [abs_div, abs_of_pos hL']
    apply (div_le_one hL').mpr
    exact_mod_cast hroot (s i)
  let A := normalizedIntegerPivot (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s)
    (spatialPivotScale I H L) (fun _ => H)
  have ha : ∀ i j, |A i j| ≤ 1 := by
    rw [show A = rootDifferenceMatrix (fun i => (root (s i) : ℝ) / L) (normalizedScalarCubePivot s x) from
      scalarSpatialPivot_normalized s x root hH.ne' hL]
    exact rootDifferenceMatrix_real_bound _ _ le_rfl hr (normalizedScalarCubePivot_entry_bound hL s x)
  have hd : κ ≤ |A.det| := by
    rw [show A = rootDifferenceMatrix (fun i => (root (s i) : ℝ) / L) (normalizedScalarCubePivot s x) from
      scalarSpatialPivot_normalized s x root hH.ne' hL,
      rootDifferenceMatrix_det, normalizedScalarCubePivot_det]
    exact hx.1.le
  have hi := (matrixSupCLM_inverse_norm_le A zero_le_one ha hκ hd).2
  rw [normalizedPivotEquiv_inverse_eq]
  simpa only [A, Fintype.card_sum, Fintype.card_unit, Nat.add_comm, Nat.cast_add, Nat.cast_one,
    one_pow, mul_one, mul_div_assoc] using hi


theorem scalarSpatialFree_scaled_bound {I J : Type*} {L : ℕ} {H : ℝ}
    (s : I ↪ J) (x : J → IntegerScalarCubeBox I L) (root : J → ℤ)
    (hL : 0 < L) (hH : 0 < H) (hroot : ∀ j, |root j| ≤ (L : ℤ)) :
    ∀ i j, |(selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s i j : ℝ)| *
      (H / L) ≤ H := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  intro i j
  have hc : |(selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s i j : ℝ)| ≤ L := by
    cases i with
    | inl i => exact_mod_cast hroot j.val
    | inr i =>
      have hi := Finset.mem_Ico.mp (x j.val (some i)).property
      have hb := abs_le.mpr ⟨hi.1, hi.2.le⟩
      exact_mod_cast hb
  have h := mul_le_mul_of_nonneg_right hc (div_nonneg hH.le hL'.le)
  simpa only [mul_div_cancel₀ _ hL'.ne'] using h

theorem scalarSpatial_free_norm_bound {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    {L : ℕ} {H ξ : ℝ} (s : I ↪ J) (x : J → IntegerScalarCubeBox I L) (root : J → ℤ)
    (C : Matrix (Unit ⊕ I) N ℤ) (Q : N → ℝ)
    (hL : 0 < L) (hH : 0 < H) (hξ : ξ ≤ 1) (hQ : ∀ j, 0 ≤ Q j)
    (hroot : ∀ j, |root j| ≤ (L : ℤ)) (hC : ∀ i j, |(C i j : ℝ)| * Q j ≤ ξ * H) :
    ‖matrixSupCLM (normalizedIntegerColumns
      (Matrix.fromCols (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s) C)
      (Sum.elim (fun _ : UnselectedColumn s => H / L) Q) (fun _ => H))‖ ≤
        Fintype.card (UnselectedColumn s ⊕ N) := by
  have hscale : ∀ j, 0 ≤ Sum.elim (fun _ : UnselectedColumn s => H / L) Q j := by
    intro j
    cases j with
    | inl j => exact div_nonneg hH.le (Nat.cast_nonneg _)
    | inr j => exact hQ j
  have hcolumns : ∀ i j,
      |((Matrix.fromCols (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s) C) i j : ℝ)| *
        Sum.elim (fun _ : UnselectedColumn s => H / L) Q j ≤ 1 * H := by
    intro i j
    cases j with
    | inl j =>
      change |(selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s i j : ℝ)| * (H / L) ≤ 1 * H
      simpa only [one_mul] using scalarSpatialFree_scaled_bound s x root hL hH hroot i j
    | inr j => exact (hC i j).trans (mul_le_mul_of_nonneg_right hξ hH.le)
  simpa only [mul_one] using normalizedIntegerColumns_norm_bound _ _ hH zero_le_one hscale hcolumns


theorem scalarSpatialPivot_det_bound {I J : Type*} [Fintype I] [DecidableEq I] {L : ℕ}
    (s : I ↪ J) (x : J → IntegerScalarCubeBox I L) (root : J → ℤ) :
    (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s).det.natAbs ≤
      (Fintype.card I).factorial * L^Fintype.card I := by
  rw [selectedSpatialPivot, rootDifferenceMatrix_det]
  apply integerColumnMinor_det_bound (scalarCubeDifferenceMatrix x) s L
  intro i j
  have hi := Finset.mem_Ico.mp (x j (some i)).property
  have hb := abs_le.mpr ⟨hi.1, hi.2.le⟩
  have hn : (((x j (some i) : ℤ).natAbs : ℕ) : ℤ) ≤ L := by
    simpa only [Int.natCast_natAbs] using hb
  exact_mod_cast hn

theorem spatialPivotScale_lower (I : Type*) {H ρ : ℝ} {L : ℕ}
    (hH : 0 ≤ H) (hL : 0 < L) (hρ : ρ ≤ H / L) :
    ∀ i, ρ ≤ spatialPivotScale I H L i := by
  intro i
  cases i with
  | inl i =>
    exact hρ.trans (div_le_self hH (by exact_mod_cast hL))
  | inr i => exact hρ

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ScalarCubeProductSupport
noncomputable section
namespace OAI


namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def principalTupleFlatten {D : Type*} [Fintype D]
    (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ) (α : Type*) [Fintype α] :
    (PrincipalTupleIndex B h → Option α → ℝ) ≃L[ℝ] (JointBlockParameter B h α → ℝ) where
  toLinearEquiv :=
    { toFun := fun x z => x ⟨z.1, z.2.1, z.2.2.1⟩ z.2.2.2
      invFun := fun a j r => a ⟨j.1, j.2.1, j.2.2, r⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem principalTupleFlatten_apply {D : Type*} [Fintype D]
    (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ) (α : Type*) [Fintype α]
    (x : PrincipalTupleIndex B h → Option α → ℝ) (z : JointBlockParameter B h α) :
    principalTupleFlatten B h α x z = x ⟨z.1, z.2.1, z.2.2.1⟩ z.2.2.2 := rfl

theorem principalTupleFlatten_norm_apply_le {D : Type*} [Fintype D]
    (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ) (α : Type*) [Fintype α]
    (x : PrincipalTupleIndex B h → Option α → ℝ) : ‖principalTupleFlatten B h α x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro z
  exact (norm_le_pi_norm (x ⟨z.1, z.2.1, z.2.2.1⟩) z.2.2.2).trans
    (norm_le_pi_norm x ⟨z.1, z.2.1, z.2.2.1⟩)

theorem principalTupleFlatten_lipschitz {D : Type*} [Fintype D]
    (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ) (α : Type*) [Fintype α] :
    LipschitzWith 1 (principalTupleFlatten B h α) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact principalTupleFlatten_norm_apply_le B h α (x-y)

theorem jointBooleanSource_eq_principalTuple_map {D α : Type*} [Fintype D] [Fintype α]
    [DecidableEq α] (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ) :
    jointBooleanSource (B := B) (α := α) h =
      (scalarCubeProductMeasure (PrincipalTupleIndex B h) α).map (principalTupleFlatten B h α) := by
  let F : (∀ d, (B d × Fin (h d)) → Option α → ℝ) → (PrincipalTupleIndex B h → Option α → ℝ) :=
    fun x j => x j.1 j.2
  have hF : Measurable F :=
    Measurable.of_eval (fun j => (measurable_pi_apply j.2).comp (measurable_pi_apply j.1))
  have ht : (Measure.pi (fun d => scalarCubeProductMeasure (B d × Fin (h d)) α)).map F =
      scalarCubeProductMeasure (PrincipalTupleIndex B h) α :=
    sigmaProductMeasure_flatten (fun _ => scalarCubeMeasure α)
  have hblock : Measurable (fun (x : ∀ d, (B d × Fin (h d)) → Option α → ℝ) d =>
      blockCubeFlatten (B d) (Fin (h d)) α (x d)) :=
    Measurable.of_eval (fun d => (blockCubeFlatten (B d) (Fin (h d)) α).continuous.measurable.comp
      (measurable_pi_apply d))
  rw [jointBooleanSource, sigmaAxisMeasure]
  simp_rw [blockCubeMeasure]
  rw [← Measure.pi_map_pi (fun d => (blockCubeFlatten (B d) (Fin (h d)) α).continuous.measurable.aemeasurable)]
  rw [Measure.map_map (sigmaAxisCoordinates (fun d => BlockParameter (B d) (Fin (h d)) α)).symm.continuous.measurable
    hblock]
  rw [← ht, Measure.map_map (principalTupleFlatten B h α).continuous.measurable hF]
  rfl

theorem jointBooleanSource_principalTuple_integral {D α : Type*} [Fintype D] [Fintype α]
    [DecidableEq α] (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ)
    (φ : (JointBlockParameter B h α → ℝ) → ℝ) :
    (∫ x, φ x ∂jointBooleanSource h) =
      ∫ x, φ (principalTupleFlatten B h α x) ∂scalarCubeProductMeasure (PrincipalTupleIndex B h) α := by
  rw [jointBooleanSource_eq_principalTuple_map]
  exact (principalTupleFlatten B h α).toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map φ

end Erdos3


namespace Erdos3

open MeasureTheory

theorem integerScalarCubeBox_normalized_norm_le {I : Type*} [Fintype I] {L : ℕ}
    (hL : 0 < L) (z : IntegerScalarCubeBox I L) : ‖fun i => (z i : ℝ) / L‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hz := Finset.mem_Ico.mp (z i).property
  have hbound : |(z i : ℝ)| ≤ L := abs_le.mpr
    ⟨by exact_mod_cast hz.1, by exact_mod_cast hz.2.le⟩
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by exact_mod_cast hL : (0 : ℝ) < L)]
  exact (div_le_one (by exact_mod_cast hL)).mpr hbound

theorem integerScalarCubeTuple_normalized_norm_le {J I : Type*} [Fintype J] [Fintype I]
    {L : J → ℕ} (hL : ∀ j, 0 < L j) (z : ∀ j, IntegerScalarCubeBox I (L j)) :
    ‖fun j i => (z j i : ℝ) / L j‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  exact integerScalarCubeBox_normalized_norm_le (hL j) (z j)

theorem scalarCubeProductMeasure_ae_closedBall (J I : Type*) [Fintype J] [Fintype I]
    [DecidableEq I] : ∀ᵐ x ∂scalarCubeProductMeasure J I, x ∈ Metric.closedBall 0 1 := by
  filter_upwards [scalarCubeProductMeasure_ae_domain J I] with x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  exact (scalarCubeDomain_coordinate_abs_lt_one (hx j (Set.mem_univ _)) i).le

theorem principalTuple_normalized_norm_le {D α : Type*} [Fintype D] [Fintype α]
    (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ) {L : PrincipalTupleIndex B h → ℕ}
    (hL : ∀ j, 0 < L j) (z : ∀ j, IntegerScalarCubeBox α (L j)) :
    ‖fun s : JointBlockParameter B h α =>
      (z ⟨s.1, s.2.1, s.2.2.1⟩ s.2.2.2 : ℝ) / L ⟨s.1, s.2.1, s.2.2.1⟩‖ ≤ 1 :=
  (principalTupleFlatten_norm_apply_le B h α (fun j i => (z j i : ℝ) / L j)).trans
    (integerScalarCubeTuple_normalized_norm_le hL z)

theorem jointBooleanSource_ae_closedBall {D α : Type*} [Fintype D] [Fintype α]
    [DecidableEq α] (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ) :
    ∀ᵐ x ∂jointBooleanSource (B := B) (α := α) h, x ∈ Metric.closedBall 0 1 := by
  rw [jointBooleanSource_eq_principalTuple_map]
  apply (principalTupleFlatten B h α).toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff.mpr
  filter_upwards [scalarCubeProductMeasure_ae_closedBall (PrincipalTupleIndex B h) α] with x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  exact (principalTupleFlatten_norm_apply_le B h α x).trans hx

end Erdos3

end OAI
end

