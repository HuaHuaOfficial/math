import Conjectures.Erdos.ProgressionsPort.G0047
import Conjectures.Erdos.ProgressionsPort.G0075
import Conjectures.Erdos.ProgressionsPort.G0076
import Conjectures.Erdos.ProgressionsPort.G0077

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.CommonRefilteredMappedOrbitFactors
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem exists_weighted_common_positive_nat {Ω : Type*} [Fintype Ω]
    (outer : FiniteProbabilityWeights Ω) (S : Finset Ω) (hS : 0 < outer.mass S)
    (n : Ω → ℕ) {p : ℝ} (hn : ∀ a ∈ S, 0 < n a ∧ (n a : ℝ) ≤ Real.exp p) :
    ∃ a₀ ∈ S, ∃ T : Finset Ω, T ⊆ S ∧ a₀ ∈ T ∧ (∀ a ∈ T, n a = n a₀) ∧
      Real.exp (-p) * outer.mass S ≤ outer.mass T := by
  let A := Finset.Icc 1 ⌊Real.exp p⌋₊
  have hA : ((A : Set ℕ).ncard : ℝ) ≤ Real.exp p := by
    simpa only [A, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel] using
      (Nat.floor_le (Real.exp_nonneg p))
  obtain ⟨k, _, T, hTS, hT, hk, hlarge⟩ := exists_weighted_exponential_constant_fiber
    outer S hS n (A : Set ℕ) A.finite_toSet
    (fun a ha => Finset.mem_Icc.mpr ⟨(hn a ha).1, Nat.le_floor (hn a ha).2⟩) hA
  obtain ⟨a₀, ha₀⟩ := hT
  exact ⟨a₀, hTS ha₀, T, hTS, ha₀,
    fun a ha => (hk a ha).trans (hk a₀ ha₀).symm, hlarge⟩

theorem exists_weighted_common_fast_subalgebra
    {Ω ι L : Type*} [Fintype Ω] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
    (e : Basis ι ℚ L) (outer : FiniteProbabilityWeights Ω)
    (S : Finset Ω) (hS : 0 < outer.mass S)
    (K : Ω → LieSubalgebra ℚ L) (m : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hK : ∀ a ∈ S, ∃ v : Fin m → L,
      Submodule.span ℚ (Set.range v) = (K a).toSubmodule ∧
        ∀ i j, rationalLogHeight (e.repr (v i) j) ≤ p) :
    ∃ a₀ ∈ S, ∃ T : Finset Ω, T ⊆ S ∧ a₀ ∈ T ∧ (∀ a ∈ T, K a = K a₀) ∧
      Real.exp (-((p + 2) ^ 5)) * outer.mass S ≤ outer.mass T := by
  have hmem : ∀ a ∈ S, K a ∈ heightBoundedLieSubalgebras e m ⌈Real.exp p⌉₊ := by
    intro a ha
    obtain ⟨v, hv, hh⟩ := hK a ha
    exact (mem_heightBoundedSubspaces e m ⌈Real.exp p⌉₊ (K a).toSubmodule).mpr
      ⟨v, hv, fun i j => rationalHeightLE_ceil_exp (hh i j)⟩
  have hcount : ((heightBoundedLieSubalgebras e m ⌈Real.exp p⌉₊).ncard : ℝ) ≤
      Real.exp ((p + 2) ^ 5) :=
    (heightBoundedLieSubalgebras_ncard_exp_bound e m hp).trans
      (Real.exp_le_exp.mpr (common_subalgebra_cost_le_budget m (Fintype.card ι)
        hp hm hd hp le_rfl))
  obtain ⟨U, _, T, hTS, hT, hU, hlarge⟩ := exists_weighted_exponential_constant_fiber
    outer S hS K (heightBoundedLieSubalgebras e m ⌈Real.exp p⌉₊)
    (finite_card_heightBoundedLieSubalgebras e m ⌈Real.exp p⌉₊).1 hmem hcount
  obtain ⟨a₀, ha₀⟩ := hT
  exact ⟨a₀, hTS ha₀, T, hTS, ha₀,
    fun a ha => (hU a ha).trans (hU a₀ ha₀).symm, hlarge⟩

theorem exists_weighted_common_fast_subalgebra_and_denominator
    {Ω ι L : Type*} [Fintype Ω] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
    (e : Basis ι ℚ L) (outer : FiniteProbabilityWeights Ω)
    (S : Finset Ω) (hS : 0 < outer.mass S)
    (K : Ω → LieSubalgebra ℚ L) (n : Ω → ℕ) (m : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hK : ∀ a ∈ S, ∃ v : Fin m → L,
      Submodule.span ℚ (Set.range v) = (K a).toSubmodule ∧
        ∀ i j, rationalLogHeight (e.repr (v i) j) ≤ p)
    (hn : ∀ a ∈ S, 0 < n a ∧ (n a : ℝ) ≤ Real.exp p) :
    ∃ a₀ ∈ S, ∃ T : Finset Ω, T ⊆ S ∧ a₀ ∈ T ∧
      (∀ a ∈ T, K a = K a₀ ∧ n a = n a₀) ∧
      Real.exp (-((p + 2) ^ 5 + p)) * outer.mass S ≤ outer.mass T := by
  obtain ⟨b, _, U, hUS, hbU, hKsame, hUlarge⟩ :=
    exists_weighted_common_fast_subalgebra e outer S hS K m hp hm hd hK
  have hUpos : 0 < outer.mass U := (mul_pos (Real.exp_pos _) hS).trans_le hUlarge
  obtain ⟨a₀, haU, T, hTU, haT, hnsame, hTlarge⟩ :=
    exists_weighted_common_positive_nat outer U hUpos n (fun a ha => hn a (hUS ha))
  refine ⟨a₀, hUS haU, T, hTU.trans hUS, haT, ?_, ?_⟩
  · intro a ha
    exact ⟨(hKsame a (hTU ha)).trans (hKsame a₀ haU).symm, hnsame a ha⟩
  · calc
      Real.exp (-((p + 2) ^ 5 + p)) * outer.mass S =
          Real.exp (-p) * (Real.exp (-((p + 2) ^ 5)) * outer.mass S) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-p) * outer.mass U :=
        mul_le_mul_of_nonneg_left hUlarge (Real.exp_pos _).le
      _ ≤ outer.mass T := hTlarge

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct

variable {ι J σ : Type*} [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) (a : ι)

def HasFixedProductOrbitFactors
    (g : ∀ i, (D i).filtration.realification.PolynomialOrbit (fun _ : σ => 1))
    (eta : J → L a →ₗ[ℚ] ℚ) (side : σ → ℝ) (p : ℝ) (m : ℕ)
    (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded) : Prop :=
  ∃ freq : J → ∀ i, L i →ₗ[ℚ] ℚ,
    (∀ j, freq j a = eta j) ∧
    (∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W s →
      realifyFunctional (piFrequency (freq j)) x = 0) ∧
    ∃ (κ : (pi D).RealGroup)
      (slow middle rat : ((pi D).filtration.realification.adaptedPolynomialFiltration
        (fun _ : σ => 1)).Group),
      κ ∈ (pi D).realLattice ∧
      slow * middle * rat * (pi D).filtration.realification.adaptedConstantGroupHom
        (fun _ : σ => 1) κ =
          ⟨⟨(piRealOrbit (fun i => (D i).filtration) g).log,
            (piRealOrbit (fun i => (D i).filtration) g).property⟩⟩ ∧
      (pi D).filtration.PolynomialSlowBound (pi D).basis (fun _ : σ => 1)
        side (Real.exp p) slow ∧
      (pi D).filtration.PolynomialRationalGrid (pi D).basis (fun _ : σ => 1) m rat ∧
      coefficients (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i, L i))) 0 = 0 ∧
      coefficients (rat.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i, L i))) 0 = 0 ∧
      (∀ α, coefficients (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i, L i))) α ∈
        (pi D).filtration.realGradedRefiltrationLayer W (Finsupp.weight (fun _ => 1) α)) ∧
      (∀ t : σ → ℝ, eval₂ t (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i, L i))) ∈
        realificationLieSubalgebra ((pi D).filtration.gradedRefiltrationSubalgebra W))

theorem HasFixedProductOrbitFactors.mono
    {g : ∀ i, (D i).filtration.realification.PolynomialOrbit (fun _ : σ => 1)}
    {eta : J → L a →ₗ[ℚ] ℚ} {side : σ → ℝ} {p q : ℝ} {m : ℕ}
    {W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded}
    (h : HasFixedProductOrbitFactors D a g eta side p m W)
    (hpq : p ≤ q) (hside : ∀ i, 0 < side i) :
    HasFixedProductOrbitFactors D a g eta side q m W := by
  obtain ⟨freq, hf, hv, κ, slow, middle, rat, hκ, heq, hs, hr, hm0, hr0, hc, ht⟩ := h
  exact ⟨freq, hf, hv, κ, slow, middle, rat, hκ, heq,
    (pi D).filtration.polynomialSlowBound_mono (pi D).basis (fun _ => 1) side hside
      (Real.exp_le_exp.mpr hpq) slow hs, hr, hm0, hr0, hc, ht⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration
open scoped TensorProduct

variable {G ι J σ : Type*} [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) (a : ι)

theorem exists_common_product_orbit_factors
    (weight : ∀ i, Fin (d i) → ℕ)
    (hFlayers : ∀ i j, (D i).filtration.layer j =
      Submodule.span ℚ ((D i).basis '' {k | j ≤ weight i k}))
    (H : Finset G) (hH : H.Nonempty)
    (g : G → ∀ i, (D i).filtration.realification.PolynomialOrbit (fun _ : σ => 1))
    (eta : G → J → L a →ₗ[ℚ] ℚ) (side : σ → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (Fintype.card (Σ i, Fin (d i)) : ℝ) ≤ p)
    (hdata : ∀ h ∈ H,
      ∃ (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
        (v : Fin (Fintype.card (Σ i, Fin (d i))) → (pi D).filtration.AssociatedGraded) (m : ℕ),
        Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        BasisGradedSubmodule ((pi D).filtration.associatedGradedBasis (pi D).basis
          (productBasisWeight weight) (pi_layer_span D weight hFlayers))
          (productBasisWeight weight) W.toSubmodule ∧
        (∀ i j, rationalLogHeight
          (((pi D).filtration.associatedGradedBasis (pi D).basis
            (productBasisWeight weight) (pi_layer_span D weight hFlayers)).repr (v i) j) ≤ p) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp p ∧
        HasFixedProductOrbitFactors D a (g h) (eta h) side p m W) :
    ∃ (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
      (v : Fin (Fintype.card (Σ i, Fin (d i))) → (pi D).filtration.AssociatedGraded)
      (m : ℕ) (H' : Finset G),
      H' ⊆ H ∧ H'.Nonempty ∧
      Real.exp (-((p + 2) ^ 5 + p)) * H.card ≤ (H'.card : ℝ) ∧
      Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
      BasisGradedSubmodule ((pi D).filtration.associatedGradedBasis (pi D).basis
        (productBasisWeight weight) (pi_layer_span D weight hFlayers))
        (productBasisWeight weight) W.toSubmodule ∧
      (∀ i j, rationalLogHeight
        (((pi D).filtration.associatedGradedBasis (pi D).basis
          (productBasisWeight weight) (pi_layer_span D weight hFlayers)).repr (v i) j) ≤ p) ∧
      0 < m ∧ (m : ℝ) ≤ Real.exp p ∧
      ∀ h ∈ H', HasFixedProductOrbitFactors D a (g h) (eta h) side p m W := by
  classical
  obtain ⟨h₀, hh₀⟩ := hH
  let pick (h : G) := if h ∈ H then h else h₀
  have hpick (h) : pick h ∈ H := by
    dsimp only [pick]
    split_ifs with hh
    · exact hh
    · exact hh₀
  choose W v m hv hW hheight hm hmp hfactor using fun h => hdata (pick h) (hpick h)
  let e := (pi D).filtration.associatedGradedBasis (pi D).basis
    (productBasisWeight weight) (pi_layer_span D weight hFlayers)
  obtain ⟨h₁, _, H', hsub, hh₁, hsame, hlarge⟩ :=
    exists_common_fast_subalgebra_and_denominator e H ⟨h₀, hh₀⟩ W m
      (Fintype.card (Σ i, Fin (d i))) hp hd (by simpa only [Fintype.card_fin] using hd)
      (fun h _ => ⟨v h, hv h, hheight h⟩) (fun h _ => ⟨hm h, hmp h⟩)
  refine ⟨W h₁, v h₁, m h₁, H', hsub, ⟨h₁, hh₁⟩, hlarge,
    hv h₁, hW h₁, hheight h₁, hm h₁, hmp h₁, ?_⟩
  intro h hh
  have hpickh : pick h = h := ite_eq_left (hsub hh)
  simpa only [hpickh, (hsame h hh).1, (hsame h hh).2] using hfactor h

theorem exists_common_product_frequency_family
    (H : Finset G)
    (g : G → ∀ i, (D i).filtration.realification.PolynomialOrbit (fun _ : σ => 1))
    (eta : G → J → L a →ₗ[ℚ] ℚ) (side : σ → ℝ) (p : ℝ) (m : ℕ)
    (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
    (hdata : ∀ h ∈ H, HasFixedProductOrbitFactors D a (g h) (eta h) side p m W)
    (S : G → (D a).Space → ℂ)
    (hinvariant : ∀ h ∈ H, ∀ z, z ∈ (D a).filtration.realification.subgroup s →
      (∀ j, realifyFunctional (eta h j) z.coord = 0) → ∀ x, S h (z • x) = S h x) :
    ∃ freq : ({h // h ∈ H} × J) → ∀ i, L i →ₗ[ℚ] ℚ,
      (∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W s →
        realifyFunctional (piFrequency (freq j)) x = 0) ∧
      (∀ h ∈ H, ∀ z, z ∈ (D a).filtration.realification.subgroup s →
        (∀ j, realifyFunctional (freq j a) z.coord = 0) → ∀ x, S h (z • x) = S h x) := by
  classical
  let freq₀ := fun h : {h // h ∈ H} => Classical.choose (hdata h.val h.property)
  have hfreq₀ (h : {h // h ∈ H}) := Classical.choose_spec (hdata h.val h.property)
  refine ⟨fun j => freq₀ j.1 j.2, ?_, ?_⟩
  · intro j x hx
    exact (hfreq₀ j.1).2.1 j.2 x hx
  · intro h hh z hz hf x
    apply hinvariant h hh z hz _ x
    intro j
    have hj := hf (⟨h, hh⟩, j)
    change realifyFunctional (freq₀ ⟨h, hh⟩ j a) z.coord = 0 at hj
    have hident : freq₀ ⟨h, hh⟩ j a = eta h j := (hfreq₀ ⟨h, hh⟩).1 j
    rwa [hident] at hj

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration
open scoped TensorProduct

variable {G ι J σ : Type*} [Fintype G] [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) (a : ι)

theorem exists_weighted_common_product_orbit_factors
    (weight : ∀ i, Fin (d i) → ℕ)
    (hFlayers : ∀ i j, (D i).filtration.layer j =
      Submodule.span ℚ ((D i).basis '' {k | j ≤ weight i k}))
    (outer : FiniteProbabilityWeights G) (H : Finset G) (hH : 0 < outer.mass H)
    (g : G → ∀ i, (D i).filtration.realification.PolynomialOrbit (fun _ : σ => 1))
    (eta : G → J → L a →ₗ[ℚ] ℚ) (side : σ → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (Fintype.card (Σ i, Fin (d i)) : ℝ) ≤ p)
    (hdata : ∀ h ∈ H,
      ∃ (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
        (v : Fin (Fintype.card (Σ i, Fin (d i))) → (pi D).filtration.AssociatedGraded) (m : ℕ),
        Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        BasisGradedSubmodule ((pi D).filtration.associatedGradedBasis (pi D).basis
          (productBasisWeight weight) (pi_layer_span D weight hFlayers))
          (productBasisWeight weight) W.toSubmodule ∧
        (∀ i j, rationalLogHeight
          (((pi D).filtration.associatedGradedBasis (pi D).basis
            (productBasisWeight weight) (pi_layer_span D weight hFlayers)).repr (v i) j) ≤ p) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp p ∧
        HasFixedProductOrbitFactors D a (g h) (eta h) side p m W) :
    ∃ (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
      (v : Fin (Fintype.card (Σ i, Fin (d i))) → (pi D).filtration.AssociatedGraded)
      (m : ℕ) (H' : Finset G),
      H' ⊆ H ∧ 0 < outer.mass H' ∧
      Real.exp (-((p + 2) ^ 5 + p)) * outer.mass H ≤ outer.mass H' ∧
      Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
      BasisGradedSubmodule ((pi D).filtration.associatedGradedBasis (pi D).basis
        (productBasisWeight weight) (pi_layer_span D weight hFlayers))
        (productBasisWeight weight) W.toSubmodule ∧
      (∀ i j, rationalLogHeight
        (((pi D).filtration.associatedGradedBasis (pi D).basis
          (productBasisWeight weight) (pi_layer_span D weight hFlayers)).repr (v i) j) ≤ p) ∧
      0 < m ∧ (m : ℝ) ≤ Real.exp p ∧
      ∀ h ∈ H', HasFixedProductOrbitFactors D a (g h) (eta h) side p m W := by
  classical
  have hHne : H.Nonempty := by
    by_contra hn
    have he : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty, lt_self_iff_false] at hH
  obtain ⟨h₀, hh₀⟩ := hHne
  let pick (h : G) := if h ∈ H then h else h₀
  have hpick (h) : pick h ∈ H := by
    dsimp only [pick]
    split_ifs with hh
    · exact hh
    · exact hh₀
  choose W v m hv hW hheight hm hmp hfactor using fun h => hdata (pick h) (hpick h)
  let e := (pi D).filtration.associatedGradedBasis (pi D).basis
    (productBasisWeight weight) (pi_layer_span D weight hFlayers)
  obtain ⟨h₁, _, H', hsub, hh₁, hsame, hlarge⟩ :=
    exists_weighted_common_fast_subalgebra_and_denominator e outer H hH W m
      (Fintype.card (Σ i, Fin (d i))) hp hd (by simpa only [Fintype.card_fin] using hd)
      (fun h _ => ⟨v h, hv h, hheight h⟩) (fun h _ => ⟨hm h, hmp h⟩)
  refine ⟨W h₁, v h₁, m h₁, H', hsub,
    (mul_pos (Real.exp_pos _) hH).trans_le hlarge, hlarge,
    hv h₁, hW h₁, hheight h₁, hm h₁, hmp h₁, ?_⟩
  intro h hh
  have hpickh : pick h = h := ite_eq_left (hsub hh)
  simpa only [hpickh, (hsame h hh).1, (hsame h hh).2] using hfactor h

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι J Ω L : Type*} [Fintype σ] [Fintype ι] [Fintype J] [Fintype Ω]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

def HasCommonRefilteredOrbitFactors
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
    (side : σ → ℝ) (q : ℝ) (m : ℕ)
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group) : Prop :=
  ∃ e middle r : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
    e * middle * r = g ∧
    (∀ t : σ → ℝ, eval₂ t (F.realGradedSymbolPolynomial b w hF (fun _ => 1)
      (F.realPolynomialSymbolHom b w hF (fun _ => 1) middle).coord) ∈
        realificationLieSubalgebra W) ∧
    F.PolynomialSlowBound b (fun _ => 1) side (Real.exp q) e ∧
    F.PolynomialRationalGrid b (fun _ => 1) m r ∧
    coefficients (e.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
    coefficients (r.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
    coefficients (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 =
      coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0

theorem exists_weighted_common_refiltered_orbit_factors (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι J Ω L : Type*} [Fintype σ] [Fintype ι] [Fintype J] [Fintype Ω]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
      (eta : J → L →ₗ[ℚ] ℚ) {p : ℝ}, 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (∀ i j k, rationalLogHeight (b.repr ⁅b i, b j⁆ k) ≤ p) →
      ∀ side : σ → ℝ, (∀ i, Real.exp ((p + 2) ^ C) ≤ side i) →
      ∀ (outer : FiniteProbabilityWeights Ω) (H : Finset Ω), 0 < outer.mass H →
      ∀ g : Ω → (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      (∀ a ∈ H, ∀ j, F.ControlledSymbolFactorization b w hF (eta j) side
        (F.realPolynomialSymbolHom b w hF (fun _ => 1) (g a)) p) →
      let q := (p + 2) ^ C + (((p + 2) ^ 2 + 2) ^ 63 + 1) + p + 1
      ∃ (W : LieSubalgebra ℚ F.AssociatedGraded)
        (v : Fin (Fintype.card ι) → F.AssociatedGraded) (m : ℕ) (H' : Finset Ω),
        H' ⊆ H ∧ 0 < outer.mass H' ∧
        Real.exp (-((q + 2) ^ 5 + q)) * outer.mass H ≤ outer.mass H' ∧
        Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        BasisGradedSubmodule (F.associatedGradedBasis b w hF) w W.toSubmodule ∧
        (∀ i k, rationalLogHeight ((F.associatedGradedBasis b w hF).repr (v i) k) ≤ q) ∧
        (∀ j x, x ∈ F.realGradedRefiltrationLayer W s → realifyFunctional (eta j) x = 0) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp q ∧
        ∀ a ∈ H', F.HasCommonRefilteredOrbitFactors b w hF side q m W (g a) := by
  obtain ⟨C, hC, hcommon⟩ := exists_common_refiltered_factorization s
  refine ⟨C, hC, ?_⟩
  intro σ ι J Ω L _ _ _ _ _ _ F b w hF eta p hp hι hσ hJ hstructure
    side hside outer H hH g hfactor
  classical
  let q := (p + 2) ^ C + (((p + 2) ^ 2 + 2) ^ 63 + 1) + p + 1
  have hpC : 0 ≤ (p + 2) ^ C := by positivity
  have hpheight : 0 ≤ ((p + 2) ^ 2 + 2) ^ 63 := by positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hq : 0 ≤ q := hp.trans hpq
  have hcq : (p + 2) ^ C ≤ q := by dsimp [q]; linarith
  have hvq : ((p + 2) ^ 2 + 2) ^ 63 + 1 ≤ q := by dsimp [q]; linarith
  have hsidepos (i) : 0 < side i := (Real.exp_pos _).trans_le (hside i)
  have hHne : H.Nonempty := by
    by_contra hn
    have he : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty, lt_self_iff_false] at hH
  obtain ⟨a₀, ha₀⟩ := hHne
  let pick (a : Ω) := if a ∈ H then a else a₀
  have hpick (a) : pick a ∈ H := by
    dsimp only [pick]
    split_ifs with ha
    · exact ha
    · exact ha₀
  choose W v m e middle r hv hW hheight hfreq hm hmp hprod hmid he hr he0 hr0 hmiddle0 hanchor
    using fun a => hcommon F b w hF eta p hp hι hσ hJ hstructure side hside
      (g (pick a)) (hfactor (pick a) (hpick a))
  obtain ⟨a₁, _, H', hsub, _, hsame, hmass⟩ :=
    exists_weighted_common_fast_subalgebra_and_denominator
      (F.associatedGradedBasis b w hF) outer H hH W m (Fintype.card ι) hq
      (hι.trans hpq) (hι.trans hpq)
      (fun a _ => ⟨v a, hv a, fun i k => (hheight a i k).trans hvq⟩)
      (fun a _ => ⟨hm a, (hmp a).trans (Real.exp_le_exp.mpr hcq)⟩)
  refine ⟨W a₁, v a₁, m a₁, H', hsub,
    (mul_pos (Real.exp_pos _) hH).trans_le hmass, hmass, hv a₁, hW a₁,
    fun i k => (hheight a₁ i k).trans hvq, hfreq a₁, hm a₁,
    (hmp a₁).trans (Real.exp_le_exp.mpr hcq), ?_⟩
  intro a ha
  have hpa : pick a = a := ite_eq_left (hsub ha)
  have hout : F.HasCommonRefilteredOrbitFactors b w hF side q (m a) (W a) (g (pick a)) := by
    refine ⟨e a, middle a, r a, hprod a, hmid a, ?_, hr a, he0 a, hr0 a, hmiddle0 a⟩
    exact F.polynomialSlowBound_mono b (fun _ => 1) side hsidepos
      (Real.exp_le_exp.mpr hcq) (e a) (he a)
  simpa only [hpa, (hsame a ha).1, (hsame a ha).2] using hout

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem PolynomialSlowBound.to_symbol (w : σ → ℕ) (T : σ → ℝ) (M : ℝ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialSlowBound b w T M g) :
    F.SymbolSlowBound b ω hF w T M (F.realPolynomialSymbolHom b ω hF w g) := by
  intro z
  change |((F.polynomialSymbolBasis b ω hF w).baseChange ℝ).repr
    (F.realSymbolOfPolynomial b ω hF w g.coord) z| ≤ _
  rw [F.realSymbolOfPolynomial_coordinate]
  exact hg z.val.1 z.val.2

theorem PolynomialRationalGrid.to_symbol (w : σ → ℕ) (l : ℕ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialRationalGrid b w l g) :
    F.SymbolRationalGrid b ω hF w l (F.realPolynomialSymbolHom b ω hF w g) := by
  obtain ⟨a, ha⟩ := hg
  refine ⟨fun z => a z.val, ?_⟩
  funext z
  change (a z.val : ℝ) = (l : ℝ) *
    ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ).repr
      (F.realSymbolOfPolynomial b ω hF w g.coord) z
  rw [F.realSymbolOfPolynomial_coordinate]
  exact congrFun ha z.val

theorem HasCommonRefilteredOrbitFactors.symbolFactors [Fintype σ] [Fintype ι]
    (T : σ → ℝ) (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ F.AssociatedGraded)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (h : F.HasCommonRefilteredOrbitFactors b ω hF T q l W g) :
    ∃ El Pl Rl : F.RealPolynomialSymbolGroup (fun _ : σ => 1),
      El * Pl * Rl = F.realPolynomialSymbolHom b ω hF (fun _ => 1) g ∧
      Pl.coord ∈ realificationLieSubalgebra
        (F.symbolPointwiseSubalgebra b ω hF (fun _ => 1) W) ∧
      F.SymbolSlowBound b ω hF (fun _ => 1) T (Real.exp q) El ∧
      F.SymbolRationalGrid b ω hF (fun _ => 1) l Rl := by
  obtain ⟨e, p, r, hprod, hmid, he, hr, _, _, _⟩ := h
  refine ⟨F.realPolynomialSymbolHom b ω hF (fun _ => 1) e,
    F.realPolynomialSymbolHom b ω hF (fun _ => 1) p,
    F.realPolynomialSymbolHom b ω hF (fun _ => 1) r, ?_, ?_, ?_, ?_⟩
  · simpa only [map_mul] using congrArg (F.realPolynomialSymbolHom b ω hF (fun _ => 1)) hprod
  · exact (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF (fun _ => 1) W _).mpr hmid
  · exact he.to_symbol F b ω hF (fun _ => 1) T (Real.exp q) e
  · exact hr.to_symbol F b ω hF (fun _ => 1) l r

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ L M : Type*} [Fintype ι] [Fintype κ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

theorem realPolynomialGroupMap_coefficient (w : σ → ℕ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group) (α : σ →₀ ℕ) :
    coefficients ((F.realPolynomialGroupMap G φ hφ w g).coord :
      VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) α =
      realificationLieHom φ (coefficients
        (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) := by
  rw [F.realPolynomialGroupMap_log, coefficients_map]
  rfl

omit [Fintype ι] [Fintype κ] in

theorem realPolynomialGroupMap_middle_mem (w : σ → ℕ)
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : ∀ z : σ → ℝ, eval₂ z (F.realGradedSymbolPolynomial b ω hF w
      (F.realPolynomialSymbolHom b ω hF w g).coord) ∈ realificationLieSubalgebra W) :
    ∀ z : σ → ℝ, eval₂ z (G.realGradedSymbolPolynomial c ν hG w
      (G.realPolynomialSymbolHom c ν hG w
        (F.realPolynomialGroupMap G φ hφ w g)).coord) ∈
      realificationLieSubalgebra (W.map (F.associatedGradedMap G φ hφ)) := by
  have hmem := (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF w W _).mpr hg
  have hmap := F.real_symbolPointwiseSubalgebra_map_mem G b ω hF c ν hG φ hφ w W
    (F.realPolynomialSymbolHom b ω hF w g).coord hmem
  have hsymbol : realificationLieHom (F.filteredPolynomialSymbolMap G φ hφ w)
      (F.realPolynomialSymbolHom b ω hF w g).coord =
      (G.realPolynomialSymbolHom c ν hG w
        (F.realPolynomialGroupMap G φ hφ w g)).coord :=
    F.realFilteredPolynomialSymbolMap_polynomial G φ hφ b ω hF c ν hG w g.coord
  rw [hsymbol] at hmap
  exact (G.mem_real_symbolPointwiseSubalgebra_iff_values c ν hG w _ _).mp hmap

theorem exists_common_refiltered_mapped_orbit_factors
    {H : ℕ} (hentries : ∀ i j, RationalHeightLE (c.repr (φ (b j)) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hsource : (Fintype.card ι : ℝ) ≤ p)
    (htarget : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (l : ℕ) (hl : 0 < l) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 4) ∧ l ∣ m ∧
      ∀ (side : σ → ℝ), (∀ i, 0 < side i) →
      ∀ (q : ℝ) (W : LieSubalgebra ℚ F.AssociatedGraded)
        (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
      F.HasCommonRefilteredOrbitFactors b ω hF side q l W g →
      G.HasCommonRefilteredOrbitFactors c ν hG side ((p + 2) ^ 3 + q) m
        (W.map (F.associatedGradedMap G φ hφ))
        (F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) g) := by
  obtain ⟨m, hm, hmp, hlm, hgrid⟩ :=
    F.exists_realPolynomialGroupMap_grid G b c φ hφ (fun _ : σ => 1)
      hentries hp hsource htarget hHp l hl hlp
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro side hside q W g hfactor
  obtain ⟨e, middle, r, hprod, hmid, he, hr, he0, hr0, hmiddle0⟩ := hfactor
  let π := F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1)
  refine ⟨π e, π middle, π r, ?_, ?_, ?_, hgrid r hr, ?_, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, hprod]
  · exact F.realPolynomialGroupMap_middle_mem G b ω hF c ν hG φ hφ
      (fun _ : σ => 1) W middle hmid
  · have hslow := F.realPolynomialGroupMap_slow_exp G b c φ hφ
      (fun _ : σ => 1) hentries hp hsource hHp side hside (Real.exp_nonneg q) e he
    simpa only [Real.exp_add] using hslow
  · change coefficients ((F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) e).coord :
      VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) 0 = 0
    rw [F.realPolynomialGroupMap_coefficient, he0, map_zero]
  · change coefficients ((F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) r).coord :
      VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) 0 = 0
    rw [F.realPolynomialGroupMap_coefficient, hr0, map_zero]
  · change coefficients ((F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) middle).coord :
        VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) 0 =
      coefficients ((F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) g).coord :
        VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) 0
    rw [F.realPolynomialGroupMap_coefficient, F.realPolynomialGroupMap_coefficient, hmiddle0]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SiteDensityRestriction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {S D : Type*} [Fintype S] [Fintype D] (P : D → Prop) [DecidablePred P]

noncomputable def siteDensityRestriction (x : S → D → ℝ) : (Σ _ : S × {d // ¬P d}, Unit) → ℝ :=
  fun o => x o.1.1 o.1.2.val

theorem siteDensityRestriction_lipschitz : LipschitzWith 1 (siteDensityRestriction (S := S) P) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro o
  exact (dist_le_pi_dist (x o.1.1) (y o.1.1) o.1.2.val).trans (dist_le_pi_dist x y o.1.1)

theorem siteDensityRestriction_complex_lipschitz
    (f : ((Σ _ : S × {d // ¬P d}, Unit) → ℝ) → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K (fun x : S → D → ℝ => (f (siteDensityRestriction P x) : ℂ)) := by
  have he := Complex.isometry_ofReal.lipschitzWith.comp (hf.comp (siteDensityRestriction_lipschitz P))
  simpa only [one_mul, mul_one, Function.comp_def] using he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SlicedProfilePolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators

variable {D G : Type*} [Fintype D] [Fintype G]
variable {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ) (d : D)
variable {I : Type*}

noncomputable def slicedProfileTailPolynomial
    (ε : ℝ) (r : SamplerCoefficientSlot G B h d → ℝ)
    (ξ : SamplerTupleIndex G B h → MvPolynomial I ℝ) : MvPolynomial I ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C ξ
    (∑ e ∈ nonprincipalCoefficientSlots Subtype.val (canonicalPrincipalExponent h d),
      MvPolynomial.monomial e.val (ε * r e))

theorem slicedProfileTailPolynomial_degree
    (ε : ℝ) (r : SamplerCoefficientSlot G B h d → ℝ)
    (ξ : SamplerTupleIndex G B h → MvPolynomial I ℝ)
    (hξ : ∀ k, (ξ k).totalDegree ≤ 1) :
    (slicedProfileTailPolynomial h d ε r ξ).totalDegree ≤ h d := by
  classical
  apply (polynomial_substitution_totalDegree_le _ ξ hξ ?_).trans (Nat.mul_one _).le
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e _
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans e.property

theorem slicedProfileTailPolynomial_mass
    (ε : ℝ) (r : SamplerCoefficientSlot G B h d → ℝ) (hr : ∀ e, |r e| ≤ 1)
    (ξ : SamplerTupleIndex G B h → MvPolynomial I ℝ)
    (hξ : ∀ k, realPolynomialMass (ξ k) ≤ 1) :
    realPolynomialMass (slicedProfileTailPolynomial h d ε r ξ) ≤
      (nonprincipalCoefficientSlots
        (Subtype.val : SamplerCoefficientSlot G B h d → _)
        (canonicalPrincipalExponent h d)).card * |ε| := by
  classical
  apply (realPolynomialMass_substitution_le _ ξ (M := 1) le_rfl hξ le_rfl).trans
  simp only [one_pow, mul_one]
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ _e ∈ nonprincipalCoefficientSlots
        (Subtype.val : SamplerCoefficientSlot G B h d → _) (canonicalPrincipalExponent h d),
        |ε| := by
      apply Finset.sum_le_sum
      intro e _
      rw [realPolynomialMass_monomial, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hr e)
    _ = _ := by simp

theorem slicedProfileTailPolynomial_unit_mass
    (r : SamplerCoefficientSlot G B h d → ℝ) (hr : ∀ e, |r e| ≤ 1)
    (ξ : SamplerTupleIndex G B h → MvPolynomial I ℝ)
    (hξ : ∀ k, realPolynomialMass (ξ k) ≤ 1) :
    realPolynomialMass (slicedProfileTailPolynomial h d
      (unitProfileTailSize (G := G) (B := B) h d) r ξ) ≤ 1 := by
  apply (slicedProfileTailPolynomial_mass h d _ r hr ξ hξ).trans
  have he := partitionedProfileTail_unit_sum (G := G) (B := B) h (fun _ => False) ⟨d, by simp⟩
  simpa only [partitionedProfileTerms, Finset.sum_const, nsmul_eq_mul] using he

theorem slicedProfile_eval_split
    (hd : 0 < h d) (ρ γ ε t : ℝ) (r : SamplerCoefficientSlot G B h d → ℝ)
    (ξ : SamplerTupleIndex G B h → MvPolynomial I ℝ) (x : I → ℝ) :
    MvPolynomial.eval (fun k => MvPolynomial.eval x (ξ k))
      (monomialArrayPolynomial Subtype.val (fun e : SamplerCoefficientSlot G B h d =>
        coefficientProfileCenter (principalCoefficientSlots h d) γ e +
          coefficientProfileWidth (principalCoefficientSlots h d) (constantCoefficientSlot _ _)
            ρ γ (t * ε) e * r e)) =
      ρ * r (constantCoefficientSlot _ _) +
        (∑ b, (3 * γ / 2 + γ / 2 * r (principalCoefficientSlot h d b)) *
          ∏ v, MvPolynomial.eval x (ξ (.inr ⟨d, b, v⟩))) +
        t * MvPolynomial.eval x (slicedProfileTailPolynomial h d ε r ξ) := by
  classical
  rw [boundedProfile_polynomial_split h d hd]
  simp only [map_add, map_sum, MvPolynomial.eval_C]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro b _
    simp only [canonicalPrincipalExponent, productBlockExponent_monomial,
      map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    ring
  · simp only [slicedProfileTailPolynomial, map_sum, MvPolynomial.eval₂Hom_monomial,
      map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_monomial,
      Finsupp.prod, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.SamplerParameterLog
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {D : Type*} [Fintype D] (G Z α : Type*) [Fintype G] [Fintype Z] [Fintype α]
  {B : D → Type*} [∀ d, Fintype (B d)]

noncomputable def samplerParameterLog (h : D → ℕ) : ℝ :=
  Fintype.card Z + Fintype.card (JointBlockParameter B h α) + Fintype.card D +
    (∑ d, (h d : ℝ) * ((Fintype.card (SamplerTupleIndex G B h) : ℝ) + 1)) + 2

theorem samplerParameterLog_nonneg (h : D → ℕ) :
    0 ≤ samplerParameterLog G Z α (B := B) h := by
  unfold samplerParameterLog
  positivity

theorem samplerParameter_card_le_exp (h : D → ℕ) :
    (Fintype.card (PolynomialParameter (Z ⊕ (Σ d, SamplerCoefficientSlot G B h d))
      (JointBlockParameter B h α)) : ℝ) ≤ Real.exp (samplerParameterLog G Z α (B := B) h) := by
  have hc (d : D) : (Fintype.card (SamplerCoefficientSlot G B h d) : ℝ) ≤
      Real.exp ((h d : ℝ) * ((Fintype.card (SamplerTupleIndex G B h) : ℝ) + 1)) := by
    have hn : (Fintype.card (SamplerCoefficientSlot G B h d) : ℝ) ≤
        ((h d : ℝ) + 1) * ((Fintype.card (SamplerTupleIndex G B h) : ℝ) + 1) ^ (h d) := by
      exact_mod_cast VectorPolynomial.boundedCoefficientExponent_card_le
        (K := SamplerTupleIndex G B h) (h d)
    apply hn.trans
    calc
      _ ≤ Real.exp (h d) * (Real.exp (Fintype.card (SamplerTupleIndex G B h))) ^ (h d) := by
        gcongr
        · exact Real.add_one_le_exp _
        · exact Real.add_one_le_exp _
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hsum := sum_le_exp_card_add_sum
    (fun d : D => (Fintype.card (SamplerCoefficientSlot G B h d) : ℝ))
    (fun d : D => (h d : ℝ) * ((Fintype.card (SamplerTupleIndex G B h) : ℝ) + 1))
    (fun _ => by positivity) hc
  have hbase : (Fintype.card Z : ℝ) + Fintype.card (JointBlockParameter B h α) + 1 ≤
      Real.exp ((Fintype.card Z : ℝ) + Fintype.card (JointBlockParameter B h α)) :=
    Real.add_one_le_exp _
  have he := add_le_exp_add_one
    (show 0 ≤ (Fintype.card Z : ℝ) + Fintype.card (JointBlockParameter B h α) by positivity)
    (show 0 ≤ (Fintype.card D : ℝ) +
      ∑ d, (h d : ℝ) * ((Fintype.card (SamplerTupleIndex G B h) : ℝ) + 1) by positivity)
    hbase hsum
  have hN : (Fintype.card (PolynomialParameter (Z ⊕ (Σ d, SamplerCoefficientSlot G B h d))
      (JointBlockParameter B h α)) : ℝ) =
      ((Fintype.card Z : ℝ) + Fintype.card (JointBlockParameter B h α) + 1) +
        ∑ d, (Fintype.card (SamplerCoefficientSlot G B h d) : ℝ) := by
    simp only [PolynomialParameter, Fintype.card_option, Fintype.card_sum,
      Fintype.card_sigma, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    ring
  rw [hN]
  apply he.trans
  apply Real.exp_le_exp.mpr
  unfold samplerParameterLog
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformProfileRadiusLog
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

variable {D : Type*} [Fintype D] {B : D → Type*} [∀ d, Fintype (B d)]

noncomputable def unitProfileCoefficientLog (A T : ℝ≥0) : ℝ :=
  (∑ d, (Fintype.card (B d) : ℝ)) + A + T + 7

theorem unitProfileCoefficientLog_nonneg (A T : ℝ≥0) :
    0 ≤ unitProfileCoefficientLog (B := B) A T := by
  unfold unitProfileCoefficientLog
  positivity

theorem unitProfileCoefficientLog_bounds (A T : ℝ≥0) :
    let P := unitProfileCoefficientLog (B := B) A T
    (∀ d, (unitProfilePrincipalSize (B := B) d)⁻¹ ≤ Real.exp P) ∧
    (∀ d, 2 * unitProfilePrincipalSize (B := B) d ≤ Real.exp P) ∧
    (A : ℝ) ≤ Real.exp P ∧ (T : ℝ) ≤ Real.exp P := by
  classical
  let P := unitProfileCoefficientLog (B := B) A T
  have hP : 0 ≤ P := unitProfileCoefficientLog_nonneg A T
  have hsum : 0 ≤ ∑ d, (Fintype.card (B d) : ℝ) := by positivity
  have hB (d : D) : (Fintype.card (B d) : ℝ) ≤ ∑ e, (Fintype.card (B e) : ℝ) :=
    Finset.single_le_sum (f := fun e => (Fintype.card (B e) : ℝ))
      (fun e _ => Nat.cast_nonneg _) (Finset.mem_univ d)
  have hPE : P ≤ Real.exp P := by linarith [Real.add_one_le_exp P]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    change (1 / (8 * ((Fintype.card (B d) : ℝ) + 1)))⁻¹ ≤ Real.exp P
    rw [one_div, inv_inv]
    calc
      _ ≤ Real.exp 7 * Real.exp (Fintype.card (B d)) := by
        gcongr
        · linarith [Real.add_one_le_exp (7 : ℝ)]
        · exact Real.add_one_le_exp _
      _ = Real.exp (7 + (Fintype.card (B d) : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp P := by
        apply Real.exp_le_exp.mpr
        dsimp [P, unitProfileCoefficientLog]
        linarith [hB d, A.coe_nonneg, T.coe_nonneg]
  · intro d
    apply le_trans (b := 1) _ (Real.one_le_exp hP)
    change 2 * (1 / (8 * ((Fintype.card (B d) : ℝ) + 1))) ≤ 1
    rw [← mul_div_assoc, mul_one]
    apply (div_le_one (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (B d))]
  · apply le_trans (b := P) _ hPE
    dsimp [P, unitProfileCoefficientLog]
    linarith [T.coe_nonneg]
  · apply le_trans (b := P) _ hPE
    dsimp [P, unitProfileCoefficientLog]
    linarith [A.coe_nonneg]

theorem uniformProfileScale_inverse_le_exp
    (G Z α : Type*) [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {O : D → Type*} [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (A T : ℝ≥0) (degree : ℕ)
    {ε E : ℝ} (hε : 0 < ε) (hE : 0 ≤ E) (hεE : ε⁻¹ ≤ Real.exp E) :
    (booleanMassPerturbationScale (B := B) (O := O) (α := α)
      (Z ⊕ (Σ d, SamplerCoefficientSlot G B h d)) h
      (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
      A T degree 1 ε)⁻¹ ≤
      Real.exp (6 * booleanMassInputLog (B := B) (O := O) (α := α) h degree
        (unitProfileCoefficientLog (B := B) A T) E (samplerParameterLog G Z α (B := B) h) + 8) := by
  obtain ⟨hcP, hCP, hAP, hTP⟩ := unitProfileCoefficientLog_bounds (B := B) A T
  have hP := unitProfileCoefficientLog_nonneg (B := B) A T
  exact booleanMassPerturbationScale_input_le_exp _ h hh
    (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
    (unitProfilePrincipalSize_pos (B := B))
    (fun d => mul_nonneg (by norm_num) (unitProfilePrincipalSize_pos (B := B) d).le)
    A T degree zero_le_one hε hP hE (samplerParameterLog_nonneg G Z α h)
    hcP hCP hAP hTP (Real.one_le_exp hP) hεE (samplerParameter_card_le_exp G Z α h)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {D α : Type*} [Fintype D] [Fintype α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]

noncomputable def booleanRegularizationInputLog (h : D → ℕ) (P E : ℝ) : ℝ :=
  jointBooleanTranslationLog (B := B) (O := O) (α := α) h P (E + Fintype.card D + 3) + E + 3

theorem booleanRegularizationInputLog_nonneg (h : D → ℕ) {P E : ℝ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 ≤ booleanRegularizationInputLog (B := B) (O := O) (α := α) h P E := by
  have hL := jointBooleanTranslationLog_nonneg (B := B) (O := O) (α := α)
    h hP (show 0 ≤ E + Fintype.card D + 3 by positivity)
  unfold booleanRegularizationInputLog
  positivity

theorem booleanRegularizationRadius_input_le_exp [DecidableEq α] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (c₀ C : D → ℝ)
    (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d) (A T : ℝ≥0)
    {ε P E : ℝ} (hε : 0 < ε) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hcP : ∀ d, (c₀ d)⁻¹ ≤ Real.exp P) (hCP : ∀ d, C d ≤ Real.exp P)
    (hAP : (A : ℝ) ≤ Real.exp P) (hTP : (T : ℝ) ≤ Real.exp P)
    (hεE : ε⁻¹ ≤ Real.exp E) :
    (booleanRegularizationRadius (B := B) (O := O) (α := α) h c₀ C A T ε)⁻¹ ≤
      Real.exp (2 * booleanRegularizationInputLog (B := B) (O := O) (α := α) h P E + 2) := by
  let E' := E + Fintype.card D + 3
  have hE' : 0 ≤ E' := by dsimp [E']; positivity
  have hηE : (ε / (4 * ((Fintype.card D : ℝ) + 1)))⁻¹ ≤ Real.exp E' := by
    rw [div_mul_eq_div_div, inv_div, div_div_eq_mul_div, div_eq_mul_inv]
    calc
      _ ≤ (Real.exp (Fintype.card D) * Real.exp 3) * Real.exp E := by
        gcongr
        · exact Real.add_one_le_exp _
        · linarith [Real.add_one_le_exp (3 : ℝ)]
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [E']; ring
  have hη : ∀ _d : D, 0 < ε / (4 * ((Fintype.card D : ℝ) + 1)) := by
    intro d
    positivity
  have hL := jointBooleanRegularizationBudget_le_exp (B := B) (O := O) (α := α)
    h hh c₀ C (fun _ => ε / (4 * ((Fintype.card D : ℝ) + 1))) hc₀ hC hη hP hE'
    hcP hCP (fun _ => hηE) A T hAP hTP
  have hL0 := jointBooleanTranslationLog_nonneg (B := B) (O := O) (α := α) h hP hE'
  apply booleanRegularizationRadius_inverse_le_exp h c₀ C A T hε
    (booleanRegularizationInputLog_nonneg h hP hE)
  · apply hL.trans
    apply Real.exp_le_exp.mpr
    change _ ≤ jointBooleanTranslationLog (B := B) (O := O) (α := α) h P E' + E + 3
    linarith
  · apply hεE.trans
    apply Real.exp_le_exp.mpr
    change _ ≤ jointBooleanTranslationLog (B := B) (O := O) (α := α) h P E' + E + 3
    linarith

theorem uniformProfileRadius_inverse_le_exp [DecidableEq α] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (A T : ℝ≥0)
    {ε E : ℝ} (hε : 0 < ε) (hE : 0 ≤ E) (hεE : ε⁻¹ ≤ Real.exp E) :
    (booleanRegularizationRadius (B := B) (O := O) (α := α) h
      (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d) A T ε)⁻¹ ≤
      Real.exp (2 * booleanRegularizationInputLog (B := B) (O := O) (α := α) h
        (unitProfileCoefficientLog (B := B) A T) E + 2) := by
  obtain ⟨hcP, hCP, hAP, hTP⟩ := unitProfileCoefficientLog_bounds (B := B) A T
  exact booleanRegularizationRadius_input_le_exp h hh
    (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
    (unitProfilePrincipalSize_pos (B := B))
    (fun d => mul_nonneg (by norm_num) (unitProfilePrincipalSize_pos (B := B) d).le)
    A T hε (unitProfileCoefficientLog_nonneg (B := B) A T) hE hcP hCP hAP hTP hεE

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NormalizedSpatialChoiceBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def normalizedSpatialShare (E : ℝ) : ℝ := Real.exp (-(E + 2))

noncomputable def normalizedSpatialSiteAccuracy (V E : ℝ) : ℝ :=
  normalizedSpatialShare E / (2 * (1 + V))

noncomputable def normalizedSpatialPointAccuracy (n : ℕ) (G C V E : ℝ) : ℝ :=
  vectorSpatialAccuracy n (2 + G * C) (normalizedSpatialSiteAccuracy V E)

noncomputable def normalizedSpatialResolution (threshold A movement boundary eta radius share : ℝ) : ℝ :=
  twoTermErrorResolution (threshold + movement / radius + 2 * boundary / share) A (eta / 2)

theorem normalizedSpatial_error_choices (n : ℕ) {G C K V E threshold A B movement boundary : ℝ}
    (hG : 0 ≤ G) (hC : 0 ≤ C) (hK : 0 ≤ K) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hthreshold : 0 ≤ threshold) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmovement : 0 ≤ movement) (hboundary : 0 ≤ boundary) :
    let share := normalizedSpatialShare E
    let eta := normalizedSpatialPointAccuracy n G C V E
    let radius := spatialSiteRadius G K eta
    let xi := twoTermErrorWidth B (eta / 2)
    let rho := normalizedSpatialResolution threshold A movement boundary eta radius share
    0 < eta ∧ 0 < radius ∧ 0 < xi ∧ xi ≤ 1 ∧ 0 < rho ∧ threshold ≤ rho ∧ movement ≤ radius * rho ∧
    ∀ gamma volume Z : ℝ, 0 ≤ gamma → gamma ≤ G → 0 ≤ volume → volume ≤ V → 1 / 2 ≤ Z →
      let Eone := A / rho + B * xi + gamma * K * radius
      let Esite := (n : ℝ) * (Eone + 4 * gamma * K * radius) * (1 + gamma * C + Eone) ^ n
      boundary / rho / Z + Esite * volume / Z + share ≤ Real.exp (-E) := by
  intro share eta radius xi rho
  have hshare : 0 < share := Real.exp_pos _
  have hshare1 : share ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hacc : 0 < normalizedSpatialSiteAccuracy V E := div_pos hshare (by positivity)
  have haccShare : normalizedSpatialSiteAccuracy V E ≤ share / 2 := by
    unfold normalizedSpatialSiteAccuracy
    apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + V))).mpr
    dsimp only [share]
    nlinarith [mul_nonneg hshare.le hV]
  have hacc1 : normalizedSpatialSiteAccuracy V E ≤ 1 := by linarith
  have heta : 0 < eta := vectorSpatialAccuracy_pos n (by positivity) hacc
  have hradius : 0 < radius := spatialSiteRadius_pos hG hK heta
  have hT : 0 ≤ threshold + movement / radius + 2 * boundary / share := by positivity
  obtain ⟨hrho, hTrho, hxi, hxi1, hsmall⟩ := twoTermErrorChoices_spec hT hA hB (half_pos heta)
  change 0 < rho at hrho
  change threshold + movement / radius + 2 * boundary / share ≤ rho at hTrho
  change 0 < xi at hxi
  change xi ≤ 1 at hxi1
  change A / rho + B * xi ≤ eta / 2 at hsmall
  have hthresholdRho : threshold ≤ rho := by
    have hm : 0 ≤ movement / radius := div_nonneg hmovement hradius.le
    have hb : 0 ≤ 2 * boundary / share := by positivity
    linarith
  have hmoveRho : movement / radius ≤ rho := by
    have hb : 0 ≤ 2 * boundary / share := by positivity
    linarith
  have hmove : movement ≤ radius * rho := by
    have hh := (div_le_iff₀ hradius).mp hmoveRho
    nlinarith
  have hboundaryRho : 2 * boundary / share ≤ rho := by
    have hm : 0 ≤ movement / radius := div_nonneg hmovement hradius.le
    linarith
  have hbhalf : boundary / rho ≤ share / 2 := by
    have hh := (div_le_iff₀ hshare).mp hboundaryRho
    apply (div_le_iff₀ hrho).mpr
    nlinarith
  refine ⟨heta, hradius, hxi, hxi1, hrho, hthresholdRho, hmove, ?_⟩
  intro gamma volume Z hgamma hgammaG hvolume hvolumeV hZ Eone Esite
  have hZpos : 0 < Z := by linarith
  have hEzero : 0 ≤ A / rho + B * xi := by positivity
  have hrad : 4 * G * K * radius ≤ eta := spatialSiteRadius_error hG hK heta.le
  have hEbig : 0 ≤ A / rho + B * xi + G * K * radius := by positivity
  have hEbigSmall : A / rho + B * xi + G * K * radius ≤ eta := by linarith
  have hEone : 0 ≤ Eone := by dsimp only [Eone]; positivity
  have hEoneBig : Eone ≤ A / rho + B * xi + G * K * radius := by
    dsimp only [Eone]
    gcongr
  have hsite : Esite ≤ normalizedSpatialSiteAccuracy V E := by
    apply le_trans _ (vectorSpatialSiteError_le n hG hC hK hEbig hacc hacc1 hEbigSmall)
    let B₁ := A / rho + B * xi + G * K * radius
    change (n : ℝ) * (Eone + 4 * gamma * K * radius) * (1 + gamma * C + Eone) ^ n ≤
      (n : ℝ) * (B₁ + 4 * G * K * radius) * (1 + G * C + B₁) ^ n
    have hEB : Eone ≤ B₁ := hEoneBig
    have hB₁ : 0 ≤ B₁ := hEbig
    gcongr
  have hsite0 : 0 ≤ Esite := by dsimp only [Esite]; positivity
  have hsiteVolume : Esite * volume ≤ share / 2 := by
    apply (mul_le_mul hsite hvolumeV hvolume (by positivity)).trans
    have hden : 0 < 2 * (1 + V) := by positivity
    change (normalizedSpatialShare E / (2 * (1 + V))) * V ≤ share / 2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    change normalizedSpatialShare E * V ≤ _
    dsimp only [share]
    nlinarith [Real.exp_pos (-(E + 2))]
  have hb : boundary / rho / Z ≤ share := by
    apply (div_le_iff₀ hZpos).mpr
    nlinarith
  have hs : Esite * volume / Z ≤ share := by
    apply (div_le_iff₀ hZpos).mpr
    nlinarith
  have hthree : 3 * share ≤ Real.exp (-E) := by
    calc
      _ ≤ Real.exp 2 * share := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) hshare.le
      _ = _ := by
        dsimp only [share, normalizedSpatialShare]
        rw [← Real.exp_add]
        congr 1
        ring
  linarith

end Erdos3

end

section

namespace Erdos3

def normalizedSpatialPointLog {A : Type*} [Semiring A] (P E : A) : A :=
  (P + 1) * (3 * P + E + 8) + P + 1

theorem normalizedSpatialPointLog_nonneg {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 ≤ normalizedSpatialPointLog P E := by
  unfold normalizedSpatialPointLog
  positivity

theorem normalizedSpatialSiteAccuracy_inv_exp {V P E : ℝ}
    (hV : 0 ≤ V) (hP : 0 ≤ P) (hVP : V ≤ Real.exp P) :
    (normalizedSpatialSiteAccuracy V E)⁻¹ ≤ Real.exp (P + E + 4) := by
  have hplus := one_add_le_exp_succ hP hVP
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  unfold normalizedSpatialSiteAccuracy normalizedSpatialShare
  rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  calc
    _ ≤ (Real.exp 1 * Real.exp (P + 1)) * Real.exp (E + 2) := by gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

theorem normalizedSpatialPointAccuracy_inv_exp (n : ℕ) {G C V P E : ℝ}
    (hG : 0 ≤ G) (hC : 0 ≤ C) (hV : 0 ≤ V) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hn : (n : ℝ) ≤ P) (hGP : G ≤ Real.exp P) (hCP : C ≤ Real.exp P) (hVP : V ≤ Real.exp P) :
    (normalizedSpatialPointAccuracy n G C V E)⁻¹ ≤ Real.exp (normalizedSpatialPointLog P E) := by
  have hGC : G * C ≤ Real.exp (2 * P) := by
    calc
      _ ≤ Real.exp P * Real.exp P := mul_le_mul hGP hCP hC (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hbase : 2 + G * C ≤ Real.exp (2 * P + 2) := by
    have hone : 1 ≤ Real.exp (2 * P) := Real.one_le_exp (by positivity)
    have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc
      _ ≤ 3 * Real.exp (2 * P) := by linarith
      _ ≤ Real.exp 2 * Real.exp (2 * P) := mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hacc : 0 < normalizedSpatialSiteAccuracy V E := by
    unfold normalizedSpatialSiteAccuracy normalizedSpatialShare
    positivity
  have hcommon : 0 ≤ 3 * P + E + 8 := by positivity
  have h := vectorSpatialAccuracy_inverse_le_exp n (by positivity : 0 < 2 + G * C) hacc
    (hbase.trans (Real.exp_le_exp.mpr (by linarith : 2 * P + 2 ≤ 3 * P + E + 8)))
    ((normalizedSpatialSiteAccuracy_inv_exp hV hP hVP).trans
      (Real.exp_le_exp.mpr (by linarith : P + E + 4 ≤ 3 * P + E + 8)))
  apply h.trans
  apply Real.exp_le_exp.mpr
  unfold normalizedSpatialPointLog
  nlinarith [mul_le_mul_of_nonneg_right hn hcommon]

theorem normalizedSpatial_narrow_width_inv_exp (n : ℕ) {G C V B P E : ℝ}
    (hG : 0 ≤ G) (hC : 0 ≤ C) (hV : 0 ≤ V) (hB : 0 ≤ B) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hn : (n : ℝ) ≤ P) (hGP : G ≤ Real.exp P) (hCP : C ≤ Real.exp P)
    (hVP : V ≤ Real.exp P) (hBP : B ≤ Real.exp P) :
    (twoTermErrorWidth B (normalizedSpatialPointAccuracy n G C V E / 2))⁻¹ ≤
      Real.exp (2 * (normalizedSpatialPointLog P E + P + 2) + 4) := by
  let eta := normalizedSpatialPointAccuracy n G C V E
  have heta : 0 < eta := by
    apply vectorSpatialAccuracy_pos n (by positivity)
    unfold normalizedSpatialSiteAccuracy normalizedSpatialShare
    positivity
  have hlog := normalizedSpatialPointLog_nonneg hP hE
  have hi := normalizedSpatialPointAccuracy_inv_exp n hG hC hV hP hE hn hGP hCP hVP
  have hhalf : (eta / 2)⁻¹ ≤ Real.exp (normalizedSpatialPointLog P E + P + 2) := by
    rw [inv_div, div_eq_mul_inv]
    calc
      _ ≤ Real.exp 2 * Real.exp (normalizedSpatialPointLog P E) := by
        apply mul_le_mul (by linarith [Real.add_one_le_exp (2 : ℝ)]) hi (le_of_lt (inv_pos.mpr heta)) (Real.exp_pos _).le
      _ = Real.exp (normalizedSpatialPointLog P E + 2) := by rw [← Real.exp_add, add_comm]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  exact (twoTermErrorChoices_log_bounds (le_refl (0 : ℝ)) hB (half_pos heta)
    (by positivity : 0 ≤ normalizedSpatialPointLog P E + P + 2)
    (T := 0) (by positivity) (by positivity)
    (hBP.trans (Real.exp_le_exp.mpr (by linarith))) hhalf).2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CentralAdaptedRebase
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem NilpotentLieFiltration.adapted_basis_weight_bounds
    {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis (Fin d) ℚ L) (w : Fin d → ℕ)
    (hlayers : ∀ k, F.layer k = Submodule.span ℚ (b '' {i | k ≤ w i})) (i : Fin d) :
    1 ≤ w i ∧ w i ≤ s := by
  constructor
  · have h : b i ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
    rw [hlayers] at h
    exact b.self_mem_span_image.mp h
  · by_contra h
    have hi : s + 1 ≤ w i := by omega
    have hmem : b i ∈ F.layer (s + 1) := by
      rw [hlayers]
      exact b.self_mem_span_image.mpr hi
    rw [F.terminal, Submodule.mem_bot] at hmem
    exact b.ne_zero i hmem

namespace RationalFilteredNilmanifold

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

theorem exists_central_adapted_model_data (D : RationalFilteredNilmanifold L s d)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    ∃ F : D.AdaptedModelData, Monotone F.weight ∧ IsCentralLieBasis F.basis ∧
      (∀ i, 1 ≤ F.weight i ∧ F.weight i ≤ s) ∧
      F.model.GeometryComplexityLE ((p + 3) ^ 11) ∧
      ∀ i j, rationalLogHeight (D.basis.repr (F.basis i) j) ≤ p + 1 := by
  obtain ⟨b, w, N, hw, hc, hlayers, hb, _, hbracket, hN, hNp, hin, hout⟩ :=
    D.exists_controlled_adapted_basis hp hD
  let F : D.AdaptedModelData := ⟨b, w, hlayers, N, hN, hin, hout⟩
  have hbase : 1 ≤ p + 3 := by linarith
  have hpq : p ≤ (p + 3) ^ 11 := by
    calc
      p ≤ p + 3 := by linarith
      _ ≤ (p + 3) ^ 11 := by
        simpa only [pow_one] using pow_le_pow_right₀ hbase (by decide : 1 ≤ 11)
  have hdim : (finrank ℚ L : ℝ) ≤ (p + 3) ^ 11 := by
    simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using hD.1.trans hpq
  refine ⟨F, hw, hc, D.filtration.adapted_basis_weight_bounds b w hlayers, ?_, hb⟩
  exact D.filtration.ofAdaptedBasis_geometry b w hlayers D.lattice N hN hin hout
    (by positivity) hdim
    (hNp.trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ hbase (by decide : 9 ≤ 11)))) hbracket

theorem exists_controlled_central_rebase :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p →
      ∃ (F : D.AdaptedModelData) (H : ℕ)
        (hH : ∀ i j, RationalHeightLE (D.basis.repr (F.basis i) j) H),
        Monotone F.weight ∧ IsCentralLieBasis F.basis ∧
        (∀ i, 1 ≤ F.weight i ∧ F.weight i ≤ s) ∧
        p ≤ (p + 2) ^ C ∧ F.model.GeometryComplexityLE ((p + 2) ^ C) ∧
        ∀ {σ : Type*} {w : σ → ℕ} (T : D.Niltest w), T.ComplexityLE p →
          (F.rebaseNiltest H hH T).ComplexityLE ((p + 2) ^ C) := by
  let R : Polynomial ℕ := (Polynomial.X + 3) ^ 11 + Polynomial.X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget (R + (R + 2) ^ 2)
  refine ⟨C, hC, ?_⟩
  intro L _ _ s d _ _ _ _ D p hp hD
  obtain ⟨F, hw, hc, hweights, hF, hb⟩ := D.exists_central_adapted_model_data hp hD
  let H := ⌈Real.exp (p + 1)⌉₊
  have hH (i j) : RationalHeightLE (D.basis.repr (F.basis i) j) H :=
    rationalHeightLE_ceil_exp (hb i j)
  let r := (p + 3) ^ 11 + p + 2
  have hpow : 0 ≤ (p + 3) ^ 11 := by positivity
  have hpr : p ≤ r := by dsimp [r]; linarith
  have hfr : (p + 3) ^ 11 ≤ r := by dsimp [r]; linarith
  have hr : 0 ≤ r := hp.trans hpr
  have hHbound : (H : ℝ) ≤ Real.exp r :=
    (ceil_exp_le_exp_add_one (by linarith : 0 ≤ p + 1)).trans
      (Real.exp_le_exp.mpr (by dsimp [r]; linarith))
  have hbud : r + (r + 2) ^ 2 ≤ (p + 2) ^ C := by
    simpa [R, r, Polynomial.eval₂_pow] using hbudget p hp
  have hrC : r ≤ (p + 2) ^ C := (le_add_of_nonneg_right (sq_nonneg _)).trans hbud
  have hgeom : F.model.GeometryComplexityLE r := hF.mono F.model hfr
  refine ⟨F, H, hH, hw, hc, hweights, hpr.trans hrC, hgeom.mono F.model hrC, ?_⟩
  intro σ w T hT
  exact (F.rebaseNiltest_complexity H hH T hr (hT.mono hpr) hgeom hHbound).mono hbud

end RationalFilteredNilmanifold
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.IntegralCentralNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct

theorem exists_integral_central_niltest_lift (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ} (T : D.Niltest w) {p : ℝ},
      0 ≤ p → T.ComplexityLE p → T.UnitIntervalValued →
      ∃ (E : RationalFilteredNilmanifold L s (finrank ℚ L)) (omega : Fin (finrank ℚ L) → ℕ),
        E.filtration = D.filtration ∧ Monotone omega ∧ IsCentralLieBasis E.basis ∧
        (∀ i, 1 ≤ omega i ∧ omega i ≤ s) ∧
        (∀ k, E.filtration.layer k = Submodule.span ℚ (E.basis '' {i | k ≤ omega i})) ∧
        4 ≤ E.grid ∧ E.lattice ≤ D.lattice ∧ (E.lattice.subgroupOf D.lattice).FiniteIndex ∧
        bchSubgroupCoordinates E.basis E.lattice = scaledIntegerGrid E.grid ∧
        (∀ g ∈ E.lattice, ∃! z : Fin (finrank ℚ L) → ℤ,
          integralOrderedBasisProduct E.basis E.filtration.lowerCentralSeries_eq_bot E.grid z = g) ∧
        ∃ U : E.Niltest w, U.UnitIntervalValued ∧ U.ComplexityLE ((p + 2) ^ C) ∧
          ∀ x : σ → ℤ, U.eval x = T.eval x := by
  obtain ⟨A, _, hrebase⟩ := exists_controlled_central_rebase
  obtain ⟨B, _, hcover⟩ := exists_controlled_integral_coordinates s
  let Q : Polynomial ℕ := (Polynomial.X + 2) ^ A + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    (Q + (Q + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ d _ _ _ _ D w T p hp hT hpositive
  obtain ⟨F, H, hH, hmono, hcentral, hweights, hpA, hF, htests⟩ := hrebase D hp hT.1
  let U₀ := F.rebaseNiltest H hH T
  have hU₀ : U₀.ComplexityLE ((p + 2) ^ A) := htests T hT
  let q₀ : ℝ := (p + 2) ^ A
  let q : ℝ := q₀ + 4
  let Hc := ⌈Real.exp q₀⌉₊
  have hq₀ : 0 ≤ q₀ := by dsimp [q₀]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₀q : q₀ ≤ q := by dsimp [q]; linarith
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hlp : ((4 * F.grid : ℕ) : ℝ) ≤ Real.exp q := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ 4 * Real.exp q₀ := mul_le_mul_of_nonneg_left hF.2.1 (by norm_num)
      _ ≤ Real.exp 4 * Real.exp q₀ := mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
      _ = Real.exp q := by rw [← Real.exp_add]; congr 1; dsimp [q]; ring
  have hHcp : (Hc : ℝ) ≤ Real.exp q :=
    (ceil_exp_le_exp_add_one hq₀).trans (Real.exp_le_exp.mpr (by dsimp [q]; linarith))
  have hdivgrid : F.grid ∣ 4 * F.grid := dvd_mul_left _ _
  have hinner : scaledIntegerGrid (4 * F.grid) ⊆ bchSubgroupCoordinates F.basis D.lattice :=
    (scaledIntegerGrid_subset_of_dvd hdivgrid).trans F.inner
  have houter : bchSubgroupCoordinates F.basis D.lattice ⊆ denominatorGrid (4 * F.grid) :=
    F.outer.trans (denominatorGrid_subset_of_dvd hdivgrid)
  obtain ⟨m, Λ, hm, hdiv, hmb, hΛ, hfinite, hcoords, hordered⟩ :=
    hcover F.basis hcentral D.filtration.lowerCentralSeries_eq_bot D.lattice
      (4 * F.grid) Hc q (Nat.mul_pos (by decide) F.grid_pos)
      (fun i j k => rationalHeightLE_ceil_exp (hF.2.2.1 i j k)) hinner houter hq
      (hF.1.trans hq₀q) hHcp hlp
  have hm4 : 4 ≤ m := by
    have hn := F.grid_pos
    have hle : 4 * F.grid ≤ m := Nat.le_of_dvd hm hdiv
    omega
  have hin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates F.model.basis Λ := hcoords.symm.le
  have hout : bchSubgroupCoordinates F.model.basis Λ ⊆ denominatorGrid m := by
    change bchSubgroupCoordinates F.basis Λ ⊆ denominatorGrid m
    rw [hcoords]
    exact fun _ hx => scaledIntegerGrid_mem_denominatorGrid m m hx
  let E := F.model.withLattice Λ m hm hin hout
  let U : E.Niltest w := U₀.onSublattice Λ m hm hin hout hΛ
  have hcost : q + (q + B) ^ B ≤ (p + 2) ^ C := by
    simpa [Q, q, q₀, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + 2) ^ C := (le_add_of_nonneg_right (by positivity)).trans hcost
  have hBC : (q + B) ^ B ≤ (p + 2) ^ C := (le_add_of_nonneg_left hq).trans hcost
  have hE : E.GeometryComplexityLE ((p + 2) ^ C) :=
    F.model.withLattice_geometry Λ m hm hin hout hF (hq₀q.trans hqC)
      (hmb.trans (Real.exp_le_exp.mpr hBC))
  refine ⟨E, F.weight, rfl, hmono, hcentral, hweights, F.layers, hm4, hΛ, hfinite,
    hcoords, hordered, U, ?_, ?_, ?_⟩
  · exact U₀.onSublattice_unit_interval Λ m hm hin hout hΛ hpositive
  · exact U₀.onSublattice_complexity Λ m hm hin hout hΛ (hU₀.mono (hq₀q.trans hqC)) hE
  · intro x
    rfl

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.IntegralScoredKernel
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal BigOperators

theorem exists_scored_native_chart (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ X L : Type*} [Fintype X]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ} (T : D.Niltest w)
      (a : X → ℝ) (u : X → σ → ℤ) {p : ℝ},
      0 ≤ p → T.ComplexityLE p → T.UnitIntervalValued →
      Real.exp (-p) ≤ (𝔼 x, a x * (T.eval (u x)).re) →
      letI := D.metricSpace
      ∃ (r : ℝ≥0) (z : D.RealGroup) (phi : OpenPartialHomeomorph (Fin d → ℝ) D.Space),
        0 < r ∧ r ≤ 1 ∧ 1 / (r : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        (∀ i, |(D.basis.baseChange ℝ).repr z.coord i| ≤ Real.exp ((p + 2) ^ C)) ∧
        (∀ v, phi v = QuotientGroup.mk
          (z * (NilpotentLieBCHGroup.basisHomeomorph (D.basis.baseChange ℝ)).symm v)) ∧
        phi.source = {v | ∀ i, |v i| < (r : ℝ)} ∧
        ∃ U : D.Niltest w, U.orbit = T.orbit ∧ U.UnitIntervalValued ∧
          U.ComplexityLE ((p + 2) ^ C) ∧ HasCompactSupport U.observable ∧
          tsupport U.observable ⊆ phi.target ∧
          (Real.exp (-((p + 2) ^ C)) ≤ 𝔼 x, a x * (U.eval (u x)).re) ∧
          tsupport U.observable ⊆ phi '' Metric.closedBall 0 (3 * (r : ℝ) / 4) ∧
          ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
            LipschitzOnWith K phi phi.source := by
  obtain ⟨A, hA, hpartition⟩ := exists_native_chart_partition s
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    (Polynomial.X + (Polynomial.X + 2) ^ A + 4)
  refine ⟨C, hC, ?_⟩
  intro σ X L _ _ _ d _ _ _ _ D w T a u p hp hT hpositive hscore
  let := D.metricSpace
  obtain ⟨r, hr, hr1, hri, n, hn, hnb, centers, phi, hcenters, hphi, hsource,
    P, hP, f, hfrange, hfsum, hfsupport, hfLip, hfInner, K, hK, hForward⟩ := hpartition D hp hT.1
  let q : ℝ := (p + 2) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := le_power_budget hp (by omega)
  have hb : p + q + 4 ≤ (p + 2) ^ C := by
    simpa [q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + 2) ^ C := by linarith
  let point : X → D.Space := fun x => QuotientGroup.mk
    (D.filtration.realification.polynomialOrbitEval w (u x) T.orbit)
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, hj⟩ := exists_weighted_partition_score
    (fun x => a x * (T.eval (u x)).re) (fun j x => f j (point x))
    (fun x => hfsum (point x)) hscore
  let U := T.positiveLocalization hpositive (f j) (hfrange j) P (hfLip j)
  have hU : U.ComplexityLE ((p + 2) ^ C) :=
    (T.positiveLocalization_complexity hpositive (f j) (hfrange j) P (hfLip j)
      hq (hT.mono hpq) hP).mono (by linarith)
  have hsupp : tsupport U.observable ⊆ tsupport (f j) :=
    T.positiveLocalization_support hpositive (f j) (hfrange j) P (hfLip j)
  refine ⟨r, centers j, phi j, hr, hr1, hri.trans (Real.exp_le_exp.mpr hqC),
    fun i => (hcenters j i).trans (Real.exp_le_exp.mpr hqC), hphi j, hsource j,
    U, rfl, T.positiveLocalization_unit_interval hpositive (f j) (hfrange j) P (hfLip j),
    hU, (hfsupport j).1.of_isClosed_subset isClosed_closure hsupp,
    hsupp.trans (hfsupport j).2, ?_, hsupp.trans (hfInner j), K,
    hK.trans (Real.exp_le_exp.mpr hqC), hForward j⟩
  have hnj : (0 : ℝ) < n := by exact_mod_cast hn
  have hscoreU : Real.exp (-p) / n ≤ 𝔼 x, a x * (U.eval (u x)).re := by
    simpa only [Fintype.card_fin, U, Niltest.positiveLocalization_eval_re,
      point, mul_assoc] using hj
  calc
    _ ≤ Real.exp (-p - q) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-p) / Real.exp q := Real.exp_sub _ _
    _ ≤ Real.exp (-p) / n := div_le_div_of_nonneg_left (Real.exp_nonneg _) hnj hnb
    _ ≤ _ := hscoreU

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct NNReal BigOperators

theorem exists_integral_scored_chart (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ X L : Type*} [Fintype X]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ} (T : D.Niltest w)
      (a : X → ℝ) (u : X → σ → ℤ) {p : ℝ},
      0 ≤ p → T.ComplexityLE p → T.UnitIntervalValued →
      Real.exp (-p) ≤ (𝔼 x, a x * (T.eval (u x)).re) →
      ∃ (E : RationalFilteredNilmanifold L s (finrank ℚ L)) (omega : Fin (finrank ℚ L) → ℕ),
        E.filtration = D.filtration ∧ Monotone omega ∧ IsCentralLieBasis E.basis ∧
        (∀ i, 1 ≤ omega i ∧ omega i ≤ s) ∧
        (∀ k, E.filtration.layer k = Submodule.span ℚ (E.basis '' {i | k ≤ omega i})) ∧
        4 ≤ E.grid ∧ E.lattice ≤ D.lattice ∧ (E.lattice.subgroupOf D.lattice).FiniteIndex ∧
        bchSubgroupCoordinates E.basis E.lattice = scaledIntegerGrid E.grid ∧
        (∀ g ∈ E.lattice, ∃! z : Fin (finrank ℚ L) → ℤ,
          integralOrderedBasisProduct E.basis E.filtration.lowerCentralSeries_eq_bot E.grid z = g) ∧
        letI := E.metricSpace
        ∃ (r : ℝ≥0) (z : E.RealGroup)
          (phi : OpenPartialHomeomorph (Fin (finrank ℚ L) → ℝ) E.Space),
          0 < r ∧ r ≤ 1 ∧ 1 / (r : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
          (∀ i, |(E.basis.baseChange ℝ).repr z.coord i| ≤ Real.exp ((p + 2) ^ C)) ∧
          (∀ v, phi v = QuotientGroup.mk
            (z * (NilpotentLieBCHGroup.basisHomeomorph (E.basis.baseChange ℝ)).symm v)) ∧
          phi.source = {v | ∀ i, |v i| < (r : ℝ)} ∧
          ∃ V : E.Niltest w, V.UnitIntervalValued ∧ V.ComplexityLE ((p + 2) ^ C) ∧
            HasCompactSupport V.observable ∧ tsupport V.observable ⊆ phi.target ∧
            (Real.exp (-((p + 2) ^ C)) ≤ 𝔼 x, a x * (V.eval (u x)).re) ∧
            tsupport V.observable ⊆ phi '' Metric.closedBall 0 (3 * (r : ℝ) / 4) ∧
            ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
              LipschitzOnWith K phi phi.source := by
  obtain ⟨A, hA, hlift⟩ := exists_integral_central_niltest_lift s
  obtain ⟨B, hB, hchart⟩ := exists_scored_native_chart s
  let C := (A + 2) * B
  refine ⟨C, by dsimp [C]; nlinarith, ?_⟩
  intro σ X L _ _ _ d _ _ _ _ D w T a u p hp hT hpositive hscore
  obtain ⟨E, omega, hEF, hmono, hcentral, hweights, hlayers, hgrid, hsub, hfinite,
    hcoords, hordered, U, hUpositive, hU, heval⟩ := hlift D T hp hT hpositive
  let := E.metricSpace
  let q : ℝ := (p + 2) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := le_power_budget hp (by omega)
  have hscoreU : Real.exp (-q) ≤ 𝔼 x, a x * (U.eval (u x)).re := by
    simpa only [heval] using (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans hscore
  obtain ⟨r, z, phi, hr, hr1, hri, hz, hphi, hsource, V, _, hVpositive, hV,
    hcompact, hsupport, hscoreV, hinner, K, hK, hForward⟩ := hchart E U a u hq hU hUpositive hscoreU
  have hb : (q + 2) ^ B ≤ (p + 2) ^ C := shifted_power_budget_le hp A B
  have hexp := Real.exp_le_exp.mpr hb
  exact ⟨E, omega, hEF, hmono, hcentral, hweights, hlayers, hgrid, hsub, hfinite,
    hcoords, hordered, r, z, phi, hr, hr1, hri.trans hexp,
    fun i => (hz i).trans hexp, hphi, hsource, V, hVpositive, hV.mono hb,
    hcompact, hsupport, (Real.exp_le_exp.mpr (neg_le_neg hb)).trans hscoreV,
    hinner, K, hK.trans hexp, hForward⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct NNReal BigOperators

theorem exists_integral_scored_kernel (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ X L : Type*} [Fintype X]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ} (T : D.Niltest w)
      (a : X → ℝ) (u : X → σ → ℤ) {p : ℝ},
      0 ≤ p → T.ComplexityLE p → T.UnitIntervalValued →
      Real.exp (-p) ≤ (𝔼 x, a x * (T.eval (u x)).re) →
      ∃ (E : RationalFilteredNilmanifold L s (finrank ℚ L)) (omega : Fin (finrank ℚ L) → ℕ),
        E.filtration = D.filtration ∧ Monotone omega ∧ IsCentralLieBasis E.basis ∧
        (∀ i, 1 ≤ omega i ∧ omega i ≤ s) ∧
        (∀ k, E.filtration.layer k = Submodule.span ℚ (E.basis '' {i | k ≤ omega i})) ∧
        4 ≤ E.grid ∧ E.lattice ≤ D.lattice ∧ (E.lattice.subgroupOf D.lattice).FiniteIndex ∧
        bchSubgroupCoordinates E.basis E.lattice = scaledIntegerGrid E.grid ∧
        (∀ g ∈ E.lattice, ∃! z : Fin (finrank ℚ L) → ℤ,
          integralOrderedBasisProduct E.basis E.filtration.lowerCentralSeries_eq_bot E.grid z = g) ∧
        letI := E.metricSpace
        ∃ (r : ℝ≥0) (z : E.RealGroup)
          (phi : OpenPartialHomeomorph (Fin (finrank ℚ L) → ℝ) E.Space),
          0 < r ∧ r ≤ 1 ∧ 1 / (r : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
          (∀ i, |(E.basis.baseChange ℝ).repr z.coord i| ≤ Real.exp ((p + 2) ^ C)) ∧
          (∀ v, phi v = QuotientGroup.mk
            (z * (NilpotentLieBCHGroup.basisHomeomorph (E.basis.baseChange ℝ)).symm v)) ∧
          phi.source = {v | ∀ i, |v i| < (r : ℝ)} ∧
          ∃ V : E.Niltest w, V.UnitIntervalValued ∧ V.ComplexityLE ((p + 2) ^ C) ∧
            (Real.exp (-((p + 2) ^ C)) ≤ 𝔼 x, a x * (V.eval (u x)).re) ∧
            tsupport V.observable ⊆ phi '' Metric.closedBall 0 (3 * (r : ℝ) / 4) ∧
            ∃ Phi : PatchKernel (finrank ℚ L),
              Real.log (2 + (Phi.lip : ℝ)) ≤ (p + 2) ^ C ∧
              (∀ v, Phi.value v = chartCoordinateKernel phi (fun x => (V.observable x).re)
                ((E.grid : ℝ) • v)) ∧
              ∀ x ∈ phi.target,
                Phi.value (fun i => phi.symm x i / E.grid) = (V.observable x).re := by
  obtain ⟨A, _, hchart⟩ := exists_integral_scored_chart s
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    (3 * (Polynomial.X + 2) ^ A + 6)
  refine ⟨C, hC, ?_⟩
  intro σ X L _ _ _ d _ _ _ _ D w T a u p hp hT hpositive hscore
  obtain ⟨E, omega, hEF, hmono, hcentral, hweights, hlayers, hgrid, hsub, hfinite,
    hcoords, hordered, r, z, phi, hr, hr1, hri, hz, hphi, hsource,
    V, hVpositive, hV, _, _, hscoreV, hinner, K, hK, hForward⟩ :=
    hchart D T a u hp hT hpositive hscore
  let := E.metricSpace
  let q : ℝ := (p + 2) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hb : 3 * q + 6 ≤ (p + 2) ^ C := by
    simpa [q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + 2) ^ C := by linarith
  have hexp := Real.exp_le_exp.mpr hqC
  let Phi := V.chartKernel hVpositive phi K r hr hr1 hsource hinner hForward hgrid
  have hPhi : Real.log (2 + (Phi.lip : ℝ)) ≤ (p + 2) ^ C :=
    (V.chartKernel_log_bound hVpositive phi K r hr hr1 hsource hinner hForward hgrid
      hq hV hK hri).trans hb
  refine ⟨E, omega, hEF, hmono, hcentral, hweights, hlayers, hgrid, hsub, hfinite,
    hcoords, hordered, r, z, phi, hr, hr1, hri.trans hexp, fun i => (hz i).trans hexp,
    hphi, hsource, V, hVpositive, hV.mono hqC,
    (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans hscoreV, hinner, Phi, hPhi, ?_, ?_⟩
  · exact V.chartKernel_value hVpositive phi K r hr hr1 hsource hinner hForward hgrid
  · intro x hx
    exact V.chartKernel_recover hVpositive phi K r hr hr1 hsource hinner hForward hgrid hx

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ScoredCyclicPolynomialPatch
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct BigOperators

theorem exists_scored_native_polynomial_patch (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ X L : Type*} [Fintype X]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (T : D.Niltest (fun _ : σ => 1))
      (a : X → ℝ) (u : X → σ → ℤ) {p : ℝ},
      0 ≤ p → T.ComplexityLE p → T.UnitIntervalValued →
      Real.exp (-p) ≤ (𝔼 x, a x * (T.eval (u x)).re) →
      ∃ P : PolynomialPatch σ s (finrank ℚ L),
        (finrank ℚ L : ℝ) + Real.log (2 + (P.kernel.lip : ℝ)) ≤ (p + 2) ^ C ∧
        Real.exp (-((p + 2) ^ C)) ≤
          (𝔼 x, a x * P.value (fun j => (u x j : ℝ))) := by
  obtain ⟨C, hC, hkernel⟩ := exists_integral_scored_kernel s
  refine ⟨C + 1, by omega, ?_⟩
  intro σ X L _ _ _ d _ _ _ _ D T a u p hp hT hpositive hscore
  obtain ⟨E, omega, _, hmono, hcentral, hweights, hlayers, hgrid, _, _, hcoords,
    _, r, z, phi, hr, _, _, _, hphi, hsource, V, _, hV, hscoreV, hinner,
    Phi, hPhiCost, hPhi, _⟩ := hkernel D T a u hp hT hpositive hscore
  let := E.metricSpace
  let P := E.filtration.orderedPolynomialPatch E.basis omega hlayers
    (fun i => (hweights i).1) (fun i => (hweights i).2) hmono (E.grid : ℝ) z⁻¹ V.orbit Phi
  have hsupport : Function.support (fun x => (V.observable x).re) ⊆ phi.target := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := hinner (V.realObservable_tsupport (subset_closure hx))
    exact phi.map_source (closedBox_subset_chart_source phi hr hsource hv)
  have hvalue (v : σ → ℝ) : P.value v = (V.evalReal v).re := by
    let : MetricSpace (E.filtration.realification.Group ⧸
      E.lattice.map NilpotentLieBCHGroup.realificationHom) := E.metricSpace
    exact E.filtration.orderedPolynomialPatch_chart_value E.basis omega hlayers E.lattice
      hcentral (fun i => (hweights i).1) (fun i => (hweights i).2) hmono E.grid
      (by omega) hcoords z V.orbit phi hphi (fun x => (V.observable x).re) hsupport Phi hPhi v
  have heval (v : σ → ℤ) : P.value (fun j => (v j : ℝ)) = (V.eval v).re :=
    (hvalue _).trans (congrArg Complex.re (V.evalReal_integer v))
  have hpow : 0 ≤ (p + 2) ^ C := pow_nonneg (by linarith) C
  have hbudget : 2 * (p + 2) ^ C ≤ (p + 2) ^ (C + 1) := by
    rw [pow_succ]
    nlinarith
  refine ⟨P, ?_, ?_⟩
  · have hdim := hV.1.1
    change (finrank ℚ L : ℝ) ≤ (p + 2) ^ C at hdim
    change (finrank ℚ L : ℝ) + Real.log (2 + (Phi.lip : ℝ)) ≤ _
    linarith
  · have hmonoBudget : (p + 2) ^ C ≤ (p + 2) ^ (C + 1) := by linarith
    apply (Real.exp_le_exp.mpr (neg_le_neg hmonoBudget)).trans
    simpa only [heval] using hscoreV

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

universe u

theorem exists_scored_cyclic_patch (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {X : Type*} [Fintype X]
      (T : ZMod N → ℝ) (a : X → ℝ) (n : X → ZMod N) {p : ℝ},
      0 ≤ p → PositiveCyclicNiltest.{u} s N p T →
      Real.exp (-p) ≤ (𝔼 x, a x * T (n x)) →
      ∃ d : ℕ, ∃ P : PolynomialPatch Unit s d,
        (d : ℝ) + Real.log (2 + (P.kernel.lip : ℝ)) ≤ (p + 2) ^ C ∧
        Real.exp (-((p + 2) ^ C)) ≤ (𝔼 x, a x * P.value (fun _ => ((n x).val : ℝ))) := by
  obtain ⟨A, _, hconvert⟩ := RationalFilteredNilmanifold.exists_scored_native_polynomial_patch s
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    ((Polynomial.X + (Polynomial.X + 2) ^ 2 + 5) ^ A)
  refine ⟨C, hC, ?_⟩
  intro N _ X _ T a n p hp hT hscore
  rcases hT with @⟨L, lie, alg, t, dim, top, add, smul, t2, D, ht, U, hU, hUc, hUeval⟩
  let V := U.raiseStep ht
  let r := raisedNiltestBudget p
  have hpR : p ≤ r := le_raisedNiltestBudget p
  have hr : 0 ≤ r := hp.trans hpR
  have heval (x : X) : (V.eval (fun _ : Unit => ((n x).val : ℤ))).re = T (n x) := by
    dsimp only [V]
    rw [RationalFilteredNilmanifold.Niltest.raiseStep_eval]
    exact (hUeval (n x)).symm
  have hscoreV : Real.exp (-r) ≤ (𝔼 x, a x * (V.eval (fun _ : Unit => ((n x).val : ℤ))).re) := by
    apply (Real.exp_le_exp.mpr (neg_le_neg hpR)).trans
    simpa only [heval] using hscore
  obtain ⟨P, hcost, hscoreP⟩ := hconvert (D.raiseStep ht) V a
    (fun x _ => ((n x).val : ℤ)) hr (U.raiseStep_complexity ht hp hUc)
    (U.raiseStep_unit_interval ht hU) hscoreV
  have hb : (r + 2) ^ A ≤ (p + 2) ^ C := by
    have heq : r + 2 = p + (p + 2) ^ 2 + 5 := by
      dsimp only [r, raisedNiltestBudget]
      ring
    rw [heq]
    simpa [Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨_, P, hcost.trans hb, ?_⟩
  have hs := (Real.exp_le_exp.mpr (neg_le_neg hb)).trans hscoreP
  simpa only [Int.cast_natCast] using hs

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ScoredCRTWindowPatch
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

universe u

theorem exists_scored_windowed_crt_patch (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {J : Type*} [Fintype J] [DecidableEq J]
      (N : J → ℕ) [∀ j, NeZero (N j)] [NeZero (∏ j, N j)]
      (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))
      (T : ZMod (∏ j, N j) → ℝ) (w : RepresentativeWindow)
      (a : ((j : J) → ZMod (N j)) → ℝ) {p : ℝ},
      0 ≤ p → PositiveCyclicNiltest.{u} s (∏ j, N j) p T →
      Real.log (2 + (w.lip : ℝ)) ≤ p →
      Real.exp (-p) ≤ (𝔼 x, (a x * T ((ZMod.prodEquivPi N hN).symm x)) *
        w.value ((((ZMod.prodEquivPi N hN).symm x).val : ℝ) / (∏ j, N j : ℕ))) →
      ∃ d : ℕ, ∃ P : PolynomialPatch J s d,
        (d : ℝ) + Real.log (2 + (P.kernel.lip : ℝ)) ≤ (p + 2) ^ C ∧
        Real.exp (-((p + 2) ^ C)) ≤ (𝔼 x, a x * P.value (fun j => ((x j).val : ℝ))) := by
  obtain ⟨A, _, hconvert⟩ := exists_scored_cyclic_patch.{u} s
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    ((Polynomial.X + 2) ^ A + Polynomial.X + 1)
  refine ⟨C, hC, ?_⟩
  intro J _ _ N _ _ hN T w a p hp hT hw hscore
  let b := fun x : (j : J) → ZMod (N j) =>
    a x * w.value ((((ZMod.prodEquivPi N hN).symm x).val : ℝ) / (∏ j, N j : ℕ))
  have hscore' : Real.exp (-p) ≤ (𝔼 x, b x * T ((ZMod.prodEquivPi N hN).symm x)) := by
    have heq : (𝔼 x, b x * T ((ZMod.prodEquivPi N hN).symm x)) =
        (𝔼 x, (a x * T ((ZMod.prodEquivPi N hN).symm x)) *
          w.value ((((ZMod.prodEquivPi N hN).symm x).val : ℝ) / (∏ j, N j : ℕ))) := by
      apply Finset.expect_congr rfl
      intro x _
      dsimp only [b]
      ring
    rw [heq]
    exact hscore
  obtain ⟨d, Q, hQ, hscoreQ⟩ := hconvert T b (ZMod.prodEquivPi N hN).symm hp hT hscore'
  let P := w.composeCRTPatch N hN s hs Q
  have hcost : ((1 + d : ℕ) : ℝ) + Real.log (2 + (P.kernel.lip : ℝ)) ≤
      (p + 2) ^ A + p + 1 := w.composeCRTPatch_cost N hN s hs Q hQ hw
  have hb : (p + 2) ^ A + p + 1 ≤ (p + 2) ^ C := by
    simpa [Polynomial.eval₂_pow] using hbudget p hp
  have hsame : (𝔼 x, a x * P.value (fun j => ((x j).val : ℝ))) =
      (𝔼 x, b x * Q.value (fun _ => (((ZMod.prodEquivPi N hN).symm x).val : ℝ))) := by
    apply Finset.expect_congr rfl
    intro x _
    rw [show P.value (fun j => ((x j).val : ℝ)) = _ from
      w.composeCRTPatch_value_residues N hN s hs Q x]
    dsimp only [b]
    ring
  refine ⟨1 + d, P, hcost.trans hb, ?_⟩
  rw [hsame]
  exact (Real.exp_le_exp.mpr (neg_le_neg (show (p + 2) ^ A ≤ (p + 2) ^ C by linarith))).trans hscoreQ

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedEnormousProfileSupport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (j : Fin m) (i : Fin (n j)) (hσ1 : σ j ≤ 1)
variable (henormous : S.value ^ (layerTailDegree m + 1) < basisAxisScale (basis j) i)

theorem allocatedEnormousProfile_support
    (z : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (hz : z ∈ (allocatedEnormousProfilePMF B U basis hR hσ S j i hσ1 henormous).support) :
    affineProductProfile (allocatedIntegerProfileCenters B R j i)
      (allocatedIntegerProfileWidths B R σ j i)
      (fun e => (z e : ℝ) / allocatedIntegerProfileScales B U basis S j i e) ≠ 0 := by
  have hpos := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hz)
    (PMF.apply_ne_top _ _)
  rw [allocatedEnormousProfilePMF, coefficientPMF_apply] at hpos
  change 0 < affineProductProfile (allocatedIntegerProfileCenters B R j i)
      (allocatedIntegerProfileWidths B R σ j i)
      (fun e => (z e : ℝ) / allocatedIntegerProfileScales B U basis S j i e) / _ at hpos
  intro hzero
  rw [hzero, zero_div] at hpos
  exact (lt_irrefl 0) hpos

include hσ1 henormous in
theorem allocatedEnormousProfile_support_of_coordinate_support
    (z : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (hz : ∀ e, z e ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i e).support) :
    affineProductProfile (allocatedIntegerProfileCenters B R j i)
      (allocatedIntegerProfileWidths B R σ j i)
      (fun e => (z e : ℝ) / allocatedIntegerProfileScales B U basis S j i e) ≠ 0 := by
  classical
  let p := independentProductPMF (allocatedLayerIntegerPMFs B U basis hR hσ S j i)
  have hp : p = allocatedEnormousProfilePMF B U basis hR hσ S j i hσ1 henormous := by
    apply PMF.toMeasure_injective
    change (Measure.pi (fun e =>
      (allocatedLayerIntegerPMFs B U basis hR hσ S j i e).toMeasure)).toPMF.toMeasure = _
    rw [Measure.toPMF_toMeasure]
    exact allocatedEnormous_coefficient_law B U basis hR hσ S j i hσ1 henormous
  apply allocatedEnormousProfile_support B U basis hR hσ S j i hσ1 henormous z
  rw [← hp, PMF.mem_support_iff]
  change independentProductPMF _ z ≠ 0
  rw [independentProductPMF_apply]
  exact Finset.prod_ne_zero_iff.mpr (fun e _ => (PMF.mem_support_iff _ _).mp (hz e))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.PartitionedAffineLogEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators NNReal

noncomputable def canonicalAffineMinorLog (O α : Type*) [Fintype O] [Fintype α]
    (h : ℕ) (P E F : ℝ) : ℝ :=
  canonicalBooleanMinorLog O α h P E +
    (cubeMinorVariableCount O α h * cubeMinorDegree O h : ℕ) *
      (cubeMinorVariableCount O α h : ℝ) * F

 theorem canonicalAffineMinorLog_nonneg (O α : Type*) [Fintype O] [Fintype α]
    (h : ℕ) {P E F : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    0 ≤ canonicalAffineMinorLog O α h P E F :=
  add_nonneg (canonicalBooleanMinorLog_nonneg O α h hP hE) (by positivity)

 theorem canonicalAffineCubeMinorThreshold_inverse_le_exp (O α : Type*)
    [Fintype O] [Nonempty O] [Fintype α] [DecidableEq α]
    (h : ℕ) (hh : 0 < h) {c₀ δ η P E F : ℝ}
    (hc₀ : 0 < c₀) (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η)
    (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hcP : c₀⁻¹ ≤ Real.exp P) (hηE : η⁻¹ ≤ Real.exp E) (hδF : δ⁻¹ ≤ Real.exp F) :
    (canonicalAffineCubeMinorThreshold O α h c₀ δ η)⁻¹ ≤ Real.exp (canonicalAffineMinorLog O α h P E F) := by
  have hkpos := canonicalAffineCubeMinorThreshold_pos O α hh hc₀ hδ hη
  have hbasepos := canonicalCubeMinorThreshold_pos Unit O α hh hc₀ hη
  have hbase : (canonicalCubeMinorThreshold Unit O α h c₀ η)⁻¹ ≤
      Real.exp (canonicalBooleanMinorLog O α h P E) := by
    simpa only [Fintype.card_unique, canonicalBooleanMinorLog] using
      canonicalCubeMinorThreshold_inverse_le_exp Unit O α h hh hc₀ hη hP hE hcP hηE
  have hsame : canonicalAffineCubeMinorThreshold O α h c₀ 1 η =
      canonicalCubeMinorThreshold Unit O α h c₀ η := by
    simp only [canonicalAffineCubeMinorThreshold, canonicalCubeMinorThreshold,
      affineCubeMinorThreshold, cubeMinorThreshold, inv_one, one_pow, mul_one]
  have hlbase := Real.log_le_log (inv_pos.mpr hbasepos) hbase
  rw [Real.log_exp] at hlbase
  have hlδ := Real.log_le_log (inv_pos.mpr hδ) hδF
  rw [Real.log_exp] at hlδ
  have he := canonicalAffineCubeMinorThreshold_log_inv_relative O α hh hc₀ hδ hδone hη
  rw [hsame] at he
  have hb : Real.log (canonicalAffineCubeMinorThreshold O α h c₀ δ η)⁻¹ ≤
      canonicalAffineMinorLog O α h P E F := by
    apply he.trans
    exact add_le_add hlbase (mul_le_mul_of_nonneg_left hlδ (by positivity))
  simpa only [Real.exp_log (inv_pos.mpr hkpos)] using Real.exp_le_exp.mpr hb

noncomputable def jointAffineInverseLog {D α : Type*} [Fintype D] [Fintype α]
    {O : D → Type*} [∀ d, Fintype (O d)] (h : D → ℕ) (P E F : ℝ) : ℝ :=
  Fintype.card D + ∑ d, (F + productMinorInverseLog (Fintype.card (O d)) (Fintype.card α) (h d) P
    (canonicalAffineMinorLog (O d) α (h d) P E F))

 theorem jointAffineInverseLog_nonneg {D α : Type*} [Fintype D] [Fintype α]
    {O : D → Type*} [∀ d, Fintype (O d)] (h : D → ℕ) {P E F : ℝ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    0 ≤ jointAffineInverseLog (O := O) (α := α) h P E F := by
  apply add_nonneg (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro d _
  have hk := canonicalAffineMinorLog_nonneg (O d) α (h d) hP hE hF
  unfold productMinorInverseLog productMinorEntryLog
  positivity

 theorem jointAffineBooleanInverseBudget_le_exp {D α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    {O : D → Type*} [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (c₀ C η : D → ℝ)
    (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d) (hη : ∀ d, 0 < η d)
    {δ P E F : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hcP : ∀ d, (c₀ d)⁻¹ ≤ Real.exp P) (hCP : ∀ d, C d ≤ Real.exp P)
    (hηE : ∀ d, (η d)⁻¹ ≤ Real.exp E) (hδF : δ⁻¹ ≤ Real.exp F) :
    (jointAffineBooleanInverseBudget (O := O) (α := α) h C
      (fun d => canonicalAffineCubeMinorThreshold (O d) α (h d) (c₀ d) δ (η d)) δ : ℝ) ≤
      Real.exp (jointAffineInverseLog (O := O) (α := α) h P E F) := by
  unfold jointAffineBooleanInverseBudget jointAffineInverseLog
  rw [NNReal.coe_sum]
  apply sum_le_exp_card_add_sum
  · intro d
    have hk := canonicalAffineMinorLog_nonneg (O d) α (h d) hP hE hF
    unfold productMinorInverseLog productMinorEntryLog
    positivity
  · intro d
    apply coe_toNNReal_le_exp
    have hb := productMinorInverseBound_le_exp (Fintype.card (O d)) (Fintype.card α) (h d) (hC d)
      (canonicalAffineCubeMinorThreshold_pos (O d) α (hh d) (hc₀ d) hδ (hη d)) (hCP d)
      (canonicalAffineCubeMinorThreshold_inverse_le_exp (O d) α (h d) (hh d)
        (hc₀ d) hδ hδone (hη d) hP hE (hcP d) (hηE d) hδF)
    calc
      _ ≤ Real.exp F * Real.exp _ := mul_le_mul hδF hb
        (productMinorInverseBound_nonneg _ _ _ (hC d) zero_le_one
          (canonicalAffineCubeMinorThreshold_pos (O d) α (hh d) (hc₀ d) hδ (hη d)).le)
        (Real.exp_pos F).le
      _ = _ := (Real.exp_add _ _).symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def affineBooleanAxisWeightLog (B O α : Type*) [Fintype B] [Fintype O] [Fintype α]
    (h : ℕ) (P E F : ℝ) : ℝ :=
  (scalarCubeDerivativeLog (Fintype.card α) P+2*Fintype.card (B × Fin h)+E+1)+
  (Fintype.card (BlockParameter B (Fin h) α)+P+canonicalAffineMinorLog O α h P E F+
    productMinorDeterminantLog (Fintype.card (BlockParameter B (Fin h) α))
      (Fintype.card O) (Fintype.card α) h P)+1

noncomputable def jointAffineBooleanWeightLog {D α : Type*} [Fintype D] [Fintype α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) (P E F : ℝ) : ℝ :=
  Fintype.card D + ∑ d, affineBooleanAxisWeightLog (B d) (O d) α (h d) P E F

noncomputable def affineBooleanAxisWeightCost (B O α : Type*) [Fintype B] [Fintype O]
    [Fintype α] [DecidableEq α] (h : ℕ) (C : ℝ) (A T : ℝ≥0) (c₀ δ η : ℝ) : ℝ :=
  (∑ _i : B × Fin h, ((2*2^Fintype.card α : ℕ) : ℝ)*((Fintype.card α : ℝ)+1)^2*T/
    scalarCubeProductBoundaryRadius (B × Fin h) α (η/2))+
  (Fintype.card (BlockParameter B (Fin h) α) : ℝ)*
    ((A : ℝ)/canonicalAffineCubeMinorThreshold O α h c₀ δ η*
      productMinorDeterminantDerivativeBound (Fintype.card (BlockParameter B (Fin h) α))
        (Fintype.card O) (Fintype.card α) h C 1)

theorem affineBooleanAxisWeightLog_nonneg (B O α : Type*) [Fintype B] [Fintype O] [Fintype α]
    (h : ℕ) {P E F : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F) : 0 ≤ affineBooleanAxisWeightLog B O α h P E F := by
  have hk := canonicalAffineMinorLog_nonneg O α h hP hE hF
  unfold affineBooleanAxisWeightLog scalarCubeDerivativeLog scalarCubeBoundaryLog
    productMinorDeterminantLog productMinorPartialLog productMinorEntryLog
  positivity

theorem affineBooleanAxisWeightCost_le_exp (B O α : Type*) [Fintype B] [Fintype O] [Nonempty O]
    [Fintype α] [DecidableEq α] (h : ℕ) (hh : 0 < h) {C c₀ δ η P E F : ℝ}
    (hC : 0 ≤ C) (hc₀ : 0 < c₀) (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η) (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hCP : C ≤ Real.exp P) (hcP : c₀⁻¹ ≤ Real.exp P) (hηE : η⁻¹ ≤ Real.exp E) (hδF : δ⁻¹ ≤ Real.exp F)
    (A T : ℝ≥0) (hAP : (A : ℝ) ≤ Real.exp P) (hTP : (T : ℝ) ≤ Real.exp P) :
    affineBooleanAxisWeightCost B O α h C A T c₀ δ η ≤ Real.exp (affineBooleanAxisWeightLog B O α h P E F) := by
  let n := Fintype.card (BlockParameter B (Fin h) α)
  let k := Fintype.card (B × Fin h)
  let b := scalarCubeDerivativeLog (Fintype.card α) P+2*k+E+1
  let m := (n : ℝ)+P+canonicalAffineMinorLog O α h P E F+
    productMinorDeterminantLog n (Fintype.card O) (Fintype.card α) h P
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hhη : (η/2)⁻¹ ≤ Real.exp (E+1) := by
    calc
      _ = 2*η⁻¹ := by rw [inv_div, div_eq_mul_inv]
      _ ≤ Real.exp 1*Real.exp E := by gcongr
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hk : (k : ℝ)+1 ≤ Real.exp k := Real.add_one_le_exp _
  have hd := scalarCubeProductDerivativeConstant_le_exp α T hTP
  have hd0 : 0 ≤ scalarCubeProductDerivativeConstant α T := by
    unfold scalarCubeProductDerivativeConstant
    have := (scalarCubeBoundaryConstant_pos α).le
    positivity
  have hb : (∑ _i : B × Fin h, ((2*2^Fintype.card α : ℕ) : ℝ)*((Fintype.card α : ℝ)+1)^2*T/
      scalarCubeProductBoundaryRadius (B × Fin h) α (η/2)) ≤ Real.exp b := by
    apply (scalarCubeProductBoundaryRadius_derivative (B × Fin h) α T (half_pos hη)).trans
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp (scalarCubeDerivativeLog (Fintype.card α) P)*(Real.exp k)^2*Real.exp (E+1) := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [b]; ring
  have hκ : (canonicalAffineCubeMinorThreshold O α h c₀ δ η)⁻¹ ≤
      Real.exp (canonicalAffineMinorLog O α h P E F) := by
    simpa using
      canonicalAffineCubeMinorThreshold_inverse_le_exp O α h hh hc₀ hδ hδone hη hP hE hcP hηE hδF
  have hκ0 := canonicalAffineCubeMinorThreshold_pos O α hh hc₀ hδ hη
  have hdet := productMinorDeterminantDerivativeBound_le_exp n (Fintype.card O) (Fintype.card α) h hC hP hCP
  have hdet0 := productMinorDeterminantDerivativeBound_nonneg n (Fintype.card O) (Fintype.card α) h hC zero_le_one
  have hn : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  have hm : (n : ℝ)*((A : ℝ)/canonicalAffineCubeMinorThreshold O α h c₀ δ η*
      productMinorDeterminantDerivativeBound n (Fintype.card O) (Fintype.card α) h C 1) ≤ Real.exp m := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp n*(Real.exp P*Real.exp (canonicalAffineMinorLog O α h P E F)*
          Real.exp (productMinorDeterminantLog n (Fintype.card O) (Fintype.card α) h P)) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [m]; ring
  have hb0 : 0 ≤ b := by dsimp [b, scalarCubeDerivativeLog, scalarCubeBoundaryLog]; positivity
  have hm0 : 0 ≤ m := by
    have := canonicalAffineMinorLog_nonneg O α h hP hE hF
    dsimp [m, productMinorDeterminantLog, productMinorPartialLog, productMinorEntryLog]
    positivity
  exact add_le_exp_add_one hb0 hm0 hb hm

theorem jointAffineBooleanWeightLog_nonneg {D α : Type*} [Fintype D] [Fintype α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) {P E F : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    0 ≤ jointAffineBooleanWeightLog (B := B) (O := O) (α := α) h P E F :=
  add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun d _ => affineBooleanAxisWeightLog_nonneg (B d) (O d) α (h d) hP hE hF))

theorem jointAffineBooleanWeightBudget_canonical_le_exp {D α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (c₀ C η : D → ℝ)
    (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d) (hη : ∀ d, 0 < η d)
    {δ P E F : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hcP : ∀ d, (c₀ d)⁻¹ ≤ Real.exp P) (hCP : ∀ d, C d ≤ Real.exp P)
    (hηE : ∀ d, (η d)⁻¹ ≤ Real.exp E) (hδF : δ⁻¹ ≤ Real.exp F) (A T : ℝ≥0)
    (hAP : (A : ℝ) ≤ Real.exp P) (hTP : (T : ℝ) ≤ Real.exp P) :
    jointBooleanWeightBudget (B := B) (O := O) (α := α) h C A T
      (fun d _ => scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d/2))
      (fun d => canonicalAffineCubeMinorThreshold (O d) α (h d) (c₀ d) δ (η d)) ≤
      Real.exp (jointAffineBooleanWeightLog (B := B) (O := O) (α := α) h P E F) := by
  change (∑ d, affineBooleanAxisWeightCost (B d) (O d) α (h d) (C d) A T (c₀ d) δ (η d)) ≤
    Real.exp ((Fintype.card D : ℝ)+∑ d, affineBooleanAxisWeightLog (B d) (O d) α (h d) P E F)
  exact sum_le_exp_card_add_sum
    (fun d => affineBooleanAxisWeightCost (B d) (O d) α (h d) (C d) A T (c₀ d) δ (η d))
    (fun d => affineBooleanAxisWeightLog (B d) (O d) α (h d) P E F)
    (fun d => affineBooleanAxisWeightLog_nonneg (B d) (O d) α (h d) hP hE hF)
    (fun d => affineBooleanAxisWeightCost_le_exp (B d) (O d) α (h d) (hh d)
      (hC d) (hc₀ d) hδ hδone (hη d) hP hE hF (hCP d) (hcP d) (hηE d) hδF A T hAP hTP)

end Erdos3

end

section

namespace Erdos3

section Definitions
variable {A : Type*} [Semiring A]
def affineMinorVariableEnvelope (D : A) : A := D * (D * (D + 1))
def affineMinorDegreeEnvelope (D : A) : A := 1 + D * D
def affineMinorConstantEnvelope (D : A) : A :=
  D * D * (D + 1)^2 + 3 * affineMinorVariableEnvelope D +
    (affineMinorDegreeEnvelope D + 1) +
    affineMinorDegreeEnvelope D * (8 + (affineMinorDegreeEnvelope D + 1))
def affineMinorLogEnvelope (D P E F : A) : A :=
  affineMinorVariableEnvelope D * affineMinorDegreeEnvelope D + D * P + 2 +
    affineMinorVariableEnvelope D * affineMinorDegreeEnvelope D *
      (affineMinorConstantEnvelope D + 1 + E + 2) +
    affineMinorVariableEnvelope D * affineMinorDegreeEnvelope D * affineMinorVariableEnvelope D * F
end Definitions

 theorem affineMinorVariableEnvelope_nonneg {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ affineMinorVariableEnvelope D := by unfold affineMinorVariableEnvelope; positivity
 theorem affineMinorDegreeEnvelope_nonneg {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ affineMinorDegreeEnvelope D := by unfold affineMinorDegreeEnvelope; positivity
 theorem affineMinorConstantEnvelope_nonneg {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ affineMinorConstantEnvelope D := by
  have := affineMinorVariableEnvelope_nonneg hD
  have := affineMinorDegreeEnvelope_nonneg hD
  unfold affineMinorConstantEnvelope
  positivity
 theorem affineMinorLogEnvelope_nonneg {D P E F : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    0 ≤ affineMinorLogEnvelope D P E F := by
  have := affineMinorVariableEnvelope_nonneg hD
  have := affineMinorDegreeEnvelope_nonneg hD
  have := affineMinorConstantEnvelope_nonneg hD
  unfold affineMinorLogEnvelope
  positivity

 theorem cubeMinor_counts_le_envelope (O α : Type*) [Fintype O] [Fintype α]
    (h : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hO : (Fintype.card O : ℝ) ≤ D) (hα : (Fintype.card α : ℝ) ≤ D) (hh : (h : ℝ) ≤ D) :
    (cubeMinorVariableCount O α h : ℝ) ≤ affineMinorVariableEnvelope D ∧
    (cubeMinorDegree O h : ℝ) ≤ affineMinorDegreeEnvelope D := by
  constructor
  · simp only [cubeMinorVariableCount, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      affineMinorVariableEnvelope]
    gcongr
  · have hs : ((h - 1 : ℕ) : ℝ) ≤ D := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hh
    simp only [cubeMinorDegree, Nat.cast_max, Nat.cast_one, Nat.cast_mul, affineMinorDegreeEnvelope]
    apply max_le
    · nlinarith [sq_nonneg D]
    · exact (mul_le_mul hO hs (Nat.cast_nonneg _) hD).trans (by linarith)

 theorem canonicalAffineMinorLog_le_envelope (O α : Type*) [Fintype O] [Fintype α]
    (h : ℕ) {D P E F : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hO : (Fintype.card O : ℝ) ≤ D) (hα : (Fintype.card α : ℝ) ≤ D) (hh : (h : ℝ) ≤ D) :
    canonicalAffineMinorLog O α h P E F ≤ affineMinorLogEnvelope D P E F := by
  obtain ⟨hN, hd⟩ := cubeMinor_counts_le_envelope O α h hD hO hα hh
  have hN0 := affineMinorVariableEnvelope_nonneg hD
  have hd0 := affineMinorDegreeEnvelope_nonneg hD
  have hC0 := affineMinorConstantEnvelope_nonneg hD
  have hC : cubeMinorConstantLog (Fintype.card O) (Fintype.card α) h
      (cubeMinorVariableCount O α h) (cubeMinorDegree O h) ≤ affineMinorConstantEnvelope D := by
    unfold cubeMinorConstantLog affineMinorConstantEnvelope
    gcongr
  have hCold : 0 ≤ cubeMinorConstantLog (Fintype.card O) (Fintype.card α) h
      (cubeMinorVariableCount O α h) (cubeMinorDegree O h) := by
    unfold cubeMinorConstantLog
    positivity
  unfold canonicalAffineMinorLog canonicalBooleanMinorLog cubeMinorThresholdLog cubeMinorScaleLog
    affineMinorLogEnvelope
  push_cast
  gcongr

end Erdos3

end

section

namespace Erdos3
open scoped NNReal

variable {D α : Type*} [Fintype D] [Fintype α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]

noncomputable def jointAffineTranslationLog (h : D → ℕ) (P E F : ℝ) : ℝ :=
  Fintype.card (Σ d, O d) + Fintype.card (JointBlockParameter B h α) +
    3 * jointAffineInverseLog (O := O) (α := α) h P E F +
    jointBooleanDerivativeLog (B := B) (O := O) (α := α) h P +
    jointAffineBooleanWeightLog (B := B) (O := O) (α := α) h P E F + 1

noncomputable def jointAffinePerturbationLog (h : D → ℕ) (P E F : ℝ) : ℝ :=
  Fintype.card (JointBlockParameter B h α) +
    3 * jointAffineInverseLog (O := O) (α := α) h P E F +
    jointBooleanDerivativeLog (B := B) (O := O) (α := α) h P +
    jointAffineBooleanWeightLog (B := B) (O := O) (α := α) h P E F + 6

 theorem jointAffineDivergence_le_exp [DecidableEq D] [DecidableEq α]
    [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (c₀ C η : D → ℝ)
    (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d) (hη : ∀ d, 0 < η d)
    {δ P E F : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hcP : ∀ d, (c₀ d)⁻¹ ≤ Real.exp P) (hCP : ∀ d, C d ≤ Real.exp P)
    (hηE : ∀ d, (η d)⁻¹ ≤ Real.exp E) (hδF : δ⁻¹ ≤ Real.exp F) (A T : ℝ≥0)
    (hAP : (A : ℝ) ≤ Real.exp P) (hTP : (T : ℝ) ≤ Real.exp P) :
    let r := fun d (_ : B d × Fin (h d)) => scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2)
    let κ := fun d => canonicalAffineCubeMinorThreshold (O d) α (h d) (c₀ d) δ (η d)
    let K := jointAffineBooleanInverseBudget (O := O) (α := α) h C κ δ
    let H := jointBooleanDerivativeBudget (B := B) (O := O) (α := α) h C
    (jointAffineBooleanTranslationBudget (O := O) (α := α) C A T r κ K H : ℝ) ≤
      Real.exp (jointAffineTranslationLog (B := B) (O := O) (α := α) h P E F) ∧
    jointAffineBooleanErrorBudget (O := O) (α := α) h C κ A T r δ ≤
      Real.exp (jointAffinePerturbationLog (B := B) (O := O) (α := α) h P E F) := by
  intro r κ K H
  have hK := jointAffineBooleanInverseBudget_le_exp (O := O) (α := α)
    h hh c₀ C η hc₀ hC hη hδ hδone hP hE hF hcP hCP hηE hδF
  have hH := jointBooleanDerivativeBudget_le_exp (B := B) (O := O) (α := α) h C hC hP hCP
  have hS := jointAffineBooleanWeightBudget_canonical_le_exp (B := B) (O := O) (α := α)
    h hh c₀ C η hc₀ hC hη hδ hδone hP hE hF hcP hCP hηE hδF A T hAP hTP
  have hS0 := jointBooleanWeightBudget_nonneg (B := B) (O := O) (α := α) h C hC A T r
    (fun d _ => (scalarCubeProductBoundaryRadius_pos (B d × Fin (h d)) α (half_pos (hη d))).le)
    κ (fun d => (canonicalAffineCubeMinorThreshold_pos (O d) α (hh d) (hc₀ d) hδ (hη d)).le)
  have hKL := jointAffineInverseLog_nonneg (O := O) (α := α) h hP hE hF
  have hHL := jointBooleanDerivativeLog_nonneg (B := B) (O := O) (α := α) h hP
  have hSL := jointAffineBooleanWeightLog_nonneg (B := B) (O := O) (α := α) h hP hE hF
  constructor
  · have he := translationDivergence_le_exp (Fintype.card (Σ d, O d))
      (Fintype.card (JointBlockParameter B h α)) K.coe_nonneg H.coe_nonneg hS0
      hKL hHL hSL hK hH hS
    simpa only [jointAffineTranslationLog, Nat.cast_add, jointAffineBooleanTranslationBudget, NNReal.coe_mul, NNReal.coe_add,
      NNReal.coe_natCast, NNReal.coe_pow, Real.coe_toNNReal _ hS0] using he
  · exact perturbationDivergence_le_exp (Fintype.card (JointBlockParameter B h α))
      K.coe_nonneg H.coe_nonneg hS0 hKL hHL hSL hK hH hS

end Erdos3

end

section

namespace Erdos3

section Definitions
variable {A : Type*} [Semiring A]
def affineInverseAxisEnvelope (D P E F : A) : A :=
  F + (D + D^2 + D * (P + D + D * D) + affineMinorLogEnvelope D P E F)

def affineDerivativeAxisEnvelope (D P : A) : A :=
  affineMinorVariableEnvelope D + D + (P + 2 * D + D * D)

def affineWeightAxisEnvelope (D P E F : A) : A :=
  (P + 3 * D + 1 + ((D + 1)^2 + 2 * D + 2) + 2 * (D * D) + E + 1) +
    (affineMinorVariableEnvelope D + P + affineMinorLogEnvelope D P E F +
      (affineMinorVariableEnvelope D + D^2 + D + (P + 2 * D + D * D) +
        D * (P + D + D * D + 1))) + 1
end Definitions

 theorem affineInverseAxisEnvelope_nonneg {D P E F : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    0 ≤ affineInverseAxisEnvelope D P E F := by
  have := affineMinorLogEnvelope_nonneg hD hP hE hF
  unfold affineInverseAxisEnvelope
  positivity
 theorem affineDerivativeAxisEnvelope_nonneg {D P : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) :
    0 ≤ affineDerivativeAxisEnvelope D P := by
  have := affineMinorVariableEnvelope_nonneg hD
  unfold affineDerivativeAxisEnvelope
  positivity
 theorem affineWeightAxisEnvelope_nonneg {D P E F : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    0 ≤ affineWeightAxisEnvelope D P E F := by
  have := affineMinorLogEnvelope_nonneg hD hP hE hF
  have := affineMinorVariableEnvelope_nonneg hD
  unfold affineWeightAxisEnvelope
  positivity

 theorem affineBlockParameter_card_le (B α : Type*) [Fintype B] [Fintype α]
    (h : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hB : (Fintype.card B : ℝ) ≤ D) (hα : (Fintype.card α : ℝ) ≤ D) (hh : (h : ℝ) ≤ D) :
    (Fintype.card (BlockParameter B (Fin h) α) : ℝ) ≤ affineMinorVariableEnvelope D := by
  simp only [BlockParameter, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, affineMinorVariableEnvelope]
  gcongr

 theorem affineInverseAxisLog_le_envelope (O α : Type*) [Fintype O] [Fintype α]
    (h : ℕ) {D P E F : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hO : (Fintype.card O : ℝ) ≤ D) (hα : (Fintype.card α : ℝ) ≤ D) (hh : (h : ℝ) ≤ D) :
    F + productMinorInverseLog (Fintype.card O) (Fintype.card α) h P
      (canonicalAffineMinorLog O α h P E F) ≤ affineInverseAxisEnvelope D P E F := by
  have hminor := canonicalAffineMinorLog_le_envelope O α h hD hP hE hF hO hα hh
  have hj : ((Fintype.card O - 1 : ℕ) : ℝ) ≤ D := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hO
  unfold productMinorInverseLog productMinorEntryLog affineInverseAxisEnvelope
  gcongr

 theorem affineDerivativeAxisLog_le_envelope (B O α : Type*) [Fintype B] [Fintype O] [Fintype α]
    (h : ℕ) {D P : ℝ} (hD : 0 ≤ D)
    (hB : (Fintype.card B : ℝ) ≤ D) (hO : (Fintype.card O : ℝ) ≤ D)
    (hα : (Fintype.card α : ℝ) ≤ D) (hh : (h : ℝ) ≤ D) :
    productMinorDerivativeLog (Fintype.card (BlockParameter B (Fin h) α))
      (Fintype.card O) (Fintype.card α) h P ≤ affineDerivativeAxisEnvelope D P := by
  have hn := affineBlockParameter_card_le B α h hD hB hα hh
  unfold productMinorDerivativeLog productMinorPartialLog affineDerivativeAxisEnvelope
  gcongr

 theorem affineWeightAxisLog_le_envelope (B O α : Type*) [Fintype B] [Fintype O] [Fintype α]
    (h : ℕ) {D P E F : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hB : (Fintype.card B : ℝ) ≤ D) (hO : (Fintype.card O : ℝ) ≤ D)
    (hα : (Fintype.card α : ℝ) ≤ D) (hh : (h : ℝ) ≤ D) :
    affineBooleanAxisWeightLog B O α h P E F ≤ affineWeightAxisEnvelope D P E F := by
  have hn := affineBlockParameter_card_le B α h hD hB hα hh
  have hminor := canonicalAffineMinorLog_le_envelope O α h hD hP hE hF hO hα hh
  have hbh : (Fintype.card (B × Fin h) : ℝ) ≤ D * D := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact mul_le_mul hB hh (Nat.cast_nonneg _) hD
  unfold affineBooleanAxisWeightLog affineWeightAxisEnvelope scalarCubeDerivativeLog scalarCubeBoundaryLog
    productMinorDeterminantLog productMinorPartialLog productMinorEntryLog
  gcongr

end Erdos3

end

section

namespace Erdos3
open scoped NNReal

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]

noncomputable def jointAffineSourceInputLog (h : D → ℕ) (P E F : ℝ) : ℝ :=
  jointAffineTranslationLog (B := B) (O := O) (α := α) h P E F +
    jointAffinePerturbationLog (B := B) (O := O) (α := α) h P E F +
    jointAffineInverseLog (O := O) (α := α) h P E F + Fintype.card (Σ d, O d) + E + 4

 theorem jointAffineSourceScales_log_bounds (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (A T : ℝ≥0) {δ ε P E F : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : 0 < ε) (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hcP : ∀ d, (c₀ d)⁻¹ ≤ Real.exp P) (hCP : ∀ d, C d ≤ Real.exp P)
    (hAP : (A : ℝ) ≤ Real.exp P) (hTP : (T : ℝ) ≤ Real.exp P)
    (hηE : (ε / (12 * ((Fintype.card D : ℝ) + 1)))⁻¹ ≤ Real.exp E)
    (hεE : (ε / 3)⁻¹ ≤ Real.exp E) (hδF : δ⁻¹ ≤ Real.exp F) :
    let Qlog := jointAffineSourceInputLog (B := B) (O := O) (α := α) h P E F
    0 ≤ Qlog ∧
    (jointAffineSourceRadius (B := B) (O := O) (α := α) h c₀ C A T δ ε)⁻¹ ≤ Real.exp (2 * Qlog + 2) ∧
    Real.log (jointAffineSourceTolerance (B := B) (O := O) (α := α) h c₀ C A T δ ε)⁻¹ ≤
      Real.log 16 + 6 * Qlog := by
  intro Qlog
  let η : D → ℝ := fun _ => ε / (12 * ((Fintype.card D : ℝ) + 1))
  have hη : ∀ d, 0 < η d := fun _ => div_pos hε (by positivity)
  let r := jointAffineSourceBoundaryRadius (B := B) (α := α) h ε
  let κ := jointAffineSourceMinorThreshold (O := O) (α := α) h c₀ δ ε
  let K := jointAffineBooleanInverseBudget (O := O) (α := α) h C κ δ
  let H := jointBooleanDerivativeBudget (B := B) (O := O) (α := α) h C
  let Q := jointAffineBooleanErrorBudget (O := O) (α := α) h C κ A T r δ
  let L := jointAffineBooleanTranslationBudget (O := O) (α := α) C A T r κ K H
  have hdiv := jointAffineDivergence_le_exp (B := B) (O := O) (α := α) h hh c₀ C η hc₀ hC hη
    hδ hδone hP hE hF hcP hCP (fun _ => hηE) hδF A T hAP hTP
  have hk := jointAffineBooleanInverseBudget_le_exp (O := O) (α := α) h hh c₀ C η hc₀ hC hη
    hδ hδone hP hE hF hcP hCP (fun _ => hηE) hδF
  have hKL := jointAffineInverseLog_nonneg (O := O) (α := α) h hP hE hF
  have hHL := jointBooleanDerivativeLog_nonneg (B := B) (O := O) (α := α) h hP
  have hSL := jointAffineBooleanWeightLog_nonneg (B := B) (O := O) (α := α) h hP hE hF
  have hLL : 0 ≤ jointAffineTranslationLog (B := B) (O := O) (α := α) h P E F := by
    unfold jointAffineTranslationLog
    positivity
  have hQL : 0 ≤ jointAffinePerturbationLog (B := B) (O := O) (α := α) h P E F := by
    unfold jointAffinePerturbationLog
    positivity
  have hQlog : 0 ≤ Qlog := by dsimp [Qlog, jointAffineSourceInputLog]; positivity
  have hLlog : jointAffineTranslationLog (B := B) (O := O) (α := α) h P E F ≤ Qlog := by
    dsimp [Qlog, jointAffineSourceInputLog]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Σ d, O d))]
  have hKlog : jointAffineInverseLog (O := O) (α := α) h P E F + 1 ≤ Qlog := by
    dsimp [Qlog, jointAffineSourceInputLog]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Σ d, O d))]
  have hQlog' : jointAffinePerturbationLog (B := B) (O := O) (α := α) h P E F + 1 ≤ Qlog := by
    dsimp [Qlog, jointAffineSourceInputLog]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Σ d, O d))]
  have hElog : E ≤ Qlog := by
    dsimp [Qlog, jointAffineSourceInputLog]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Σ d, O d))]
  have hnlog : (Fintype.card (Σ d, O d) : ℝ) ≤ Qlog := by
    dsimp [Qlog, jointAffineSourceInputLog]; linarith
  have honeLog : 1 ≤ Qlog := by
    dsimp [Qlog, jointAffineSourceInputLog]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Σ d, O d))]
  have hLexp : (L : ℝ) ≤ Real.exp Qlog := hdiv.1.trans (Real.exp_le_exp.mpr hLlog)
  have hKexp : 1 + (K : ℝ) ≤ Real.exp Qlog :=
    (one_add_le_exp_succ hKL hk).trans (Real.exp_le_exp.mpr hKlog)
  have hQexp : 1 + Q ≤ Real.exp Qlog :=
    (one_add_le_exp_succ hQL hdiv.2).trans (Real.exp_le_exp.mpr hQlog')
  have hτexp : (ε / 3)⁻¹ ≤ Real.exp Qlog := hεE.trans (Real.exp_le_exp.mpr hElog)
  have hS0 := jointBooleanWeightBudget_nonneg (B := B) (O := O) (α := α) h C hC A T r
    (fun d _ => (scalarCubeProductBoundaryRadius_pos _ _ (half_pos (hη d))).le)
    κ (fun d => (canonicalAffineCubeMinorThreshold_pos (O d) α (hh d) (hc₀ d) hδ (hη d)).le)
  have hQ : 0 ≤ Q := by dsimp [Q, jointAffineBooleanErrorBudget]; positivity
  refine ⟨hQlog, ?_, ?_⟩
  · have hε' : 0 < 2 * ε / 3 := by positivity
    have hε'exp : (2 * ε / 3)⁻¹ ≤ Real.exp Qlog :=
      (inv_anti₀ (by positivity : 0 < ε / 3) (by linarith : ε / 3 ≤ 2 * ε / 3)).trans hτexp
    have he := regularizationRadius_inverse_le_exp L.coe_nonneg hε' hQlog hLexp hε'exp
    have heq : jointAffineSourceRadius (B := B) (O := O) (α := α) h c₀ C A T δ ε =
        regularizationRadius L (2 * ε / 3) := by
      change min 1 (ε / (3 * (1 + (L : ℝ)))) = min 1 ((2 * ε / 3) / (2 * (1 + (L : ℝ))))
      congr 1
      field_simp
    rwa [heq]
  · exact polynomialPerturbationScale_log_inv_le K.coe_nonneg zero_le_one hQ
      (by positivity : 0 < ε / 3) hQlog (Fintype.card (Σ d, O d)) hKexp
      ((by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) + 1 ≤ Real.exp 1).trans
        (Real.exp_le_exp.mpr honeLog)) hQexp
      ((Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr hnlog)) hτexp

end Erdos3

end

section

namespace Erdos3
open scoped NNReal

variable {D α Z : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  [Fintype Z] [DecidableEq Z]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]

omit [DecidableEq D] [∀ index, DecidableEq (B index)] [∀ index, DecidableEq (O index)] in
 theorem jointAffineSourceTolerance_pos (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (A T : ℝ≥0) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    0 < jointAffineSourceTolerance (B := B) (O := O) (α := α) h c₀ C A T δ ε := by
  let η : D → ℝ := fun _ => ε / (12 * ((Fintype.card D : ℝ) + 1))
  have hη : ∀ d, 0 < η d := fun _ => div_pos hε (by positivity)
  let r := jointAffineSourceBoundaryRadius (B := B) (α := α) h ε
  let κ := jointAffineSourceMinorThreshold (O := O) (α := α) h c₀ δ ε
  have hS0 := jointBooleanWeightBudget_nonneg (B := B) (O := O) (α := α) h C hC A T r
    (fun d _ => (scalarCubeProductBoundaryRadius_pos _ _ (half_pos (hη d))).le)
    κ (fun d => (canonicalAffineCubeMinorThreshold_pos (O d) α (hh d) (hc₀ d) hδ (hη d)).le)
  have hQ : 0 ≤ jointAffineBooleanErrorBudget (O := O) (α := α) h C κ A T r δ := by
    unfold jointAffineBooleanErrorBudget
    positivity
  exact (polynomialPerturbationScale_spec (NNReal.coe_nonneg _) zero_le_one hQ
    (by positivity : 0 < ε / 3) (Fintype.card (Σ d, O d))).1

omit [DecidableEq Z] in
 theorem jointAffineCoefficientTolerance_log_bound (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (A T : ℝ≥0) (degree : ℕ) {Csum Wsum δ ε P E F : ℝ}
    (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum) (hCsumP : Csum ≤ Real.exp P) (hWsumP : Wsum ≤ Real.exp P)
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : 0 < ε) (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hcP : ∀ d, (c₀ d)⁻¹ ≤ Real.exp P) (hCP : ∀ d, C d ≤ Real.exp P)
    (hAP : (A : ℝ) ≤ Real.exp P) (hTP : (T : ℝ) ≤ Real.exp P)
    (hηE : (ε / (12 * ((Fintype.card D : ℝ) + 1)))⁻¹ ≤ Real.exp E)
    (hεE : (ε / 3)⁻¹ ≤ Real.exp E) (hδF : δ⁻¹ ≤ Real.exp F) :
    Real.log (jointAffineCoefficientTolerance (Z := Z) (B := B) (O := O) (α := α)
      h c₀ C A T degree Csum Wsum δ ε)⁻¹ ≤
      Real.log 16 + 6 * jointAffineSourceInputLog (B := B) (O := O) (α := α) h P E F +
        booleanToleranceC2Log (B := B) (α := α) Z h degree P + 1 := by
  let t := jointAffineSourceTolerance (B := B) (O := O) (α := α) h c₀ C A T δ ε
  let M := booleanToleranceC2 (B := B) (α := α) Z h degree Csum Wsum
  have ht : 0 < t := jointAffineSourceTolerance_pos h hh c₀ C hc₀ hC A T hδ hε
  have hM : 0 ≤ M := polynomialC2BoxBudget_nonneg _ _
    (add_nonneg (booleanJetMassBudget_nonneg _ _ hCsum) (booleanJetMassBudget_nonneg _ _ hWsum))
  have hraw := (jointAffineSourceScales_log_bounds (B := B) (O := O) (α := α) h hh c₀ C hc₀ hC A T hδ hδone hε hP hE hF
    hcP hCP hAP hTP hηE hεE hδF).2.2
  have hMexp := booleanToleranceC2_le_exp (B := B) (α := α) Z h degree hCsum hWsum hP hCsumP hWsumP
  have hMlog := Real.log_le_log (by positivity : 0 < 1 + M)
    (one_add_le_exp_succ (booleanToleranceC2Log_nonneg (B := B) (α := α) Z h degree hP) hMexp)
  rw [Real.log_exp] at hMlog
  change Real.log (t / (1 + M))⁻¹ ≤ _
  rw [inv_div, div_eq_mul_inv, Real.log_mul (by positivity : (1 + M : ℝ) ≠ 0) (inv_ne_zero ht.ne')]
  linarith

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

section Definitions
variable {A : Type*} [Semiring A]
def jointAffineInverseEnvelope (D P E F : A) : A := D + D * affineInverseAxisEnvelope D P E F
def jointAffineDerivativeEnvelope (D P : A) : A := D + D * affineDerivativeAxisEnvelope D P
def jointAffineWeightEnvelope (D P E F : A) : A := D + D * affineWeightAxisEnvelope D P E F
def jointAffineSourceEnvelope (D P E F : A) : A :=
  let out := D * D
  let param := D * affineMinorVariableEnvelope D
  let inv := jointAffineInverseEnvelope D P E F
  let deriv := jointAffineDerivativeEnvelope D P
  let weight := jointAffineWeightEnvelope D P E F
  (out + param + 3 * inv + deriv + weight + 1) +
    (param + 3 * inv + deriv + weight + 6) + inv + out + E + 4
end Definitions

 theorem affineLog_sum_le {ι : Type*} [Fintype ι] (f : ι → ℝ) {D C : ℝ}
    (hD : (Fintype.card ι : ℝ) ≤ D) (hC : 0 ≤ C) (hf : ∀ i, f i ≤ C) :
    (∑ i, f i) ≤ D * C := by
  calc
    _ ≤ ∑ _i : ι, C := Finset.sum_le_sum (fun i _ => hf i)
    _ = Fintype.card ι * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hD hC

variable {ι α : Type*} [Fintype ι] [Fintype α]
  {B O : ι → Type*} [∀ i, Fintype (B i)] [∀ i, Fintype (O i)]

 theorem jointAffineSourceInputLog_le_envelope (h : ι → ℕ) {D P E F : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (haxes : (Fintype.card ι : ℝ) ≤ D) (hα : (Fintype.card α : ℝ) ≤ D)
    (hB : ∀ i, (Fintype.card (B i) : ℝ) ≤ D)
    (hO : ∀ i, (Fintype.card (O i) : ℝ) ≤ D) (hh : ∀ i, (h i : ℝ) ≤ D) :
    jointAffineSourceInputLog (B := B) (O := O) (α := α) h P E F ≤ jointAffineSourceEnvelope D P E F := by
  have hInv : jointAffineInverseLog (O := O) (α := α) h P E F ≤ jointAffineInverseEnvelope D P E F := by
    apply add_le_add haxes
    exact affineLog_sum_le _ haxes (affineInverseAxisEnvelope_nonneg hD hP hE hF)
      (fun i => affineInverseAxisLog_le_envelope (O i) α (h i) hD hP hE hF (hO i) hα (hh i))
  have hDer : jointBooleanDerivativeLog (B := B) (O := O) (α := α) h P ≤ jointAffineDerivativeEnvelope D P := by
    apply add_le_add haxes
    exact affineLog_sum_le _ haxes (affineDerivativeAxisEnvelope_nonneg hD hP)
      (fun i => affineDerivativeAxisLog_le_envelope (B i) (O i) α (h i) hD (hB i) (hO i) hα (hh i))
  have hWeight : jointAffineBooleanWeightLog (B := B) (O := O) (α := α) h P E F ≤ jointAffineWeightEnvelope D P E F := by
    apply add_le_add haxes
    exact affineLog_sum_le _ haxes (affineWeightAxisEnvelope_nonneg hD hP hE hF)
      (fun i => affineWeightAxisLog_le_envelope (B i) (O i) α (h i) hD hP hE hF (hB i) (hO i) hα (hh i))
  have hOut : (Fintype.card (Σ i, O i) : ℝ) ≤ D * D := by
    simp only [Fintype.card_sigma, Nat.cast_sum]
    exact affineLog_sum_le _ haxes hD hO
  have hParam : (Fintype.card (JointBlockParameter B h α) : ℝ) ≤ D * affineMinorVariableEnvelope D := by
    simp only [JointBlockParameter, Fintype.card_sigma, Nat.cast_sum]
    exact affineLog_sum_le _ haxes (affineMinorVariableEnvelope_nonneg hD)
      (fun i => affineBlockParameter_card_le (B i) α (h i) hD (hB i) hα (hh i))
  unfold jointAffineSourceInputLog jointAffineTranslationLog jointAffinePerturbationLog jointAffineSourceEnvelope
  push_cast
  gcongr

 theorem jointAffineSourceEnvelope_nonneg {D P E F : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    0 ≤ jointAffineSourceEnvelope D P E F := by
  have := affineMinorVariableEnvelope_nonneg hD
  have := affineInverseAxisEnvelope_nonneg hD hP hE hF
  have := affineDerivativeAxisEnvelope_nonneg hD hP
  have := affineWeightAxisEnvelope_nonneg hD hP hE hF
  unfold jointAffineSourceEnvelope jointAffineInverseEnvelope jointAffineDerivativeEnvelope jointAffineWeightEnvelope
  positivity

 theorem jointAffineSourceEnvelope_mono {D P P' E E' F F' : ℝ}
    (hD : 0 ≤ D) (hP : P ≤ P') (hE : E ≤ E') (hF : F ≤ F') :
    jointAffineSourceEnvelope D P E F ≤ jointAffineSourceEnvelope D P' E' F' := by
  dsimp only [jointAffineSourceEnvelope, jointAffineInverseEnvelope, jointAffineDerivativeEnvelope, jointAffineWeightEnvelope,
    affineInverseAxisEnvelope, affineDerivativeAxisEnvelope, affineWeightAxisEnvelope, affineMinorLogEnvelope,
    affineMinorVariableEnvelope, affineMinorDegreeEnvelope]
  gcongr

end Erdos3

end

section

namespace Erdos3
open scoped NNReal Classical

variable {D G Z α : Type*} [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
  {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ) (P : D → Prop) [DecidablePred P]
  {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)]

noncomputable def partitionedAffineSourceRadius (A T : ℝ≥0) (δ E : ℝ) : ℝ :=
  jointAffineSourceRadius (B := fun d : {d // ¬P d} => B d.val) (O := O) (α := α)
    (fun d => h d.val) (fun d => unitProfilePrincipalSize (B := B) d.val)
    (fun d => 2 * unitProfilePrincipalSize (B := B) d.val) A T δ E

noncomputable def partitionedAffineSourceTolerance (A T : ℝ≥0) (degree : ℕ) (δ E : ℝ) : ℝ :=
  jointAffineCoefficientTolerance (Z := PartitionedProfileNoiseIndex G Z α B h P)
    (B := fun d : {d // ¬P d} => B d.val) (O := O) (α := α)
    (fun d => h d.val) (fun d => unitProfilePrincipalSize (B := B) d.val)
    (fun d => 2 * unitProfilePrincipalSize (B := B) d.val) A T degree 1 1 δ E

end Erdos3

end

section

namespace Erdos3
open scoped NNReal BigOperators Classical

 theorem affineDividedAccuracy_bounds (d : ℕ) {ε E : ℝ} (hε : 0 < ε)
    (hεE : ε⁻¹ ≤ Real.exp E) :
    (ε / (12 * ((d : ℝ) + 1)))⁻¹ ≤ Real.exp (E + d + 4) ∧
    (ε / 3)⁻¹ ≤ Real.exp (E + d + 4) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h12 : (12 : ℝ) ≤ Real.exp 4 := by
    calc
      _ ≤ (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  constructor
  · rw [inv_div, div_eq_mul_inv]
    calc
      _ ≤ (Real.exp 4 * Real.exp d) * Real.exp E := by
        gcongr
        exact Real.add_one_le_exp _
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  · rw [inv_div, div_eq_mul_inv]
    calc
      _ ≤ Real.exp 2 * Real.exp E := by
        gcongr
        linarith [Real.add_one_le_exp (2 : ℝ)]
      _ = Real.exp (2 + E) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) d])

variable {D G Z α : Type*} [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
  {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ) (P : D → Prop) [DecidablePred P]
  {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]

 theorem partitionedAffineSource_scales_log_bounds (hh : ∀ d, 0 < h d)
    (A T : ℝ≥0) (degree : ℕ) {δ ε E F : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : 0 < ε) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hεE : ε⁻¹ ≤ Real.exp E) (hδF : δ⁻¹ ≤ Real.exp F) :
    let Clog := unitProfileCoefficientLog (B := B) A T
    let Elog := E + Fintype.card {d // ¬P d} + 4
    let Qlog := jointAffineSourceInputLog (B := fun d : {d // ¬P d} => B d.val)
      (O := O) (α := α) (fun d => h d.val) Clog Elog F
    (partitionedAffineSourceRadius (B := B) (O := O) (α := α) h P A T δ ε)⁻¹ ≤ Real.exp (2 * Qlog + 2) ∧
    Real.log (partitionedAffineSourceTolerance (G := G) (Z := Z) (B := B) (O := O) (α := α)
      h P A T degree δ ε)⁻¹ ≤ Real.log 16 + 6 * Qlog +
        booleanToleranceC2Log (B := fun d : {d // ¬P d} => B d.val) (α := α)
          (PartitionedProfileNoiseIndex G Z α B h P) (fun d => h d.val) degree Clog + 1 := by
  intro Clog Elog Qlog
  have hC := unitProfileCoefficientLog_bounds (B := B) A T
  have hClog : 0 ≤ Clog := unitProfileCoefficientLog_nonneg (B := B) A T
  have hElog : 0 ≤ Elog := by dsimp [Elog]; positivity
  have hacc := affineDividedAccuracy_bounds (Fintype.card {d // ¬P d}) hε hεE
  have hlow (d : {d // ¬P d}) := unitProfilePrincipalSize_pos (B := B) d.val
  have hupp (d : {d // ¬P d}) : 0 ≤ 2 * unitProfilePrincipalSize (B := B) d.val :=
    mul_nonneg (by norm_num) (hlow d).le
  have hraw := jointAffineSourceScales_log_bounds (B := fun d : {d // ¬P d} => B d.val)
    (O := O) (α := α) (fun d => h d.val) (fun d => hh d.val)
    (fun d => unitProfilePrincipalSize (B := B) d.val) (fun d => 2 * unitProfilePrincipalSize (B := B) d.val)
    hlow hupp A T hδ hδone hε hClog hElog hF
    (fun d => hC.1 d.val) (fun d => hC.2.1 d.val) hC.2.2.1 hC.2.2.2 hacc.1 hacc.2 hδF
  refine ⟨hraw.2.1, ?_⟩
  exact jointAffineCoefficientTolerance_log_bound (Z := PartitionedProfileNoiseIndex G Z α B h P)
    (B := fun d : {d // ¬P d} => B d.val) (O := O) (α := α)
    (fun d => h d.val) (fun d => hh d.val)
    (fun d => unitProfilePrincipalSize (B := B) d.val) (fun d => 2 * unitProfilePrincipalSize (B := B) d.val)
    hlow hupp A T degree zero_le_one zero_le_one (Real.one_le_exp hClog) (Real.one_le_exp hClog)
    hδ hδone hε hClog hElog hF (fun d => hC.1 d.val) (fun d => hC.2.1 d.val)
    hC.2.2.1 hC.2.2.2 hacc.1 hacc.2 hδF

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators NNReal Classical

section Definitions
variable {A : Type*} [Semiring A]
def affineProfileCoefficientEnvelope (D A₀ T₀ : A) : A := D * D + A₀ + T₀ + 7
def affineProfileInputEnvelope (D A₀ T₀ E F : A) : A :=
  jointAffineSourceEnvelope D (affineProfileCoefficientEnvelope D A₀ T₀) (E + D + 4) F

def affineProfileToleranceEnvelope (degree : ℕ) (D N A₀ T₀ E F : A) : A :=
  16 + 6 * affineProfileInputEnvelope D A₀ T₀ E F +
    (3 * N * (degree + 2 : ℕ) +
      (2 * (D + affineProfileCoefficientEnvelope D A₀ T₀ + degree * D) + 1)) + 1
end Definitions

variable {ι G Z α : Type*} [Fintype ι] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
  {B O : ι → Type*} [∀ i, Fintype (B i)] [∀ i, Fintype (O i)]

omit [DecidableEq α] in
 theorem partitionedAffineInputLog_le_envelope (h : ι → ℕ) (partition : ι → Prop)
    (A T : ℝ≥0) {D E F : ℝ} (hD : 0 ≤ D)
    (haxes : (Fintype.card ι : ℝ) ≤ D) (hα : (Fintype.card α : ℝ) ≤ D)
    (hB : ∀ i, (Fintype.card (B i) : ℝ) ≤ D)
    (hO : ∀ i, (Fintype.card (O i) : ℝ) ≤ D) (hh : ∀ i, (h i : ℝ) ≤ D)
    (hE : 0 ≤ E) (hF : 0 ≤ F) :
    jointAffineSourceInputLog (B := fun i : {i // ¬partition i} => B i.val)
      (O := fun i : {i // ¬partition i} => O i.val) (α := α) (fun i => h i.val)
      (unitProfileCoefficientLog (B := B) A T) (E + Fintype.card {i // ¬partition i} + 4) F ≤
        affineProfileInputEnvelope D (A : ℝ) (T : ℝ) E F := by
  have ha : (Fintype.card {i // ¬partition i} : ℝ) ≤ D :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans haxes
  have hC : unitProfileCoefficientLog (B := B) A T ≤ affineProfileCoefficientEnvelope D (A : ℝ) (T : ℝ) := by
    unfold unitProfileCoefficientLog affineProfileCoefficientEnvelope
    gcongr
    exact affineLog_sum_le _ haxes hD hB
  have hb := jointAffineSourceInputLog_le_envelope (B := fun i : {i // ¬partition i} => B i.val)
    (O := fun i : {i // ¬partition i} => O i.val) (α := α) (fun i => h i.val)
    (E := E + Fintype.card {i // ¬partition i} + 4) hD (unitProfileCoefficientLog_nonneg (B := B) A T) (by positivity) hF ha hα
    (fun i => hB i.val) (fun i => hO i.val) (fun i => hh i.val)
  exact hb.trans (jointAffineSourceEnvelope_mono (E' := E + D + 4) hD hC (by linarith) le_rfl)

omit [DecidableEq α] in
 theorem partitionedAffineToleranceLog_le_envelope (h : ι → ℕ) (partition : ι → Prop)
    (A T : ℝ≥0) (degree : ℕ) {D N E F : ℝ} (hD : 0 ≤ D)
    (haxes : (Fintype.card ι : ℝ) ≤ D) (hα : (Fintype.card α : ℝ) ≤ D)
    (hB : ∀ i, (Fintype.card (B i) : ℝ) ≤ D)
    (hO : ∀ i, (Fintype.card (O i) : ℝ) ≤ D) (hh : ∀ i, (h i : ℝ) ≤ D)
    (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hN : (Fintype.card (PolynomialParameter (Z ⊕ (Σ i, SamplerCoefficientSlot G B h i))
      (JointBlockParameter B h α)) : ℝ) ≤ N) :
    let P := unitProfileCoefficientLog (B := B) A T
    let Q := jointAffineSourceInputLog (B := fun i : {i // ¬partition i} => B i.val)
      (O := fun i : {i // ¬partition i} => O i.val) (α := α) (fun i => h i.val)
      P (E + Fintype.card {i // ¬partition i} + 4) F
    Real.log 16 + 6 * Q +
      booleanToleranceC2Log (B := fun i : {i // ¬partition i} => B i.val) (α := α)
        (PartitionedProfileNoiseIndex G Z α B h partition) (fun i => h i.val) degree P + 1 ≤
      affineProfileToleranceEnvelope degree D N (A : ℝ) (T : ℝ) E F := by
  intro P Q
  have hQ := partitionedAffineInputLog_le_envelope (B := B) (O := O) (α := α)
    h partition A T hD haxes hα hB hO hh hE hF
  have hC : P ≤ affineProfileCoefficientEnvelope D (A : ℝ) (T : ℝ) := by
    unfold P unitProfileCoefficientLog affineProfileCoefficientEnvelope
    gcongr
    exact affineLog_sum_le _ haxes hD hB
  have hlog : Real.log 16 ≤ (16 : ℝ) := Real.log_le_self (by norm_num)
  have hc2 : booleanToleranceC2Log (B := fun i : {i // ¬partition i} => B i.val) (α := α)
      (PartitionedProfileNoiseIndex G Z α B h partition) (fun i => h i.val) degree P ≤
      3 * N * (degree + 2 : ℕ) +
        (2 * (D + affineProfileCoefficientEnvelope D (A : ℝ) (T : ℝ) + degree * D) + 1) := by
    unfold booleanToleranceC2Log booleanJetMassLog
    rw [partitionedPolynomialParameter_card]
    gcongr
  exact add_le_add (add_le_add (add_le_add hlog (mul_le_mul_of_nonneg_left hQ (by norm_num))) hc2) le_rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PartitionedSlicedProfileComparison
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators ContDiff NNReal Classical

theorem exists_partitioned_sliced_profile_comparison_with_scales
    {Ω D G Z α : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (P : D → Prop) [DecidablePred P]
    (extra : G → Option α → Z)
    {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d.val)
    (block : ∀ d, O d → B d.val) (hblock : ∀ d, Function.Injective (block d))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    {δ E : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hE : 0 < E) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧
    (ρ : ℝ) = partitionedAffineSourceRadius (B := B) (O := O) (α := α) h P A T δ E ∧
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    t = partitionedAffineSourceTolerance (G := G) (Z := Z) (B := B) (O := O) (α := α)
      h P A T degree δ E ∧
    ∀ (z : Ω → PartitionedProfileNoiseIndex G Z α B h P → ℝ),
    (∀ j, Measurable (fun a => z a j)) →
    ∀ (center width : Ω → PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ),
    (∀ i, Measurable (fun a => center a i)) → (∀ i, Measurable (fun a => width a i)) →
    ∀ μ : Measure Ω, IsProbabilityMeasure μ →
    (∀ᵐ a ∂μ, (∀ j, |z a j| ≤ 1) ∧ (∀ i, δ ≤ |width a i|) ∧
      (∀ i, |center a i| + |width a i| ≤ 1)) →
    ∀ (R : D → ℝ) (f : Ω × ((Σ d, O d) → ℝ) → ℝ),
    Measurable f → (∀ p, ‖f p‖ ≤ 1) →
    let slice := fun a x i => center a i + width a i * x i
    let ideal := fun a => regularizedImageDensity
      (jointBooleanSource (B := fun d : {d // ¬P d} => B d.val) (α := α) (fun d => h d.val))
      (fun x => jointBooleanSampler (fun d : {d // ¬P d} => h d.val)
        (partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) (z a)) sets (slice a x)) ρ
    let post := fun a (y : (Σ d, O d) → ℝ) o => R o.1.val *
      (booleanConstantJet sets (partitionedProfileConstant h P (fun _ => 1 / 4) (z a)) o + y o)
    |(∫ p, ideal p.1 p.2 * f (p.1, post p.1 p.2) ∂μ.prod volume) -
      ∫ p, f (p.1, partitionedAllocatedProfileJet h P extra sets R t (z p.1) (slice p.1 p.2))
        ∂μ.prod (jointBooleanSource (B := fun d : {d // ¬P d} => B d.val) (α := α) (fun d => h d.val))| ≤ E := by
  classical
  obtain ⟨ρ, hρ, hρone, hρeq, t, ht, htone, hteq, hcomp⟩ := exists_retained_sliced_coefficient_source_with_scales
    (Ω := Ω) (Z := PartitionedProfileNoiseIndex G Z α B h P) (K₀ := SamplerTupleIndex G B h)
    (fun d : {d // ¬P d} => h d.val) (fun d => hh d.val) sets hsets hcard block hblock
    (fun d => unitProfilePrincipalSize (B := B) d.val)
    (fun d => 2 * unitProfilePrincipalSize (B := B) d.val)
    (fun d => unitProfilePrincipalSize_pos (B := B) d.val)
    (fun d => mul_nonneg (by norm_num) (unitProfilePrincipalSize_pos (B := B) d.val).le)
    ψ hψ hrange hzero hone A T hLip hTransition degree (fun d => hdegree d.val)
    1 1 zero_le_one zero_le_one δ hδ hδone hE
  refine ⟨ρ, hρ, hρone, hρeq, t, ht, htone, hteq, ?_⟩
  intro z hz center width hcenter hwidth μ hμ hgood R f hf hfb slice ideal post
  let c := fun a => partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) (z a)
  have hc (d : {d // ¬P d}) (b : B d.val) : Measurable (fun a => c a d b) := by
    dsimp [c, partitionedProfilePrincipal]
    exact measurable_const.add (measurable_const.mul (hz _))
  let F : Ω × ((Σ d, O d) → ℝ) → Ω × ((Σ d, O d) → ℝ) := fun p =>
    (p.1, fun o => R o.1.val *
      (booleanConstantJet sets (partitionedProfileConstant h P (fun _ => 1 / 4) (z p.1)) o + p.2 o))
  have hF : Measurable F := by
    apply measurable_fst.prodMk
    apply Measurable.of_eval
    intro o
    have hzj := (hz (.inr ⟨o.1.val, constantCoefficientSlot _ _⟩)).comp
      (measurable_fst : Measurable (Prod.fst : Ω × ((Σ d, O d) → ℝ) → Ω))
    dsimp [F, booleanConstantJet, partitionedProfileConstant]
    split_ifs <;> fun_prop
  have hFactual (s : ℝ) (a : Ω)
      (x : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) :
      F (a, coefficientArraySampler (fun d : {d // ¬P d} => h d.val) (c a) sets
        (partitionedProfileTerms (G := G) (B := B) h P)
        (fun d _ => unitProfileTailSize (G := G) (B := B) h d.val)
        (fun _ e => e.val) (fun d e => .inr ⟨d.val, e⟩) (partitionedProfileInput P extra) s (z a) x) =
      (a, partitionedAllocatedProfileJet h P extra sets R s (z a) x) := by
    apply Prod.ext
    · rfl
    dsimp only [F]
    rw [partitionedAllocatedProfileJet_scale]
    unfold partitionedAllocatedProfileJet
    rw [partitionedProfileJet_eq h P extra sets hh]
    rfl
  have hcoeff : ∀ᵐ a ∂μ,
      (∀ d o, unitProfilePrincipalSize (B := B) d.val ≤ |c a d (block d o)|) ∧
      (∀ d o, |c a d (block d o)| ≤ 2 * unitProfilePrincipalSize (B := B) d.val) ∧
      (∀ d, (∑ b, |c a d b|) ≤ 1) ∧ (∀ i, δ ≤ |width a i|) ∧
      (∀ i, |center a i| + |width a i| ≤ 1) ∧ (∀ j, |z a j| ≤ 1) := by
    filter_upwards [hgood] with a ha
    exact ⟨fun d o => (partitionedProfilePrincipal_unit_bounds h P (z a) ha.1 d (block d o)).1,
      fun d o => (partitionedProfilePrincipal_unit_bounds h P (z a) ha.1 d (block d o)).2,
      partitionedProfilePrincipal_unit_sum h P (z a) ha.1, ha.2.1, ha.2.2, ha.1⟩
  have he := hcomp (fun d : {d // ¬P d} => SamplerCoefficientSlot G B h d.val)
    (partitionedProfileTerms (G := G) (B := B) h P)
    (fun d _ => unitProfileTailSize (G := G) (B := B) h d.val)
    (fun _ e => e.val) (fun d e => .inr ⟨d.val, e⟩) (partitionedProfileInput P extra)
    (fun d e _ => e.property.trans (hdegree d.val)) (partitionedProfileTail_unit_sum h P)
    c center width z hc hcenter hwidth hz μ hμ hcoeff (f ∘ F) (hf.comp hF) (fun p => hfb (F p))
  dsimp only [Function.comp_apply] at he
  simp_rw [hFactual] at he
  exact he

theorem exists_partitioned_sliced_profile_comparison
    {Ω D G Z α : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (P : D → Prop) [DecidablePred P]
    (extra : G → Option α → Z)
    {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (hcard : ∀ d o, (sets d o).card ≤ h d.val)
    (block : ∀ d, O d → B d.val) (hblock : ∀ d, Function.Injective (block d))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    {δ E : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hE : 0 < E) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    ∀ (z : Ω → PartitionedProfileNoiseIndex G Z α B h P → ℝ),
    (∀ j, Measurable (fun a => z a j)) →
    ∀ (center width : Ω → PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ),
    (∀ i, Measurable (fun a => center a i)) → (∀ i, Measurable (fun a => width a i)) →
    ∀ μ : Measure Ω, IsProbabilityMeasure μ →
    (∀ᵐ a ∂μ, (∀ j, |z a j| ≤ 1) ∧ (∀ i, δ ≤ |width a i|) ∧
      (∀ i, |center a i| + |width a i| ≤ 1)) →
    ∀ (R : D → ℝ) (f : Ω × ((Σ d, O d) → ℝ) → ℝ),
    Measurable f → (∀ p, ‖f p‖ ≤ 1) →
    let slice := fun a x i => center a i + width a i * x i
    let ideal := fun a => regularizedImageDensity
      (jointBooleanSource (B := fun d : {d // ¬P d} => B d.val) (α := α) (fun d => h d.val))
      (fun x => jointBooleanSampler (fun d : {d // ¬P d} => h d.val)
        (partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) (z a)) sets (slice a x)) ρ
    let post := fun a (y : (Σ d, O d) → ℝ) o => R o.1.val *
      (booleanConstantJet sets (partitionedProfileConstant h P (fun _ => 1 / 4) (z a)) o + y o)
    |(∫ p, ideal p.1 p.2 * f (p.1, post p.1 p.2) ∂μ.prod volume) -
      ∫ p, f (p.1, partitionedAllocatedProfileJet h P extra sets R t (z p.1) (slice p.1 p.2))
        ∂μ.prod (jointBooleanSource (B := fun d : {d // ¬P d} => B d.val) (α := α) (fun d => h d.val))| ≤ E := by
  obtain ⟨ρ, hρ, hρone, _, t, ht, htone, _, hs⟩ :=
    exists_partitioned_sliced_profile_comparison_with_scales (Ω := Ω)
      h hh P extra sets hsets hcard block hblock ψ hψ hrange hzero hone A T hLip hTransition
      hdegree hδ hδone hE
  exact ⟨ρ, hρ, hρone, t, ht, htone, hs⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ControlledPrescribedMarkedNativeFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped Matrix TensorProduct NNReal

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
  (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (c : Basis κ ℚ M) (ν : κ → ℕ)
  (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
  (w : σ → ℕ)
  [Fintype (SymbolBasisIndex w ω)] [Fintype (SymbolBasisIndex w ν)]

noncomputable def filteredSymbolMapDenominator : ℕ :=
  matrixDenominator (fun i j => (G.polynomialSymbolBasis c ν hG w).repr
    (F.filteredPolynomialSymbolMap G φ hφ w (F.polynomialSymbolBasis b ω hF w j)) i)

theorem realFilteredSymbolGroupMap_slow
    {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ i j, RationalHeightLE (c.repr (φ (b j)) i) H)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {A : ℝ} (hA : 0 ≤ A)
    (g : F.RealPolynomialSymbolGroup w)
    (hg : F.SymbolSlowBound b ω hF w T A g) :
    G.SymbolSlowBound c ν hG w T
      (((Fintype.card (SymbolBasisIndex w ω) : ℝ) + 1) * (H + 1) * A)
      (F.realFilteredSymbolGroupMap G φ hφ w g) := by
  classical
  let B := F.polynomialSymbolBasis b ω hF w
  let C := G.polynomialSymbolBasis c ν hG w
  let ψ := (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap
  let D := LinearMap.toMatrix B C ψ
  have hblock : ∀ i j, i.val.1 ≠ j.val.1 → D i j = 0 := by
    intro i j hij
    simpa only [D, B, C, ψ, LinearMap.toMatrix_apply, LieHom.coe_toLinearMap] using
      F.filteredPolynomialSymbolMap_monomial_blocks G b ω hF c ν hG φ hφ w j i hij
  have hheight : ∀ i j, RationalHeightLE (D i j) H := by
    intro i j
    simpa only [D, B, C, ψ, LinearMap.toMatrix_apply, LieHom.coe_toLinearMap] using
      F.filteredPolynomialSymbolMap_basis_height G b ω hF c ν hG φ hφ w hH hentries j i
  intro i
  have h := rational_coordinate_map_weighted (B.baseChange ℝ) (C.baseChange ℝ)
    (ψ.baseChange ℝ) D (realified_linear_coordinate_matrix B C ψ)
    (fun j => j.val.1) (fun j => j.val.1) hblock (H : ℝ≥0)
    (fun i j => by exact_mod_cast (hheight i j).1)
    (monomialScale T) (monomialScale_pos T hT) hA g.coord hg i
  exact h

theorem realFilteredSymbolGroupMap_slow_exp
    {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ i j, RationalHeightLE (c.repr (φ (b j)) i) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hdim : (Fintype.card (SymbolBasisIndex w ω) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {A : ℝ} (hA : 0 ≤ A)
    (g : F.RealPolynomialSymbolGroup w)
    (hg : F.SymbolSlowBound b ω hF w T A g) :
    G.SymbolSlowBound c ν hG w T (Real.exp ((p + 2) ^ 3) * A)
      (F.realFilteredSymbolGroupMap G φ hφ w g) := by
  have hbound := F.realFilteredSymbolGroupMap_slow G b ω hF c ν hG φ hφ w
    hH hentries T hT hA g hg
  have hfac : ((Fintype.card (SymbolBasisIndex w ω) : ℝ) + 1) * (H + 1) ≤
      Real.exp ((p + 2) ^ 3) := by
    apply le_trans _ (matrix_weighted_factor_le_exp_power _ hp hdim 1 (by omega))
    gcongr
    exact hHp.trans (Real.exp_le_exp.mpr (by simp))
  intro i
  exact (hbound i).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfac hA) (monomialScale_pos T hT _).le)

theorem realFilteredSymbolGroupMap_grid (l : ℕ) (g : F.RealPolynomialSymbolGroup w)
    (hg : F.SymbolRationalGrid b ω hF w l g) :
    G.SymbolRationalGrid c ν hG w
      (F.filteredSymbolMapDenominator G b ω hF c ν hG φ hφ w * l)
      (F.realFilteredSymbolGroupMap G φ hφ w g) := by
  classical
  have h := realified_linear_coordinate_grid
    (F.polynomialSymbolBasis b ω hF w) (G.polynomialSymbolBasis c ν hG w)
    (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap l g.coord hg
  have hm : LinearMap.toMatrix (F.polynomialSymbolBasis b ω hF w)
      (G.polynomialSymbolBasis c ν hG w)
      (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap =
      fun i j => (G.polynomialSymbolBasis c ν hG w).repr
        (F.filteredPolynomialSymbolMap G φ hφ w (F.polynomialSymbolBasis b ω hF w j)) i := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [hm] at h
  exact h

theorem filteredSymbolMapDenominator_pos :
    0 < F.filteredSymbolMapDenominator G b ω hF c ν hG φ hφ w :=
  matrixDenominator_pos _

theorem filteredSymbolMapDenominator_le {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ i j, RationalHeightLE (c.repr (φ (b j)) i) H) :
    F.filteredSymbolMapDenominator G b ω hF c ν hG φ hφ w ≤
      H ^ (Fintype.card (SymbolBasisIndex w ν) * Fintype.card (SymbolBasisIndex w ω)) := by
  apply matrixDenominator_le
  intro i j
  exact F.filteredPolynomialSymbolMap_basis_height G b ω hF c ν hG φ hφ w hH hentries j i

theorem filteredSymbolMapDenominator_le_exp {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ i j, RationalHeightLE (c.repr (φ (b j)) i) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hsource : (Fintype.card (SymbolBasisIndex w ω) : ℝ) ≤ p)
    (htarget : (Fintype.card (SymbolBasisIndex w ν) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) :
    (F.filteredSymbolMapDenominator G b ω hF c ν hG φ hφ w : ℝ) ≤
      Real.exp ((p + 2) ^ 3) := by
  apply matrixDenominator_le_exp_power _ hp 1 htarget hsource
  intro i j
  have h := (F.filteredPolynomialSymbolMap_basis_height G b ω hF c ν hG φ hφ w
    hH hentries j i).2
  exact (Nat.cast_le.mpr h).trans (hHp.trans (Real.exp_le_exp.mpr (by simp)))

theorem exists_realFilteredSymbolGroupMap_grid
    {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ i j, RationalHeightLE (c.repr (φ (b j)) i) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hsource : (Fintype.card (SymbolBasisIndex w ω) : ℝ) ≤ p)
    (htarget : (Fintype.card (SymbolBasisIndex w ν) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p)
    (l : ℕ) (hl : 0 < l) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 4) ∧ l ∣ m ∧
      ∀ g : F.RealPolynomialSymbolGroup w,
        F.SymbolRationalGrid b ω hF w l g →
        G.SymbolRationalGrid c ν hG w m (F.realFilteredSymbolGroupMap G φ hφ w g) := by
  let d := F.filteredSymbolMapDenominator G b ω hF c ν hG φ hφ w
  have hd := F.filteredSymbolMapDenominator_le_exp G b ω hF c ν hG φ hφ w
    hH hentries hp hsource htarget hHp
  refine ⟨d * l, Nat.mul_pos
    (F.filteredSymbolMapDenominator_pos G b ω hF c ν hG φ hφ w) hl, ?_,
    dvd_mul_left _ _, ?_⟩
  · rw [Nat.cast_mul]
    calc
      (d : ℝ) * l ≤ Real.exp ((p + 2) ^ 3) * Real.exp p :=
        mul_le_mul hd hlp (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp ((p + 2) ^ 3 + p) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((p + 2) ^ 4) := by
        apply Real.exp_le_exp.mpr
        have hp3 : p ≤ (p + 2) ^ 3 := le_power_budget hp (by omega)
        calc
          (p + 2) ^ 3 + p ≤ 2 * (p + 2) ^ 3 := by linarith
          _ ≤ (p + 2) * (p + 2) ^ 3 := by gcongr; linarith
          _ = (p + 2) ^ 4 := by ring
  · exact F.realFilteredSymbolGroupMap_grid G b ω hF c ν hG φ hφ w l

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

theorem exists_controlled_prescribed_fast_symbol_factorization (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ ξ L M : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype ξ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
      (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (c : Basis κ ℚ M) (ν : κ → ℕ)
      (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
      (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ [Fintype (SymbolBasisIndex w ω)] [Fintype (SymbolBasisIndex w ν)]
        (U : LieSubalgebra ℚ (F.PolynomialSymbol w)) (v : ξ → F.PolynomialSymbol w),
      Submodule.span ℚ (Set.range v) = U.toSubmodule →
      BasisBlockInvariant (F.polynomialSymbolBasis b ω hF w) (fun z => z.val.1) U.toSubmodule →
      ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card (SymbolBasisIndex w ω ⊕ SymbolBasisIndex w ν) : ℝ) ≤ p →
      ((Fintype.card (SymbolBasisIndex w ω) * Fintype.card ξ : ℕ) : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      (∀ i j k, RationalHeightLE (c.repr ⁅c i, c j⁆ k) H) →
      (∀ i j, RationalHeightLE (c.repr (φ (b j)) i) H) →
      (∀ j i, RationalHeightLE ((F.polynomialSymbolBasis b ω hF w).repr (v j) i) H) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
        ∀ (E P R : F.RealPolynomialSymbolGroup w) (EF RF : G.RealPolynomialSymbolGroup w),
        P.coord ∈ realificationLieSubalgebra U →
        F.SymbolSlowBound b ω hF w T (Real.exp ((p + 2) ^ a)) E →
        G.SymbolSlowBound c ν hG w T (Real.exp ((p + 2) ^ a)) EF →
        F.SymbolRationalGrid b ω hF w l R → G.SymbolRationalGrid c ν hG w l RF →
        ((F.realFilteredSymbolGroupMap G φ hφ w E)⁻¹ * EF).coord ∈
          realificationLieSubalgebra (U.map (F.filteredPolynomialSymbolMap G φ hφ w)) →
        (RF * (F.realFilteredSymbolGroupMap G φ hφ w R)⁻¹).coord ∈
          realificationLieSubalgebra (U.map (F.filteredPolynomialSymbolMap G φ hφ w)) →
        ∃ E' P' R' : F.RealPolynomialSymbolGroup w,
          E' * P' * R' = E * P * R ∧
          P'.coord ∈ realificationLieSubalgebra U ∧
          F.realFilteredSymbolGroupMap G φ hφ w E' = EF ∧
          F.realFilteredSymbolGroupMap G φ hφ w R' = RF ∧
          F.SymbolSlowBound b ω hF w T (Real.exp ((p + C) ^ C)) E' ∧
          F.SymbolRationalGrid b ω hF w m R' := by
  obtain ⟨ceF, hceF, hslowF⟩ := exists_symbol_slow_product_bound s 1 2
  obtain ⟨ceG, hceG, hslowG⟩ := exists_symbol_slow_product_bound s 1 2
  obtain ⟨crF, hcrF, hrationalF⟩ := exists_symbol_rational_product_bound s 2
  obtain ⟨crG, hcrG, hrationalG⟩ := exists_symbol_rational_product_bound s 2
  let ce := max ceF ceG
  let cr := max crF crG
  obtain ⟨C, hC, hbudget⟩ := exists_fastSymbolCorrectionBudget a ce cr
  refine ⟨C, hC, ?_⟩
  intro σ ι κ ξ L M _ _ _ _ _ _ _ _ F G b ω hF c ν hG φ hφ w hw _ _
    U v hspan hU H l p hH hl hp hι hκ hσ hrows hcols hHp hlp hb hc hentries hv
  classical
  let p₀ : ℝ := p + (p + 2) ^ a + (p + 2) ^ 4 + 2
  let p₁ : ℝ := p₀ + (p₀ + ce) ^ ce + (p₀ + cr) ^ cr
  let p₂ : ℝ := p₁ + ((p₁ + 2) ^ 10 + 2) ^ 36 + ((p₁ + 2) ^ 10 + 2) ^ 18 + 2
  have hbase : 0 ≤ p + 2 := add_nonneg hp (by norm_num)
  have ha0 : 0 ≤ (p + 2) ^ a := pow_nonneg hbase _
  have h40 : 0 ≤ (p + 2) ^ 4 := pow_nonneg hbase _
  have hp₀ : 0 ≤ p₀ := add_nonneg (add_nonneg (add_nonneg hp ha0) h40) (by norm_num)
  have hce0 : 0 ≤ (p₀ + ce) ^ ce := pow_nonneg (add_nonneg hp₀ (Nat.cast_nonneg _)) _
  have hcr0 : 0 ≤ (p₀ + cr) ^ cr := pow_nonneg (add_nonneg hp₀ (Nat.cast_nonneg _)) _
  have hp₁ : 0 ≤ p₁ := add_nonneg (add_nonneg hp₀ hce0) hcr0
  have hsection : 0 ≤ (p₁ + 2) ^ 10 + 2 :=
    add_nonneg (pow_nonneg (add_nonneg hp₁ (by norm_num)) _) (by norm_num)
  have h36 : 0 ≤ ((p₁ + 2) ^ 10 + 2) ^ 36 := pow_nonneg hsection _
  have h18 : 0 ≤ ((p₁ + 2) ^ 10 + 2) ^ 18 := pow_nonneg hsection _
  have hp₂ : 0 ≤ p₂ := add_nonneg (add_nonneg (add_nonneg hp₁ h36) h18) (by norm_num)
  have hpp₀ : p ≤ p₀ :=
    ((le_add_of_nonneg_right ha0).trans (le_add_of_nonneg_right h40)).trans
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
  have h₀₁ : p₀ ≤ p₁ := (le_add_of_nonneg_right hce0).trans (le_add_of_nonneg_right hcr0)
  have h₁₂ : p₁ ≤ p₂ :=
    ((le_add_of_nonneg_right h36).trans (le_add_of_nonneg_right h18)).trans
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
  have hpp₁ := hpp₀.trans h₀₁
  have hpp₂ := hpp₁.trans h₁₂
  have hdimF : (Fintype.card (SymbolBasisIndex w ω) : ℝ) ≤ p := by
    simp only [Fintype.card_sum, Nat.cast_add] at hrows
    linarith only [hrows, Nat.cast_nonneg (α := ℝ) (Fintype.card (SymbolBasisIndex w ν))]
  have hdimG : (Fintype.card (SymbolBasisIndex w ν) : ℝ) ≤ p := by
    simp only [Fintype.card_sum, Nat.cast_add] at hrows
    linarith only [hrows, Nat.cast_nonneg (α := ℝ) (Fintype.card (SymbolBasisIndex w ω))]
  let d := F.filteredSymbolMapDenominator G b ω hF c ν hG φ hφ w
  have hd : 0 < d := F.filteredSymbolMapDenominator_pos G b ω hF c ν hG φ hφ w
  have hdle := F.filteredSymbolMapDenominator_le G b ω hF c ν hG φ hφ w hH hentries
  have hdl : ((d * l : ℕ) : ℝ) ≤ Real.exp p₀ := by
    apply (kernel_inclusion_denominator_mul_le_exp _ _ H d l hp hdimG hdimF hHp hdle hlp).trans
    apply Real.exp_le_exp.mpr
    exact (le_add_of_nonneg_left (add_nonneg hp ha0)).trans
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
  obtain ⟨l₁, hl₁, hl₁p, hdl₁, hprodG⟩ := hrationalG G c ν hG w hw H p₀ hH hp₀
    (hκ.trans hpp₀) (hσ.trans hpp₀) (hHp.trans (Real.exp_le_exp.mpr hpp₀)) hc
    (d * l) (Nat.mul_pos hd hl) hdl
  have hll₁ : l ∣ l₁ := (dvd_mul_left l d).trans hdl₁
  have hl₁p₁ : (l₁ : ℝ) ≤ Real.exp p₁ := by
    apply (hl₁p.trans (Real.exp_le_exp.mpr
      (shifted_power_self_mono hp₀ (by omega : 1 ≤ crG) (le_max_right crF crG)))).trans
      (Real.exp_le_exp.mpr ?_)
    exact le_add_of_nonneg_left (add_nonneg hp₀ hce0)
  obtain ⟨S, l₂, hl₂, hl₂p, hl₁₂, hsolve, hslowLift, hgridLift⟩ :=
    NilpotentLieBCHGroup.exists_controlled_fast_lift
      (F.polynomialSymbol_lowerCentralSeries_eq_bot w)
      (G.polynomialSymbol_lowerCentralSeries_eq_bot w)
      (F.polynomialSymbolBasis b ω hF w) (G.polynomialSymbolBasis c ν hG w)
      (fun z => z.val.1) (fun z => z.val.1) U v hspan hU
      (F.filteredPolynomialSymbolMap G φ hφ w)
      (fun i j hij => F.filteredPolynomialSymbolMap_monomial_blocks G b ω hF c ν hG φ hφ w j i hij)
      hH hl₁ hv
      (fun i j => F.filteredPolynomialSymbolMap_basis_height G b ω hF c ν hG φ hφ w hH hentries j i)
      hp₁ (hrows.trans hpp₁) (hcols.trans hpp₁) (hHp.trans (Real.exp_le_exp.mpr hpp₁)) hl₁p₁
  simp only [Basis.equivFun_apply] at hslowLift hgridLift
  have hl₂p₂ : (l₂ : ℝ) ≤ Real.exp p₂ := by
    apply hl₂p.trans (Real.exp_le_exp.mpr ?_)
    exact ((le_add_of_nonneg_left hp₁).trans (le_add_of_nonneg_right h18)).trans
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
  obtain ⟨m, hm, hmp, hl₂m, hprodF⟩ := hrationalF F b ω hF w hw H p₂ hH hp₂
    (hι.trans hpp₂) (hσ.trans hpp₂) (hHp.trans (Real.exp_le_exp.mpr hpp₂)) hb l₂ hl₂ hl₂p₂
  have hbound : (p₂ + ce) ^ ce + (p₂ + cr) ^ cr ≤ (p + C) ^ C := hbudget p hp
  have hfinalE : (p₂ + ce) ^ ce ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (add_nonneg hp₂ (Nat.cast_nonneg cr)) cr)).trans hbound
  have hfinalR : (p₂ + cr) ^ cr ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (pow_nonneg (add_nonneg hp₂ (Nat.cast_nonneg ce)) ce)).trans hbound
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr
    ((shifted_power_self_mono hp₂ (by omega : 1 ≤ crF) (le_max_left crF crG)).trans hfinalR)), (hll₁.trans hl₁₂).trans hl₂m, ?_⟩
  intro T hT E P R EF RF hP hE hEF hR hRF hleft hright
  let π := F.realFilteredSymbolGroupMap G φ hφ w
  let lift := NilpotentLieBCHGroup.realLinearCoordinateLift
    (hL := F.polynomialSymbol_lowerCentralSeries_eq_bot w)
    (hM := G.polynomialSymbol_lowerCentralSeries_eq_bot w) S
  let A := lift ((π E)⁻¹ * EF)
  let D := lift (RF * (π R)⁻¹)
  obtain ⟨hA, hAimage⟩ := hsolve ((π E)⁻¹ * EF) hleft
  obtain ⟨hD, hDimage⟩ := hsolve (RF * (π R)⁻¹) hright
  have himageA : π A = (π E)⁻¹ * EF := hAimage
  have himageD : π D = RF * (π R)⁻¹ := hDimage
  have hAfast : A.coord ∈ realificationLieSubalgebra U := hA
  have hDfast : D.coord ∈ realificationLieSubalgebra U := hD
  have hslowπ := F.realFilteredSymbolGroupMap_slow_exp G b ω hF c ν hG φ hφ w
    hH hentries hp hdimF hHp T hT (Real.exp_nonneg _) E hE
  have h34 : (p + 2) ^ 3 ≤ (p + 2) ^ 4 := pow_le_pow_right₀ (by linarith only [hp]) (by omega)
  have hslowπ' : G.SymbolSlowBound c ν hG w T (Real.exp ((p₀ + 2) ^ (1 : ℕ))) (π E) := by
    apply G.symbolSlowBound_mono c ν hG w T hT _ _ hslowπ
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp only [pow_one]
    calc
      _ ≤ (p + 2) ^ 4 + (p + 2) ^ a := add_le_add h34 le_rfl
      _ = (p + 2) ^ a + (p + 2) ^ 4 := add_comm _ _
      _ ≤ p + (p + 2) ^ a + (p + 2) ^ 4 :=
        add_le_add (le_add_of_nonneg_left hp) le_rfl
      _ ≤ p₀ := le_add_of_nonneg_right (by norm_num)
      _ ≤ p₀ + 2 := le_add_of_nonneg_right (by norm_num)
  have hslowEF : G.SymbolSlowBound c ν hG w T (Real.exp ((p₀ + 2) ^ (1 : ℕ))) EF := by
    apply G.symbolSlowBound_mono c ν hG w T hT _ _ hEF
    apply Real.exp_le_exp.mpr
    simp only [pow_one]
    exact (((le_add_of_nonneg_left hp).trans (le_add_of_nonneg_right h40)).trans
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))).trans
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
  have hslowDis : G.SymbolSlowBound c ν hG w T (Real.exp ((p₀ + ce) ^ ce)) ((π E)⁻¹ * EF) := by
    have hh := hslowG G c ν hG w hw H p₀ hH hp₀ (hκ.trans hpp₀) (hσ.trans hpp₀)
      (hHp.trans (Real.exp_le_exp.mpr hpp₀)) hc T hT [(π E)⁻¹, EF] (by simp) (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact (G.symbolSlowBound_inv_iff c ν hG w T _ _).mpr hslowπ'
        · exact hslowEF)
    have hh' : G.SymbolSlowBound c ν hG w T (Real.exp ((p₀ + ceG) ^ ceG)) ((π E)⁻¹ * EF) := by
      simpa only [List.prod_cons, List.prod_nil, mul_one] using hh
    exact G.symbolSlowBound_mono c ν hG w T hT (Real.exp_le_exp.mpr
      (shifted_power_self_mono hp₀ (by omega : 1 ≤ ceG) (le_max_right ceF ceG))) _ hh'
  have hslowDis₁ : G.SymbolSlowBound c ν hG w T (Real.exp p₁) ((π E)⁻¹ * EF) := by
    apply G.symbolSlowBound_mono c ν hG w T hT _ _ hslowDis
    apply Real.exp_le_exp.mpr
    exact (le_add_of_nonneg_left hp₀).trans (le_add_of_nonneg_right hcr0)
  have hslowA : F.SymbolSlowBound b ω hF w T
      (Real.exp (((p₁ + 2) ^ 10 + 2) ^ 18) * Real.exp p₁) A := by
    exact hslowLift (monomialScale T) (monomialScale_pos T hT)
      (Real.exp p₁) (Real.exp_nonneg _) ((π E)⁻¹ * EF) hslowDis₁
  have hslowA₂ : F.SymbolSlowBound b ω hF w T (Real.exp ((p₂ + 2) ^ (1 : ℕ))) A := by
    apply F.symbolSlowBound_mono b ω hF w T hT _ _ hslowA
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp only [pow_one]
    calc
      _ = p₁ + ((p₁ + 2) ^ 10 + 2) ^ 18 := add_comm _ _
      _ ≤ p₁ + ((p₁ + 2) ^ 10 + 2) ^ 36 + ((p₁ + 2) ^ 10 + 2) ^ 18 :=
        add_le_add (le_add_of_nonneg_right h36) le_rfl
      _ ≤ p₂ := le_add_of_nonneg_right (by norm_num)
      _ ≤ p₂ + 2 := le_add_of_nonneg_right (by norm_num)
  have hslowE₂ : F.SymbolSlowBound b ω hF w T (Real.exp ((p₂ + 2) ^ (1 : ℕ))) E := by
    apply F.symbolSlowBound_mono b ω hF w T hT _ _ hE
    apply Real.exp_le_exp.mpr
    have hh : (p + 2) ^ a ≤ p₀ :=
      ((le_add_of_nonneg_left hp).trans (le_add_of_nonneg_right h40)).trans
        (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
    simp only [pow_one]
    exact (hh.trans (h₀₁.trans h₁₂)).trans (le_add_of_nonneg_right (by norm_num))
  have hgridπ : G.SymbolRationalGrid c ν hG w (d * l) (π R) :=
    F.realFilteredSymbolGroupMap_grid G b ω hF c ν hG φ hφ w l R hR
  have hgridRF : G.SymbolRationalGrid c ν hG w (d * l) RF :=
    realDenominatorGrid_subset_of_dvd hl (dvd_mul_left l d) hRF
  have hgridDis : G.SymbolRationalGrid c ν hG w l₁ (RF * (π R)⁻¹) := by
    have hh := hprodG [RF, (π R)⁻¹] (by simp) (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hgridRF
      · exact G.symbolRationalGrid_inv c ν hG w (d * l) hgridπ)
    simpa only [List.prod_cons, List.prod_nil, mul_one] using hh
  have hgridD : F.SymbolRationalGrid b ω hF w l₂ D := hgridLift _ hgridDis
  have hgridR₂ : F.SymbolRationalGrid b ω hF w l₂ R :=
    realDenominatorGrid_subset_of_dvd hl (hll₁.trans hl₁₂) hR
  refine ⟨E * A, A⁻¹ * P * D⁻¹, D * R, by
    simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left], ?_, ?_, ?_, ?_, ?_⟩
  · exact (NilpotentLieBCHGroup.realificationSubgroup (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) U).mul_mem
      ((NilpotentLieBCHGroup.realificationSubgroup (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) U).mul_mem
        ((NilpotentLieBCHGroup.realificationSubgroup (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) U).inv_mem hAfast) hP)
      ((NilpotentLieBCHGroup.realificationSubgroup (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w) U).inv_mem hDfast)
  · change π (E * A) = EF
    rw [map_mul, himageA, mul_inv_cancel_left]
  · change π (D * R) = RF
    rw [map_mul, himageD, inv_mul_cancel_right]
  · have hh := hslowF F b ω hF w hw H p₂ hH hp₂ (hι.trans hpp₂) (hσ.trans hpp₂)
      (hHp.trans (Real.exp_le_exp.mpr hpp₂)) hb T hT [E, A] (by simp) (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact hslowE₂
        · exact hslowA₂)
    have hh' : F.SymbolSlowBound b ω hF w T (Real.exp ((p₂ + ceF) ^ ceF)) (E * A) := by
      simpa only [List.prod_cons, List.prod_nil, mul_one] using hh
    exact F.symbolSlowBound_mono b ω hF w T hT (Real.exp_le_exp.mpr
      ((shifted_power_self_mono hp₂ (by omega : 1 ≤ ceF) (le_max_left ceF ceG)).trans hfinalE)) _ hh'
  · have hh := hprodF [D, R] (by simp) (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hgridD
      · exact hgridR₂)
    simpa only [List.prod_cons, List.prod_nil, mul_one] using hh

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ L M : Type*}
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

theorem realFilteredSymbolGroupMap_symbol [Fintype σ] [Fintype ι] [Fintype κ] (w : σ → ℕ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.realFilteredSymbolGroupMap G φ hφ w (F.realPolynomialSymbolHom b ω hF w g) =
      G.realPolynomialSymbolHom c ν hG w (F.realPolynomialGroupMap G φ hφ w g) := by
  apply NilpotentLieBCHGroup.ext
  exact F.realFilteredPolynomialSymbolMap_polynomial G φ hφ b ω hF c ν hG w g.coord

variable [Fintype σ] [Fintype ι] [Fintype κ]

theorem exists_common_refiltered_marked_symbol_factors
    [Fintype (SymbolBasisIndex (fun _ : σ => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : σ => 1) ν)]
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hentries : ∀ i j, RationalHeightLE (c.repr (φ (b j)) i) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hsource : (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω) : ℝ) ≤ p)
    (htarget : (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ν) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 4) ∧ l ∣ m ∧
      ∀ (side : σ → ℝ), (∀ i, 0 < side i) →
      ∀ (q : ℝ) (W : LieSubalgebra ℚ F.AssociatedGraded)
        (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
      F.HasCommonRefilteredOrbitFactors b ω hF side q l W g →
      ∃ El Pl Rl : G.RealPolynomialSymbolGroup (fun _ : σ => 1),
        El * Pl * Rl = G.realPolynomialSymbolHom c ν hG (fun _ => 1)
          (F.realPolynomialGroupMap G φ hφ (fun _ => 1) g) ∧
        Pl.coord ∈ realificationLieSubalgebra
          (G.symbolPointwiseSubalgebra c ν hG (fun _ => 1)
            (W.map (F.associatedGradedMap G φ hφ))) ∧
        G.SymbolSlowBound c ν hG (fun _ => 1) side
          (Real.exp ((p + 2) ^ 3 + q)) El ∧
        G.SymbolRationalGrid c ν hG (fun _ => 1) m Rl := by
  obtain ⟨m, hm, hmp, hlm, hgrid⟩ :=
    F.exists_realFilteredSymbolGroupMap_grid G b ω hF c ν hG φ hφ (fun _ : σ => 1)
      hH hentries hp hsource htarget hHp l hl hlp
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro side hside q W g hfactor
  obtain ⟨E, P, R, hprod, hP, hE, hR⟩ :=
    hfactor.symbolFactors F b ω hF side q l W g
  let π := F.realFilteredSymbolGroupMap G φ hφ (fun _ : σ => 1)
  refine ⟨π E, π P, π R, ?_, ?_, ?_, hgrid R hR⟩
  · rw [← map_mul, ← map_mul, hprod]
    exact F.realFilteredSymbolGroupMap_symbol G b ω hF c ν hG φ hφ (fun _ => 1) g
  · exact F.real_symbolPointwiseSubalgebra_map_mem G b ω hF c ν hG φ hφ
      (fun _ => 1) W P.coord hP
  · have hslow := F.realFilteredSymbolGroupMap_slow_exp G b ω hF c ν hG φ hφ
      (fun _ : σ => 1) hH hentries hp hsource hHp side hside (Real.exp_nonneg q) E hE
    simpa only [Real.exp_add] using hslow

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

def fullMarkedNativeInput (s a C : ℕ) (p : ℝ) : ℝ :=
  (pointwiseFastSectionInput s p + C) ^ C + (p + 2) ^ a + pointwiseFastSectionInput s p

theorem exists_controlled_full_marked_native_factorizations (s a : ℕ) :
    ∃ Cf C₀ C₁ : ℕ, 2 ≤ Cf ∧ 2 ≤ C₀ ∧ 2 ≤ C₁ ∧
    ∀ {σ ι κ ξ μ L M : Type*} [Fintype σ] [Fintype ι] [Fintype κ]
      [Fintype ξ] [Fintype μ] [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
      (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
      (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (c : Basis κ ℚ M) (τ : κ → ℕ)
      (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      (∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y) →
    ∀ (bk : Basis ξ ℚ (LinearMap.ker φ.toLinearMap))
      (U : LieSubalgebra ℚ F.AssociatedGraded) (v : μ → F.AssociatedGraded),
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω U.toSubmodule →
      Submodule.span ℚ (Set.range v) = U.toSubmodule →
    ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (Fintype.card ξ : ℝ) ≤ p → (Fintype.card μ : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      (∀ i j k, RationalHeightLE (c.repr ⁅c i, c j⁆ k) H) →
      (∀ i j, RationalHeightLE (b.repr (bk j : L) i) H) →
      (∀ k i, RationalHeightLE (c.repr (φ (b i)) k) H) →
      (∀ j i, RationalHeightLE ((F.associatedGradedBasis b ω hF).repr (v j) i) H) →
    ∃ m : ℕ, 0 < m ∧
      (m : ℝ) ≤ Real.exp ((markedNativeLiftInput
        (fixedMarkedNativeInput 1 C₀ (fullMarkedNativeInput s a Cf p)) + C₁) ^ C₁) ∧
      l ∣ m ∧
    ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
    ∀ X EF RF : (G.realification.adaptedPolynomialFiltration w).Group,
      G.PolynomialSlowBound c w T (Real.exp ((p + 2) ^ a)) EF →
      G.PolynomialRationalGrid c w l RF →
    ∃ (u : ℝ ⊗[ℚ] M) (z : M)
      (EF' RF' : (G.realification.adaptedPolynomialFiltration w).Group),
      (∀ i, 0 ≤ (c.baseChange ℝ).repr u i ∧ (c.baseChange ℝ).repr u i < 1) ∧
      (∀ i, ∃ n : ℤ, c.repr z i = n) ∧
      EF' = EF * G.realification.adaptedConstantGroupHom w ⟨u⟩ ∧
      RF' = G.realification.adaptedConstantGroupHom w ⟨(1 : ℝ) ⊗ₜ[ℚ] z⟩ * RF ∧
      G.realPolynomialSymbolHom c τ hG w EF' = G.realPolynomialSymbolHom c τ hG w EF ∧
      G.realPolynomialSymbolHom c τ hG w RF' = G.realPolynomialSymbolHom c τ hG w RF ∧
      G.PolynomialSlowBound c w T (Real.exp ((fullMarkedNativeInput s a Cf p + C₀) ^ C₀)) EF' ∧
      G.PolynomialRationalGrid c w m RF' ∧
    ∀ (g : (F.realification.adaptedPolynomialFiltration w).Group),
      F.realPolynomialGroupMap G φ hφ w g = X →
    ∀ E P R : F.RealPolynomialSymbolGroup w,
      E * P * R = F.realPolynomialSymbolHom b ω hF w g →
      P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U) →
      F.SymbolSlowBound b ω hF w T (Real.exp ((p + 2) ^ a)) E →
      F.SymbolRationalGrid b ω hF w l R →
      ((F.realFilteredSymbolGroupMap G φ hφ w E)⁻¹ *
        G.realPolynomialSymbolHom c τ hG w EF).coord ∈ realificationLieSubalgebra
          (G.symbolPointwiseSubalgebra c τ hG w (U.map (F.associatedGradedMap G φ hφ))) →
      (G.realPolynomialSymbolHom c τ hG w RF *
        (F.realFilteredSymbolGroupMap G φ hφ w R)⁻¹).coord ∈ realificationLieSubalgebra
          (G.symbolPointwiseSubalgebra c τ hG w (U.map (F.associatedGradedMap G φ hφ))) →
    ∃ (e middle r : (F.realification.adaptedPolynomialFiltration w).Group)
      (q : (F.gradedRefiltration U).realification.PolynomialOrbit w),
      e * middle * r = g ∧
      F.realPolynomialGroupMap G φ hφ w e = EF' ∧
      F.realPolynomialGroupMap G φ hφ w r = RF' ∧
      F.realPolynomialGroupMap G φ hφ w middle = EF'⁻¹ * X * RF'⁻¹ ∧
      F.PolynomialSlowBound b w T (Real.exp ((markedNativeLiftInput
        (fixedMarkedNativeInput 1 C₀ (fullMarkedNativeInput s a Cf p)) + C₁) ^ C₁)) e ∧
      F.PolynomialRationalGrid b w m r ∧
      VectorPolynomial.map
        (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra U).incl)).toLinearMap
        q.log = (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∧
      ∀ t : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := (F.gradedRefiltration U).lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra U).incl
        ((F.gradedRefiltration U).realification.polynomialOrbitRealEval w t q) =
          F.adaptedPolynomialRealValueHom w t middle := by
  obtain ⟨Cf, hCf, hfast⟩ := exists_controlled_prescribed_fast_symbol_factorization s a
  obtain ⟨C₀, C₁, hC₀, hC₁, hnative⟩ := exists_controlled_fixed_marked_native_factorizations s 1
  refine ⟨Cf, C₀, C₁, hCf, hC₀, hC₁, ?_⟩
  intro σ ι κ ξ μ L M _ _ _ _ _ _ _ _ _ F G φ hφ b ω hF c τ hG w hw hsurj
    bk U v hU hvspan H l p hH hl hp hι hκ hξ hμ hσ hHp hlp hb hc hkernel hentries hv
  let : Fintype (SymbolBasisIndex w ω) :=
    symbolBasisIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hF)
  let : Fintype (SymbolBasisIndex w τ) :=
    symbolBasisIndexFintype w τ s hw (G.adaptedBasis_weight_le_step c τ hG)
  let Q := pointwiseFastSectionInput s p
  have hpQ : p ≤ Q := pointwiseFastSectionInput_ge s hp
  have hQ : 0 ≤ Q := hp.trans hpQ
  have hcounts := F.pointwiseSymbolSpanning_section_counts (ξ := μ) G b ω hF c τ hG w hw
    hp hι hκ hμ hσ
  obtain ⟨n, hn, hnp, hln, hcorrect⟩ := hfast F G b ω hF c τ hG φ hφ w hw
    (F.symbolPointwiseSubalgebra b ω hF w U) (F.pointwiseSymbolSpanningFamily b ω hF w v)
    (F.pointwiseSymbolSpanningFamily_span b ω hF w U hU v hvspan)
    (F.symbolPointwiseSubalgebra_blockInvariant b ω hF w U)
    H l Q hH hl hQ (hι.trans hpQ) (hκ.trans hpQ) (hσ.trans hpQ)
    hcounts.2.1 hcounts.2.2 (hHp.trans (Real.exp_le_exp.mpr hpQ))
    (hlp.trans (Real.exp_le_exp.mpr hpQ)) hb hc hentries
    (F.pointwiseSymbolSpanningFamily_height b ω hF w v hH hv)
  let B := fullMarkedNativeInput s a Cf p
  have hslow0 : 0 ≤ (p + 2) ^ a := by positivity
  have hfast0 : 0 ≤ (Q + Cf) ^ Cf := by positivity
  have hQB : Q ≤ B := by
    change Q ≤ (Q + Cf) ^ Cf + (p + 2) ^ a + Q
    linarith only [hfast0, hslow0]
  have hpB : p ≤ B := hpQ.trans hQB
  have hB : 0 ≤ B := hp.trans hpB
  have hfastB : (Q + Cf) ^ Cf ≤ B := by
    change _ ≤ (Q + Cf) ^ Cf + (p + 2) ^ a + Q
    linarith only [hslow0, hQ]
  have hslowB : (p + 2) ^ a ≤ B := by
    change _ ≤ (Q + Cf) ^ Cf + (p + 2) ^ a + Q
    linarith only [hfast0, hQ]
  obtain ⟨m, hm, hmp, hnm, hfixed⟩ := hnative F G φ hφ b ω hF c τ hG w hw hsurj
    bk H n B hH hn hB (hι.trans hpB) (hκ.trans hpB) (hξ.trans hpB) (hσ.trans hpB)
    (hHp.trans (Real.exp_le_exp.mpr hpB)) (hnp.trans (Real.exp_le_exp.mpr hfastB))
    hb hc hkernel hentries
  refine ⟨m, hm, hmp, hln.trans hnm, ?_⟩
  intro T hT X EF RF hEF hRF
  have hEF' : G.PolynomialSlowBound c w T (Real.exp ((B + 2) ^ 1)) EF :=
    G.polynomialSlowBound_mono c w T hT
      (Real.exp_le_exp.mpr (by simpa only [pow_one] using hslowB.trans (by linarith only))) EF hEF
  obtain ⟨u, z, EF', RF', hu, hz, hleftFactor, hrightFactor, hESym, hRSym,
    hEFslow, hRFgrid, hsource⟩ := hfixed T hT X EF RF hEF'
      (G.polynomialRationalGrid_of_dvd c w hl hln RF hRF)
  refine ⟨u, z, EF', RF', hu, hz, hleftFactor, hrightFactor, hESym, hRSym,
    hEFslow, hRFgrid, ?_⟩
  intro g hg E P R hprod hP hEslow hRgrid hleft hright
  have hscale : Real.exp ((p + 2) ^ a) ≤ Real.exp ((Q + 2) ^ a) :=
    Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith only [hp]) (by linarith only [hpQ]) a)
  have himage := F.symbolPointwiseSubalgebra_map G b ω hF c τ hG φ hφ w U hU
  rw [← himage] at hleft hright
  obtain ⟨E', P', R', hprod', hP', hEmark, hRmark, hEbound, hRden⟩ :=
    hcorrect T hT E P R (G.realPolynomialSymbolHom c τ hG w EF)
      (G.realPolynomialSymbolHom c τ hG w RF) hP
      (F.symbolSlowBound_mono b ω hF w T hT hscale E hEslow)
      (G.symbolSlowBound_mono c τ hG w T hT hscale _
        (G.polynomialSlowBound_symbol c τ hG w T _ EF hEF))
      hRgrid (G.polynomialRationalGrid_symbol c τ hG w l RF hRF) hleft hright
  have hEbound' : F.SymbolSlowBound b ω hF w T (Real.exp ((B + 2) ^ 1)) E' :=
    F.symbolSlowBound_mono b ω hF w T hT
      (Real.exp_le_exp.mpr (by simpa only [pow_one] using hfastB.trans (by linarith only))) E' hEbound
  obtain ⟨e, middle, r, q, hprod'', _, _, _, heF, hrF, hpF, heslow, hrden, hq, hvalues⟩ :=
    hsource U hU g hg E' P' R' (hprod'.trans hprod) hP'
      (congrArg NilpotentLieBCHGroup.coord hEmark)
      (congrArg NilpotentLieBCHGroup.coord hRmark) hEbound' hRden
  exact ⟨e, middle, r, q, hprod'', heF, hrF, hpF, heslow, hrden, hq, hvalues⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

theorem exists_common_refiltered_terminal_discrepancies (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ χ L M : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype χ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
      (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (c : Basis κ ℚ M) (ν : κ → ℕ)
      (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
      (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
      [Fintype (SymbolBasisIndex (fun _ : σ => 1) ω)]
      [Fintype (SymbolBasisIndex (fun _ : σ => 1) ν)]
      (HMap l : ℕ) (pMap : ℝ), 1 ≤ HMap → 0 < l → 0 ≤ pMap →
      (∀ i j, RationalHeightLE (c.repr (φ (b j)) i) HMap) →
      (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω) : ℝ) ≤ pMap →
      (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ν) : ℝ) ≤ pMap →
      (HMap : ℝ) ≤ Real.exp pMap → (l : ℝ) ≤ Real.exp pMap →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((pMap + 2) ^ 4) ∧ l ∣ m ∧
        ∀ (HCompare : ℕ) (pCompare : ℝ), 1 ≤ HCompare → 0 ≤ pCompare →
        (Fintype.card κ : ℝ) ≤ pCompare → (Fintype.card σ : ℝ) ≤ pCompare →
        (Fintype.card χ : ℝ) ≤ pCompare → (HCompare : ℝ) ≤ Real.exp pCompare →
        Real.exp ((pMap + 2) ^ 4) ≤ Real.exp pCompare →
        (∀ i j z, RationalHeightLE (c.repr ⁅c i, c j⁆ z) HCompare) →
        ∀ side : σ → ℝ, (∀ i, Real.exp ((pCompare + C) ^ C) ≤ side i) →
        ∀ q : ℝ, Real.exp ((pMap + 2) ^ 3 + q) ≤ Real.exp ((pCompare + 2) ^ a) →
        ∀ (W : LieSubalgebra ℚ F.AssociatedGraded)
          (vg : χ → G.PolynomialSymbol (fun _ : σ => 1)),
        Submodule.span ℚ (Set.range vg) =
          (G.symbolPointwiseSubalgebra c ν hG (fun _ : σ => 1)
            (W.map (F.associatedGradedMap G φ hφ))).toSubmodule →
        (∀ i z, RationalHeightLE
          ((G.polynomialSymbolBasis c ν hG (fun _ : σ => 1)).repr (vg i) z) HCompare) →
        ∀ g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
        F.HasCommonRefilteredOrbitFactors b ω hF side q l W g →
        ∃ E P R : F.RealPolynomialSymbolGroup (fun _ : σ => 1),
          E * P * R = F.realPolynomialSymbolHom b ω hF (fun _ => 1) g ∧
          P.coord ∈ realificationLieSubalgebra
            (F.symbolPointwiseSubalgebra b ω hF (fun _ : σ => 1) W) ∧
          F.SymbolSlowBound b ω hF (fun _ : σ => 1) side (Real.exp q) E ∧
          F.SymbolRationalGrid b ω hF (fun _ : σ => 1) l R ∧
          ∀ E₀ R₀ : G.RealPolynomialSymbolGroup (fun _ : σ => 1),
            (E₀⁻¹ * G.realPolynomialSymbolHom c ν hG (fun _ : σ => 1)
              (F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) g) * R₀⁻¹).coord ∈
                realificationLieSubalgebra
                  (G.symbolPointwiseSubalgebra c ν hG (fun _ : σ => 1)
                    (W.map (F.associatedGradedMap G φ hφ))) →
            G.SymbolSlowBound c ν hG (fun _ : σ => 1) side
              (Real.exp ((pCompare + 2) ^ a)) E₀ →
            G.SymbolRationalGrid c ν hG (fun _ : σ => 1) m R₀ →
            ((F.realFilteredSymbolGroupMap G φ hφ (fun _ : σ => 1) E)⁻¹ * E₀).coord ∈
              realificationLieSubalgebra
                (G.symbolPointwiseSubalgebra c ν hG (fun _ : σ => 1)
                  (W.map (F.associatedGradedMap G φ hφ))) ∧
            (R₀ * (F.realFilteredSymbolGroupMap G φ hφ (fun _ : σ => 1) R)⁻¹).coord ∈
              realificationLieSubalgebra
                (G.symbolPointwiseSubalgebra c ν hG (fun _ : σ => 1)
                  (W.map (F.associatedGradedMap G φ hφ))) := by
  obtain ⟨C, hC, hcompare⟩ := exists_controlled_terminal_symbol_comparison s a
  refine ⟨C, hC, ?_⟩
  intro σ ι κ χ L M _ _ _ _ _ _ _ _ F G b ω hF c ν hG φ hφ _ _
    HMap l pMap hHMap hl hpMap hentries hsource htarget hHMapExp hlExp
  obtain ⟨m, hm, hmExp, hlm, hmapGrid⟩ :=
    F.exists_realFilteredSymbolGroupMap_grid G b ω hF c ν hG φ hφ (fun _ : σ => 1)
      hHMap hentries hpMap hsource htarget hHMapExp l hl hlExp
  refine ⟨m, hm, hmExp, hlm, ?_⟩
  intro HCompare pCompare hHCompare hpCompare hκ hσ hχ hHCompareExp hgridAbsorb
    hbracket side hside q hslowAbsorb W vg hspan hvg g hnative
  have hsidePos : ∀ i, 0 < side i := fun i => (Real.exp_pos _).trans_le (hside i)
  obtain ⟨E, P, R, hprod, hP, hE, hR⟩ :=
    hnative.symbolFactors F b ω hF side q l W g
  refine ⟨E, P, R, hprod, hP, hE, hR, ?_⟩
  intro E₀ R₀ hterminal hE₀ hR₀
  let π := F.realFilteredSymbolGroupMap G φ hφ (fun _ : σ => 1)
  let U := G.symbolPointwiseSubalgebra c ν hG (fun _ : σ => 1)
    (W.map (F.associatedGradedMap G φ hφ))
  let P₀ := E₀⁻¹ * G.realPolynomialSymbolHom c ν hG (fun _ : σ => 1)
    (F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) g) * R₀⁻¹
  have hmapP : (π P).coord ∈ realificationLieSubalgebra U :=
    F.real_symbolPointwiseSubalgebra_map_mem G b ω hF c ν hG φ hφ
      (fun _ : σ => 1) W P.coord hP
  have hmapSlow : G.SymbolSlowBound c ν hG (fun _ : σ => 1) side
      (Real.exp ((pCompare + 2) ^ a)) (π E) := by
    have hslow := F.realFilteredSymbolGroupMap_slow_exp G b ω hF c ν hG φ hφ
      (fun _ : σ => 1) hHMap hentries hpMap hsource hHMapExp side hsidePos
      (Real.exp_nonneg q) E hE
    have hslow' : G.SymbolSlowBound c ν hG (fun _ : σ => 1) side
        (Real.exp ((pMap + 2) ^ 3 + q)) (π E) := by
      simpa only [Real.exp_add] using hslow
    exact G.symbolSlowBound_mono c ν hG (fun _ : σ => 1) side hsidePos hslowAbsorb _ hslow'
  have hmapGridR : G.SymbolRationalGrid c ν hG (fun _ : σ => 1) m (π R) :=
    hmapGrid R hR
  have hcompareProd : π E * π P * π R = E₀ * P₀ * R₀ := by
    calc
      π E * π P * π R = π (F.realPolynomialSymbolHom b ω hF (fun _ : σ => 1) g) := by
        rw [← map_mul, ← map_mul, hprod]
      _ = G.realPolynomialSymbolHom c ν hG (fun _ : σ => 1)
          (F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) g) :=
        F.realFilteredSymbolGroupMap_symbol G b ω hF c ν hG φ hφ (fun _ : σ => 1) g
      _ = E₀ * P₀ * R₀ := by
        dsimp only [P₀]
        group
  exact hcompare G c ν hG (fun _ : σ => 1) (fun _ => Nat.zero_lt_one)
    U vg hspan HCompare m pCompare hHCompare hm hpCompare hκ hσ hχ hHCompareExp
    (hmExp.trans hgridAbsorb) hbracket hvg side hside
    (π E) (π P) (π R) E₀ P₀ R₀ hmapP hterminal hcompareProd hmapSlow hE₀ hmapGridR hR₀

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

theorem exists_controlled_prescribed_marked_native_factorizations (s a : ℕ) :
    ∃ Cf Cnative : ℕ, 2 ≤ Cf ∧ 2 ≤ Cnative ∧
    ∀ {σ ι κ ξ μ L M : Type*} [Fintype σ] [Fintype ι] [Fintype κ]
      [Fintype ξ] [Fintype μ] [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
      (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
      (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (c : Basis κ ℚ M) (τ : κ → ℕ)
      (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      (∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y) →
    ∀ (bk : Basis ξ ℚ (LinearMap.ker φ.toLinearMap))
      (U : LieSubalgebra ℚ F.AssociatedGraded) (v : μ → F.AssociatedGraded),
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω U.toSubmodule →
      Submodule.span ℚ (Set.range v) = U.toSubmodule →
    ∀ (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (Fintype.card ξ : ℝ) ≤ p → (Fintype.card μ : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      (∀ i j k, RationalHeightLE (c.repr ⁅c i, c j⁆ k) H) →
      (∀ i j, RationalHeightLE (b.repr (bk j : L) i) H) →
      (∀ k i, RationalHeightLE (c.repr (φ (b i)) k) H) →
      (∀ j i, RationalHeightLE ((F.associatedGradedBasis b ω hF).repr (v j) i) H) →
    ∃ m : ℕ, 0 < m ∧
      (m : ℝ) ≤ Real.exp ((markedNativeLiftInput (fullMarkedNativeInput s a Cf p) + Cnative) ^ Cnative) ∧
      l ∣ m ∧
    ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
    ∀ X EF RF : (G.realification.adaptedPolynomialFiltration w).Group,
      G.PolynomialSlowBound c w T (Real.exp ((p + 2) ^ a)) EF →
      G.PolynomialRationalGrid c w l RF →
      coefficients ((EF⁻¹ * X * RF⁻¹).coord :
        VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) 0 ∈
        G.realGradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) 1 →
    ∀ (g : (F.realification.adaptedPolynomialFiltration w).Group),
      F.realPolynomialGroupMap G φ hφ w g = X →
    ∀ E P R : F.RealPolynomialSymbolGroup w,
      E * P * R = F.realPolynomialSymbolHom b ω hF w g →
      P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U) →
      F.SymbolSlowBound b ω hF w T (Real.exp ((p + 2) ^ a)) E →
      F.SymbolRationalGrid b ω hF w l R →
      ((F.realFilteredSymbolGroupMap G φ hφ w E)⁻¹ *
        G.realPolynomialSymbolHom c τ hG w EF).coord ∈ realificationLieSubalgebra
          (G.symbolPointwiseSubalgebra c τ hG w (U.map (F.associatedGradedMap G φ hφ))) →
      (G.realPolynomialSymbolHom c τ hG w RF *
        (F.realFilteredSymbolGroupMap G φ hφ w R)⁻¹).coord ∈ realificationLieSubalgebra
          (G.symbolPointwiseSubalgebra c τ hG w (U.map (F.associatedGradedMap G φ hφ))) →
    ∃ (e middle r : (F.realification.adaptedPolynomialFiltration w).Group)
      (q : (F.gradedRefiltration U).realification.PolynomialOrbit w),
      e * middle * r = g ∧
      F.realPolynomialGroupMap G φ hφ w e = EF ∧
      F.realPolynomialGroupMap G φ hφ w r = RF ∧
      F.realPolynomialGroupMap G φ hφ w middle = EF⁻¹ * X * RF⁻¹ ∧
      F.PolynomialSlowBound b w T (Real.exp ((markedNativeLiftInput (fullMarkedNativeInput s a Cf p) + Cnative) ^ Cnative)) e ∧
      F.PolynomialRationalGrid b w m r ∧
      VectorPolynomial.map
        (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra U).incl)).toLinearMap
        q.log = (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∧
      ∀ t : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := (F.gradedRefiltration U).lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra U).incl
        ((F.gradedRefiltration U).realification.polynomialOrbitRealEval w t q) =
          F.adaptedPolynomialRealValueHom w t middle := by
  obtain ⟨Cf, hCf, hfast⟩ := exists_controlled_prescribed_fast_symbol_factorization s a
  obtain ⟨Cnative, hCnative, hnative⟩ := exists_controlled_marked_native_factorization s 1
  refine ⟨Cf, Cnative, hCf, hCnative, ?_⟩
  intro σ ι κ ξ μ L M _ _ _ _ _ _ _ _ _ F G φ hφ b ω hF c τ hG w hw hsurj
    bk U v hU hvspan H l p hH hl hp hι hκ hξ hμ hσ hHp hlp hb hc hkernel hentries hv
  let : Fintype (SymbolBasisIndex w ω) :=
    symbolBasisIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hF)
  let : Fintype (SymbolBasisIndex w τ) :=
    symbolBasisIndexFintype w τ s hw (G.adaptedBasis_weight_le_step c τ hG)
  let Q := pointwiseFastSectionInput s p
  have hpQ : p ≤ Q := pointwiseFastSectionInput_ge s hp
  have hQ : 0 ≤ Q := hp.trans hpQ
  have hcounts := F.pointwiseSymbolSpanning_section_counts (ξ := μ) G b ω hF c τ hG w hw
    hp hι hκ hμ hσ
  obtain ⟨n, hn, hnp, hln, hcorrect⟩ := hfast F G b ω hF c τ hG φ hφ w hw
    (F.symbolPointwiseSubalgebra b ω hF w U) (F.pointwiseSymbolSpanningFamily b ω hF w v)
    (F.pointwiseSymbolSpanningFamily_span b ω hF w U hU v hvspan)
    (F.symbolPointwiseSubalgebra_blockInvariant b ω hF w U)
    H l Q hH hl hQ (hι.trans hpQ) (hκ.trans hpQ) (hσ.trans hpQ)
    hcounts.2.1 hcounts.2.2 (hHp.trans (Real.exp_le_exp.mpr hpQ))
    (hlp.trans (Real.exp_le_exp.mpr hpQ)) hb hc hentries
    (F.pointwiseSymbolSpanningFamily_height b ω hF w v hH hv)
  let B := fullMarkedNativeInput s a Cf p
  have hslow0 : 0 ≤ (p + 2) ^ a := by positivity
  have hfast0 : 0 ≤ (Q + Cf) ^ Cf := by positivity
  have hQB : Q ≤ B := by
    change Q ≤ (Q + Cf) ^ Cf + (p + 2) ^ a + Q
    linarith only [hfast0, hslow0]
  have hpB : p ≤ B := hpQ.trans hQB
  have hB : 0 ≤ B := hp.trans hpB
  have hfastB : (Q + Cf) ^ Cf ≤ B := by
    change _ ≤ (Q + Cf) ^ Cf + (p + 2) ^ a + Q
    linarith only [hslow0, hQ]
  have hslowB : (p + 2) ^ a ≤ B := by
    change _ ≤ (Q + Cf) ^ Cf + (p + 2) ^ a + Q
    linarith only [hfast0, hQ]
  obtain ⟨m, hm, hmp, hnm, hfactor⟩ := hnative F G φ hφ b ω hF c τ hG w hw hsurj
    bk H n B hH hn hB (hι.trans hpB) (hκ.trans hpB) (hξ.trans hpB) (hσ.trans hpB)
    (hHp.trans (Real.exp_le_exp.mpr hpB)) (hnp.trans (Real.exp_le_exp.mpr hfastB))
    hb hkernel hentries
  refine ⟨m, hm, hmp, hln.trans hnm, ?_⟩
  intro T hT X EF RF hEF hRF hconstant
  have hEFbound : CoefficientBound (c.baseChange ℝ) T
      (Real.exp ((B + 2) ^ 1)) EF.coord.val :=
    G.polynomialSlowBound_mono c w T hT
      (Real.exp_le_exp.mpr (by simpa only [pow_one] using hslowB.trans (by linarith only))) EF hEF
  have hRFgrid : CoefficientGrid (c.baseChange ℝ) n RF.coord.val := by
    obtain ⟨z, hz⟩ := G.polynomialRationalGrid_of_dvd c w hl hln RF hRF
    intro α
    exact ⟨fun i => z (α, i), funext (fun i => congrFun hz (α, i))⟩
  intro g hg E P R hprod hP hEslow hRgrid hleft hright
  have hscale : Real.exp ((p + 2) ^ a) ≤ Real.exp ((Q + 2) ^ a) :=
    Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith only [hp]) (by linarith only [hpQ]) a)
  have himage := F.symbolPointwiseSubalgebra_map G b ω hF c τ hG φ hφ w U hU
  rw [← himage] at hleft hright
  obtain ⟨E', P', R', hprod', hP', hEmark, hRmark, hEbound, hRden⟩ :=
    hcorrect T hT E P R (G.realPolynomialSymbolHom c τ hG w EF)
      (G.realPolynomialSymbolHom c τ hG w RF) hP
      (F.symbolSlowBound_mono b ω hF w T hT hscale E hEslow)
      (G.symbolSlowBound_mono c τ hG w T hT hscale _
        (G.polynomialSlowBound_symbol c τ hG w T _ EF hEF))
      hRgrid (G.polynomialRationalGrid_symbol c τ hG w l RF hRF) hleft hright
  have hEbound' : F.SymbolSlowBound b ω hF w T (Real.exp ((B + 2) ^ 1)) E' :=
    F.symbolSlowBound_mono b ω hF w T hT
      (Real.exp_le_exp.mpr (by simpa only [pow_one] using hfastB.trans (by linarith only))) E' hEbound
  have hfirst : coefficients ((EF⁻¹ * F.realPolynomialGroupMap G φ hφ w g * RF⁻¹).coord :
      VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) 0 ∈
      G.realGradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) 1 := by
    rw [hg]
    exact hconstant
  obtain ⟨e, middle, r, q, hprod'', _, _, _, heF, hrF, hpF, heslow, hrden, hq, hvalues⟩ :=
    hfactor U hU T hT g E' P' R' (hprod'.trans hprod) hP' EF RF
      (congrArg NilpotentLieBCHGroup.coord hEmark)
      (congrArg NilpotentLieBCHGroup.coord hRmark) hEbound' hEFbound hRden hRFgrid hfirst
  exact ⟨e, middle, r, q, hprod'', heF, hrF, hpF.trans (by rw [hg]), heslow, hrden, hq, hvalues⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.FrozenMarkedRightOrbitGrid
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_frozenMarkedRightOrbit_grid_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {σ ι κ L M : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [DecidableEq κ]
        [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
        {t : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
        (b : Basis ι ℚ L) (c : Basis κ ℚ M) (w : σ → ℕ) (S : M →ₗ[ℚ] L)
        (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j) (H : ℕ) (p : ℝ),
        0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
        (∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H) →
        ∀ q r : ℕ, 0 < q → 0 < r →
          ((matrixDenominator (LinearMap.toMatrix c b S) * q * r : ℕ) : ℝ) ≤ Real.exp p →
          ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
            matrixDenominator (LinearMap.toMatrix c b S) * q * r ∣ m ∧
            ∀ marked : G.realification.PolynomialOrbit w,
              CoefficientGrid (c.baseChange ℝ) q marked.log →
              ∀ center : F.realification.Group,
                (b.baseChange ℝ).equivFun center.coord ∈ realDenominatorGrid r →
                ∀ x : σ → ℤ,
                  (b.baseChange ℝ).equivFun
                    (F.realification.polynomialOrbitEval w x
                      (F.frozenMarkedRightOrbit G w S hS marked center)).coord ∈
                    realDenominatorGrid m := by
  obtain ⟨C, hC, hclosure⟩ := exists_real_bch_rational_closure s
  refine ⟨C, hC, ?_⟩
  intro σ ι κ L M _ _ _ _ _ _ _ _ t F G b c w S hS H p hp hd hH hb q r hq hr hlp
  have hDq : 0 < matrixDenominator (LinearMap.toMatrix c b S) * q :=
    Nat.mul_pos (matrixDenominator_pos _) hq
  obtain ⟨m, hm, hmp, hlm, hmul, _⟩ :=
    hclosure b H p F.lowerCentralSeries_eq_bot hp hd hH hb
      (matrixDenominator (LinearMap.toMatrix c b S) * q * r)
      (Nat.mul_pos hDq hr) hlp
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro marked hmarked center hcenter x
  rw [← polynomialOrbitRealEval_integer, frozenMarkedRightOrbit_realEval,
    polynomialOrbitRealEval_integer]
  apply hmul
  · exact realDenominatorGrid_subset_of_dvd hDq (dvd_mul_right _ _)
      (realified_linear_coordinate_grid c b S q _
        (G.polynomialOrbit_coefficient_grid_value c w q marked hmarked x))
  · exact realDenominatorGrid_subset_of_dvd hr (dvd_mul_left _ _) hcenter

end Erdos3.NilpotentLieFiltration

end

end OAI
end

