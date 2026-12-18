import Conjectures.Erdos.ProgressionsPort.G0051
import Conjectures.Erdos.ProgressionsPort.G0070
import Conjectures.Erdos.ProgressionsPort.G0072

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.NativeMarkedDiagramScoreLift
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open VectorPolynomial NilpotentLieFiltration
open scoped TensorProduct NNReal

variable {L M σ X Ω J : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] [Fintype Ω] [Fintype J]
  {s d e n m : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  (E : RationalFilteredNilmanifold M (s + 1) e)
  (φ : L →ₗ⁅ℚ⁆ M)
  (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ E.filtration.layer j)
  (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s n)
  (hQ : Q.filtration = D.filtration.quotientTop)
  (QF : RationalFilteredNilmanifold (M ⧸ E.filtration.layerIdeal (s + 1)) s m)
  (hQF : QF.filtration = E.filtration.quotientTop) {w : σ → ℕ}

omit [Fintype Ω] in

theorem exists_marked_diagram_external_score_lift
    [PseudoMetricSpace Q.Space] [PseudoMetricSpace E.Space]
    (K : ℝ≥0) (observable : X → D.RealGroup → ℂ)
    (hrecovery : ∀ x source, positiveImageSlice (D.markedTopQuotientDiagram E φ Q) K
      (observable x) (D.markedTopQuotientDiagram E φ Q source).2
        (D.markedTopQuotientDiagram E φ Q source).1 = observable x source)
    (hsurj : ∀ j, ∀ y ∈ E.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (q : Q.filtration.realification.PolynomialOrbit w)
    (marked : E.filtration.realification.PolynomialOrbit w)
    (heq : D.topQuotientMarkedOrbit E φ hφ Q hQ QF hQF q = E.topQuotientOrbit QF hQF marked)
    (H : Finset Ω)
    (localLaw : Ω → FiniteProbabilityWeights J)
    (physical : Ω → J → X) (point : Ω → J → σ → ℤ) (weight : X → ℂ)
    (externalAt : X → E.Space)
    (hexternal : ∀ a ∈ H, ∀ j, externalAt (physical a j) = QuotientGroup.mk
      (E.filtration.realification.polynomialOrbitEval w (point a j) marked))
    {δ : ℝ}
    (hscore : ∀ a ∈ H, δ ≤ ((localLaw a).complexMean (fun j => weight (physical a j) *
      positiveImageSlice (D.markedTopQuotientDiagram E φ Q) K (observable (physical a j))
        (externalAt (physical a j)) (QuotientGroup.mk
          (Q.filtration.realification.polynomialOrbitEval w (point a j) q)))).re) :
    ∃ g : D.filtration.realification.PolynomialOrbit w,
      D.topQuotientOrbit Q hQ g = q ∧
      map (realLieHomToRat (realificationLieHom φ)).toLinearMap g.log = marked.log ∧
      ∀ a ∈ H, δ ≤ ((localLaw a).complexMean (fun j => weight (physical a j) *
        observable (physical a j)
          (D.filtration.realification.polynomialOrbitEval w (point a j) g))).re := by
  obtain ⟨g, hg, hm, heval⟩ :=
    D.exists_marked_topQuotientOrbit_lift_externalFamily E φ hφ Q hQ QF hQF
      K observable hrecovery hsurj q marked heq
  refine ⟨g, hg, hm, ?_⟩
  intro a ha
  have hpoint (j : J) :
      positiveImageSlice (D.markedTopQuotientDiagram E φ Q) K (observable (physical a j))
        (externalAt (physical a j)) (QuotientGroup.mk
          (Q.filtration.realification.polynomialOrbitEval w (point a j) q)) =
        observable (physical a j)
          (D.filtration.realification.polynomialOrbitEval w (point a j) g) := by
    rw [hexternal a ha j]
    simpa only [polynomialOrbitRealEval_integer] using
      heval (physical a j) (fun i => (point a j i : ℝ))
  simpa only [hpoint] using hscore a ha

theorem exists_marked_diagram_kernel_restored_score
    [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
    [T2Space (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s + 1)))]
    [PseudoMetricSpace Q.Space] [PseudoMetricSpace E.Space]
    (Lip : ℝ≥0) (observable : X → D.RealGroup → ℂ)
    (hrecovery : ∀ x source, positiveImageSlice (D.markedTopQuotientDiagram E φ Q) Lip
      (observable x) (D.markedTopQuotientDiagram E φ Q source).2
        (D.markedTopQuotientDiagram E φ Q source).1 = observable x source)
    (hsurj : ∀ j, ∀ y ∈ E.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (q : Q.filtration.realification.PolynomialOrbit w)
    (marked : E.filtration.realification.PolynomialOrbit w)
    (heq : D.topQuotientMarkedOrbit E φ hφ Q hQ QF hQF q = E.topQuotientOrbit QF hQF marked)
    (externalAt : X → E.Space) (T : X → Q.Niltest w)
    (hT : ∀ x, (T x).UnitIntervalValued)
    (hobs : ∀ x, (T x).observable = positiveImageSlice
      (D.markedTopQuotientDiagram E φ Q) Lip (observable x) (externalAt x))
    (K : Submodule ℚ (L ⧸ D.filtration.layerIdeal (s + 1)))
    (hK : K ≤ Q.filtration.layer s)
    (hkernel : K ≤ LinearMap.ker (D.topQuotientMarkedMap E φ hφ).toLinearMap)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (localLaw : Ω → FiniteProbabilityWeights J)
    (physical : Ω → J → X) (point : Ω → J → σ → ℤ) (weight : X → ℂ)
    (hexternal : ∀ a ∈ H, ∀ j, externalAt (physical a j) = QuotientGroup.mk
      (E.filtration.realification.polynomialOrbitEval w (point a j) marked))
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hweight : ∀ a ∈ H, ∀ j, ‖weight (physical a j)‖ ≤ B)
    (hscore : ∀ a ∈ H, δ ≤ ((localLaw a).complexMean (fun j => weight (physical a j) *
      (((T (physical a j)).kernelProjection K hK).withOrbit q).eval (point a j))).re) :
    ∃ g : D.filtration.realification.PolynomialOrbit w,
      map (realLieHomToRat (realificationLieHom φ)).toLinearMap g.log = marked.log ∧
      ∃ H' : Finset Ω, H' ⊆ H ∧ 0 < outer.mass H' ∧
        δ / (2 * B) * outer.mass H ≤ outer.mass H' ∧
        ∀ a ∈ H', δ / 2 ≤ ((localLaw a).complexMean (fun j => weight (physical a j) *
          observable (physical a j)
            (D.filtration.realification.polynomialOrbitEval w (point a j) g))).re := by
  obtain ⟨z, hz, _, H', hsub, hpos, hmass, hs⟩ :=
    Niltest.exists_external_kernelProjection_restored_orbit T hT K hK q
      outer H hH localLaw physical point (fun a j => weight (physical a j))
      hB hδ hweight hscore
  have hzk : z.coord ∈
      (LinearMap.ker (D.topQuotientMarkedMap E φ hφ).toLinearMap).baseChange ℝ :=
    Submodule.baseChange_mono ℝ hkernel hz
  have hzmark := (NilpotentLieBCHGroup.coord_mem_realificationKernel_iff
    (hnil := Q.filtration.lowerCentralSeries_eq_bot)
    (hM := QF.filtration.lowerCentralSeries_eq_bot)
    (D.topQuotientMarkedMap E φ hφ) z).mp hzk
  let q' := Q.filtration.realification.constantGroupOrbit w z * q
  have hmark' : D.topQuotientMarkedOrbit E φ hφ Q hQ QF hQF q' =
      E.topQuotientOrbit QF hQF marked :=
    (D.topQuotientMarkedOrbit_left_mul_of_map_eq_one E φ hφ Q hQ QF hQF q z hzmark).trans heq
  have hs' : ∀ a ∈ H', δ / 2 ≤ ((localLaw a).complexMean (fun j => weight (physical a j) *
      positiveImageSlice (D.markedTopQuotientDiagram E φ Q) Lip (observable (physical a j))
        (externalAt (physical a j)) (QuotientGroup.mk
          (Q.filtration.realification.polynomialOrbitEval w (point a j) q')))).re := by
    intro a ha
    simpa only [Niltest.withLeftTranslatedOrbit, Niltest.withOrbit_eval, hobs] using hs a ha
  obtain ⟨g, _, hgmark, hgscore⟩ :=
    D.exists_marked_diagram_external_score_lift E φ hφ Q hQ QF hQF
      Lip observable hrecovery hsurj q' marked hmark' H' localLaw physical point weight
      externalAt (fun a ha => hexternal a (hsub ha)) hs'
  exact ⟨g, hgmark, H', hsub, hpos, hmass, hgscore⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeFrozenMarkedLocalMark
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M]

theorem sectionCorrectedPolynomial_map (φ : L →ₗ[ℚ] M) (S : M →ₗ[ℚ] L)
    (hS : Function.RightInverse S φ)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (q : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) :
    map ((φ.baseChange ℝ).restrictScalars ℚ) (sectionCorrectedPolynomial φ S p q) = q := by
  apply coefficients.injective
  ext a
  rw [coefficients_map, sectionCorrectedPolynomial_coefficients]
  change φ.baseChange ℝ (coefficients p a -
    S.baseChange ℝ (φ.baseChange ℝ (coefficients p a) - coefficients q a)) = _
  rw [map_sub, linearMap_baseChange_rightInverse φ S hS]
  abel

namespace NilpotentLieFiltration

variable {ι κ : Type*} {s : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (τ : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (w : σ → ℕ)

theorem real_projected_discrepancy_mem_shifted
    (p : F.realification.adaptedLieSubalgebra w)
    (q : G.realification.adaptedLieSubalgebra w)
    (hcompat : (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ
      (F.realPolynomialSymbolMap b ω hF w p) = G.realPolynomialSymbolMap c τ hG w q) :
    F.realification.filteredPolynomialMap G.realification
      (realLieHomToRat (realificationLieHom φ))
      (F.realificationLieHom_mem_layer G φ hφ) w p - q ∈
        G.realification.shiftedAdaptedIdeal w := by
  let r : G.realification.adaptedLieSubalgebra w :=
    F.realification.filteredPolynomialMap G.realification
      (realLieHomToRat (realificationLieHom φ))
      (F.realificationLieHom_mem_layer G φ hφ) w p
  have he : G.realSymbolOfPolynomial c τ hG w r.val =
      G.realSymbolOfPolynomial c τ hG w q.val := by
    calc
      _ = G.realSymbolOfPolynomial c τ hG w
        (map ((realificationLieHom φ).toLinearMap.restrictScalars ℚ) p.val) :=
        congrArg (G.realSymbolOfPolynomial c τ hG w)
          (F.realification.filteredPolynomialMap_coe G.realification
            (realLieHomToRat (realificationLieHom φ))
            (F.realificationLieHom_mem_layer G φ hφ) w p)
      _ = (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ
        (F.realPolynomialSymbolMap b ω hF w p) :=
        (F.realFilteredPolynomialSymbolMap_polynomial G φ hφ b ω hF c τ hG w p).symm
      _ = _ := hcompat
  have h := (G.realSymbolOfPolynomial_eq_iff_symbolMap_eq c τ hG w r q).mp he
  exact (G.realification.polynomialSymbolMap_eq_iff w r q).mp h

theorem sectionCorrectedPolynomial_prescribed_symbol
    (S : M →ₗ[ℚ] L) (hS : Function.RightInverse S φ)
    (hSlayer : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j)
    (x : F.RealPolynomialSymbol w) (q : G.realification.adaptedLieSubalgebra w)
    (hcompat : (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ x =
      G.realPolynomialSymbolMap c τ hG w q) :
    ∃ p : F.realification.adaptedLieSubalgebra w,
      p.val = sectionCorrectedPolynomial φ.toLinearMap S
        (F.realSymbolRepresentative b ω hF w x) q.val ∧
      F.realPolynomialSymbolMap b ω hF w p = x ∧
      F.realification.filteredPolynomialMap G.realification
        (realLieHomToRat (realificationLieHom φ))
        (F.realificationLieHom_mem_layer G φ hφ) w p = q := by
  let p₀ : F.realification.adaptedLieSubalgebra w :=
    F.realAdaptedSymbolRepresentative b ω hF w x
  have hp₀ : F.realPolynomialSymbolMap b ω hF w p₀ = x := by
    dsimp only [p₀]
    exact F.realPolynomialSymbolMap_representative b ω hF w x
  let φR : (ℝ ⊗[ℚ] L) →ₗ⁅ℚ⁆ (ℝ ⊗[ℚ] M) := realLieHomToRat (realificationLieHom φ)
  let hφR := F.realificationLieHom_mem_layer G φ hφ
  let δ : G.realification.adaptedLieSubalgebra w :=
    F.realification.filteredPolynomialMap G.realification φR hφR w p₀ - q
  have hδ : δ ∈ G.realification.shiftedAdaptedIdeal w := by
    apply F.real_projected_discrepancy_mem_shifted G φ hφ b ω hF c τ hG w p₀ q
    rw [hp₀]
    exact hcompat
  have hd (a : σ →₀ ℕ) :
      coefficients (map ((S.baseChange ℝ).restrictScalars ℚ) δ.val) a ∈
        F.realification.layer (Finsupp.weight w a + 1) := by
    rw [coefficients_map]
    exact baseChange_mem_of_mapsTo (G.layer (Finsupp.weight w a + 1))
      (F.layer (Finsupp.weight w a + 1)) S (hSlayer _) (hδ a)
  let d : F.realification.adaptedLieSubalgebra w :=
    ⟨map ((S.baseChange ℝ).restrictScalars ℚ) δ.val,
      fun a => F.realification.antitone (Nat.le_succ _) (hd a)⟩
  have hdz : F.realPolynomialSymbolMap b ω hF w d = 0 := by
    apply (F.realPolynomialSymbolMap_eq_zero_iff b ω hF w d).mpr
    exact (F.realification.polynomialSymbolMap_eq_zero_iff w d).mpr hd
  refine ⟨p₀ - d, rfl, ?_, ?_⟩
  · rw [map_sub, hdz, sub_zero]
    exact hp₀
  · apply Subtype.ext
    exact sectionCorrectedPolynomial_map φ.toLinearMap S hS
      (F.realSymbolRepresentative b ω hF w x) q.val

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)

theorem exists_filtered_linear_section
    (c : Basis κ ℚ M) (v : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {k | j ≤ v k}))
    (φ : L →ₗ[ℚ] M)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y) :
    ∃ S : M →ₗ[ℚ] L, Function.RightInverse S φ ∧
      ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j := by
  classical
  have hmem (k : κ) : c k ∈ G.layer (v k) := by
    rw [hG]
    exact Submodule.subset_span ⟨k, (show v k ≤ v k from le_rfl), rfl⟩
  choose x hx hφx using fun k => hsurj (v k) (c k) (hmem k)
  let S := c.constr ℚ x
  have hS (k : κ) : S (c k) = x k := c.constr_basis ℚ x k
  refine ⟨S, ?_, ?_⟩
  · have heq : φ.comp S = LinearMap.id := by
      apply c.ext
      intro k
      change φ (S (c k)) = c k
      rw [hS, hφx]
    intro y
    exact congrArg (fun f : M →ₗ[ℚ] M => f y) heq
  · intro j y hy
    have hle : G.layer j ≤ (F.layer j).comap S := by
      rw [hG]
      apply Submodule.span_le.mpr
      rintro _ ⟨k, hk, rfl⟩
      change S (c k) ∈ F.layer j
      rw [hS]
      exact F.antitone hk (hx k)
    exact hle hy

theorem exists_formal_marked_orbit_restoration
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (c : Basis κ ℚ M) (v : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {k | j ≤ v k}))
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    (w : σ → ℕ) (g : F.realification.PolynomialOrbit w)
    (q : G.realification.PolynomialOrbit w) :
    ∃ restored : F.realification.PolynomialOrbit w,
      map ((realificationLieHom φ).toLinearMap.restrictScalars ℚ) restored.log = q.log ∧
      (∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := F.lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot) φ
          (F.realification.polynomialOrbitRealEval w z restored) =
            G.realification.polynomialOrbitRealEval w z q) ∧
      ∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := F.lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot) φ
          (F.realification.polynomialOrbitRealEval w z g) =
            G.realification.polynomialOrbitRealEval w z q →
        F.realification.polynomialOrbitRealEval w z restored =
          F.realification.polynomialOrbitRealEval w z g := by
  obtain ⟨S, hS, hSlayer⟩ := F.exists_filtered_linear_section G c v hG φ.toLinearMap hsurj
  let P := sectionCorrectedPolynomial φ.toLinearMap S g.log q.log
  have hP : F.realification.Adapted w P := by
    apply (F.realification.adapted_iff_coefficients w P).mpr
    intro a
    rw [show P = sectionCorrectedPolynomial φ.toLinearMap S g.log q.log from rfl,
      sectionCorrectedPolynomial_coefficients]
    apply Submodule.sub_mem
    · exact (F.realification.adapted_iff_coefficients w g.log).mp g.adapted a
    · apply baseChange_mem_of_mapsTo (G.layer (Finsupp.weight w a))
        (F.layer (Finsupp.weight w a)) S (hSlayer _)
      apply Submodule.sub_mem
      · exact F.realificationLieHom_mem_layer G φ hφ _ _
          ((F.realification.adapted_iff_coefficients w g.log).mp g.adapted a)
      · exact (G.realification.adapted_iff_coefficients w q.log).mp q.adapted a
  let restored := polynomialOrbitOfLog P hP
  have hm : map ((realificationLieHom φ).toLinearMap.restrictScalars ℚ) restored.log = q.log :=
    sectionCorrectedPolynomial_map φ.toLinearMap S hS g.log q.log
  refine ⟨restored, hm, ?_, ?_⟩
  · intro z
    apply NilpotentLieBCHGroup.ext
    change realificationLieHom φ (eval₂ z P) = eval₂ z q.log
    rw [← hm]
    exact (eval₂_map (realificationLieHom φ).toLinearMap z P).symm
  · intro z hz
    have hc := congrArg NilpotentLieBCHGroup.coord hz
    change φ.toLinearMap.baseChange ℝ (eval₂ z g.log) = eval₂ z q.log at hc
    apply NilpotentLieBCHGroup.ext
    change eval₂ z P = eval₂ z g.log
    dsimp only [P, sectionCorrectedPolynomial]
    rw [map_sub, eval₂_map, map_sub, eval₂_map, hc, sub_self, map_zero, sub_zero]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem externalCandidate_stepZero_coord_eq_zero (F : NilpotentLieFiltration L 0)
    (x : L) : x = 0 := by
  have hx : x ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
  simpa only [F.terminal, Submodule.mem_bot] using hx

theorem externalCandidate_stepZero_group_eq_one (F : NilpotentLieFiltration L 0)
    (g : F.Group) : g = 1 := by
  apply NilpotentLieBCHGroup.ext
  exact F.externalCandidate_stepZero_coord_eq_zero g.coord

end Erdos3.NilpotentLieFiltration

namespace Erdos3.RationalFilteredNilmanifold

open VectorPolynomial
open scoped TensorProduct

variable {L M σ τ X Ω : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {d : ℕ}
    (D : RationalFilteredNilmanifold L 0 d)
    (G : NilpotentLieFiltration M 0)

theorem exists_step_zero_external_marked_candidate
    (φ : L →ₗ⁅ℚ⁆ M) (w : σ → ℕ) (v : τ → ℕ)
    (mark : G.realification.PolynomialOrbit w)
    (observable : X → D.Space → ℂ)
    (localOrbit : Ω → D.filtration.realification.PolynomialOrbit v) :
    ∃ ambient : D.filtration.realification.PolynomialOrbit w,
      map ((realificationLieHom φ).toLinearMap.restrictScalars ℚ) ambient.log = mark.log ∧
      ∀ (a : Ω) (x : X) (u : σ → ℝ) (z : τ → ℝ),
        observable x (QuotientGroup.mk
          (D.filtration.realification.polynomialOrbitRealEval w u ambient)) =
        observable x (QuotientGroup.mk
          (D.filtration.realification.polynomialOrbitRealEval v z (localOrbit a))) := by
  refine ⟨1, ?_, ?_⟩
  · apply coefficients.injective
    ext α
    rw [coefficients_map]
    exact (G.realification.externalCandidate_stepZero_coord_eq_zero _).trans
      (G.realification.externalCandidate_stepZero_coord_eq_zero _).symm
  · intro a x u z
    exact congrArg (fun g : D.RealGroup => observable x (QuotientGroup.mk g))
      ((D.filtration.realification.externalCandidate_stepZero_group_eq_one _).trans
        (D.filtration.realification.externalCandidate_stepZero_group_eq_one _).symm)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial NilpotentLieFiltration NilpotentLieBCHGroup
open scoped TensorProduct

variable {L M σ κ Ω J X : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d n t : ℕ}
    (D : RationalFilteredNilmanifold L s d)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) s n)
    (hEF : E.filtration = D.filtration.gradedRefiltration W)

noncomputable def includedRefilteredOrbit (w : σ → ℕ)
    (g : E.filtration.realification.PolynomialOrbit w) :
    D.filtration.realification.PolynomialOrbit w :=
  polynomialOrbitOfLog
    (map ((realificationLieHom (D.filtration.gradedRefiltrationSubalgebra W).incl).toLinearMap.restrictScalars ℚ) g.log)
    (E.filtration.realification.adapted_map D.filtration.realification _
      (E.filtration.realificationLieHom_mem_layer D.filtration
        (D.filtration.gradedRefiltrationSubalgebra W).incl (by
          intro j x hx
          apply D.filtration.gradedRefiltrationLayer_le W j
          exact (D.filtration.mem_gradedRefiltration_layer W j x).mp (hEF ▸ hx))) w g.adapted)

@[simp] theorem includedRefilteredOrbit_log (w : σ → ℕ)
    (g : E.filtration.realification.PolynomialOrbit w) :
    (D.includedRefilteredOrbit W E hEF w g).log =
      map ((realificationLieHom (D.filtration.gradedRefiltrationSubalgebra W).incl).toLinearMap.restrictScalars ℚ) g.log := rfl

theorem includedRefilteredOrbit_realEval (w : σ → ℕ)
    (g : E.filtration.realification.PolynomialOrbit w) (x : σ → ℝ) :
    D.filtration.realification.polynomialOrbitRealEval w x
        (D.includedRefilteredOrbit W E hEF w g) =
      realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (D.filtration.gradedRefiltrationSubalgebra W).incl
        (E.filtration.realification.polynomialOrbitRealEval w x g) := by
  apply NilpotentLieBCHGroup.ext
  exact eval₂_map (realificationLieHom
    (D.filtration.gradedRefiltrationSubalgebra W).incl).toLinearMap x g.log

noncomputable def externalCandidateOrbit (w : σ → ℕ)
    (left right : D.filtration.realification.PolynomialOrbit w)
    (middle : E.filtration.realification.PolynomialOrbit w) :
    D.filtration.realification.PolynomialOrbit w :=
  left * D.includedRefilteredOrbit W E hEF w middle * right

theorem externalCandidateOrbit_realEval (w : σ → ℕ)
    (left right : D.filtration.realification.PolynomialOrbit w)
    (middle : E.filtration.realification.PolynomialOrbit w) (x : σ → ℝ) :
    D.filtration.realification.polynomialOrbitRealEval w x
        (D.externalCandidateOrbit W E hEF w left right middle) =
      D.filtration.realification.polynomialOrbitRealEval w x left *
        realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot)
          (D.filtration.gradedRefiltrationSubalgebra W).incl
          (E.filtration.realification.polynomialOrbitRealEval w x middle) *
      D.filtration.realification.polynomialOrbitRealEval w x right := by
  simp only [externalCandidateOrbit, map_mul, includedRefilteredOrbit_realEval]

theorem externalCandidateOrbit_mark_realEval
    (G : NilpotentLieFiltration M t) (φ : L →ₗ⁅ℚ⁆ M)
    (w : σ → ℕ) (left right : D.filtration.realification.PolynomialOrbit w)
    (middle : E.filtration.realification.PolynomialOrbit w) (x : σ → ℝ) :
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := G.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitRealEval w x
        (D.externalCandidateOrbit W E hEF w left right middle)) =
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := G.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitRealEval w x left) *
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := G.lowerCentralSeries_eq_bot) φ
      (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (D.filtration.gradedRefiltrationSubalgebra W).incl
        (E.filtration.realification.polynomialOrbitRealEval w x middle)) *
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := G.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitRealEval w x right) := by
  rw [externalCandidateOrbit_realEval, map_mul, map_mul]

theorem exists_restored_external_candidate_of_frozen_score [Fintype J]
    (G : NilpotentLieFiltration M t) (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ G.layer j)
    (c : Basis κ ℚ M) (v : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {k | j ≤ v k}))
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (w : σ → ℕ) (left right : D.filtration.realification.PolynomialOrbit w)
    (middle : E.filtration.realification.PolynomialOrbit w)
    (marked : G.realification.PolynomialOrbit w)
    (H : Finset Ω) (localLaw : Ω → FiniteProbabilityWeights J)
    (physical : Ω → J → X) (point : Ω → J → σ → ℤ)
    (leftAt rightAt : X → D.RealGroup)
    (hleft : ∀ a ∈ H, ∀ j,
      D.filtration.realification.polynomialOrbitEval w (point a j) left = leftAt (physical a j))
    (hright : ∀ a ∈ H, ∀ j,
      D.filtration.realification.polynomialOrbitEval w (point a j) right = rightAt (physical a j))
    (hmark : ∀ a ∈ H, ∀ j,
      realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := G.lowerCentralSeries_eq_bot) φ
        (leftAt (physical a j) *
          realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
            (hM := D.filtration.lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl
            (E.filtration.realification.polynomialOrbitEval w (point a j) middle) *
          rightAt (physical a j)) =
        G.realification.polynomialOrbitEval w (point a j) marked)
    (observable : X → D.Space → ℂ) (weight : X → ℂ) {δ : ℝ}
    (hscore : ∀ a ∈ H, δ ≤ ((localLaw a).complexMean (fun j => weight (physical a j) *
      observable (physical a j) (QuotientGroup.mk
        (leftAt (physical a j) *
          realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
            (hM := D.filtration.lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl
            (E.filtration.realification.polynomialOrbitEval w (point a j) middle) *
          rightAt (physical a j))))).re) :
    ∃ restored : D.filtration.realification.PolynomialOrbit w,
      map (realLieHomToRat (realificationLieHom φ)).toLinearMap restored.log = marked.log ∧
      (∀ x : σ → ℝ, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := G.lowerCentralSeries_eq_bot) φ
        (D.filtration.realification.polynomialOrbitRealEval w x restored) =
          G.realification.polynomialOrbitRealEval w x marked) ∧
      (∀ x : σ → ℝ, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := G.lowerCentralSeries_eq_bot) φ
        (D.filtration.realification.polynomialOrbitRealEval w x
          (D.externalCandidateOrbit W E hEF w left right middle)) =
            G.realification.polynomialOrbitRealEval w x marked →
        D.filtration.realification.polynomialOrbitRealEval w x restored =
          D.filtration.realification.polynomialOrbitRealEval w x
            (D.externalCandidateOrbit W E hEF w left right middle)) ∧
      (∀ a ∈ H, ∀ j,
        D.filtration.realification.polynomialOrbitEval w (point a j) restored =
          leftAt (physical a j) *
            realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
              (hM := D.filtration.lowerCentralSeries_eq_bot)
              (D.filtration.gradedRefiltrationSubalgebra W).incl
              (E.filtration.realification.polynomialOrbitEval w (point a j) middle) *
            rightAt (physical a j)) ∧
      ∀ a ∈ H, δ ≤ ((localLaw a).complexMean (fun j => weight (physical a j) *
        observable (physical a j) (QuotientGroup.mk
          (D.filtration.realification.polynomialOrbitEval w (point a j) restored)))).re := by
  let candidate := D.externalCandidateOrbit W E hEF w left right middle
  obtain ⟨restored, hm, hglobal, hkeep⟩ :=
    D.filtration.exists_formal_marked_orbit_restoration G φ hφ c v hG hsurj w candidate marked
  have heval (a : Ω) (ha : a ∈ H) (j : J) :
      D.filtration.realification.polynomialOrbitEval w (point a j) candidate =
        leftAt (physical a j) *
          realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
            (hM := D.filtration.lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl
            (E.filtration.realification.polynomialOrbitEval w (point a j) middle) *
          rightAt (physical a j) := by
    simpa only [polynomialOrbitRealEval_integer, hleft a ha j, hright a ha j] using
      D.externalCandidateOrbit_realEval W E hEF w left right middle (fun i => (point a j i : ℝ))
  have hretained (a : Ω) (ha : a ∈ H) (j : J) :
      D.filtration.realification.polynomialOrbitEval w (point a j) restored =
        leftAt (physical a j) *
          realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
            (hM := D.filtration.lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl
            (E.filtration.realification.polynomialOrbitEval w (point a j) middle) *
          rightAt (physical a j) := by
    have hk := hkeep (fun i => (point a j i : ℝ)) (by
      simpa only [polynomialOrbitRealEval_integer, heval a ha j] using hmark a ha j)
    simpa only [polynomialOrbitRealEval_integer, heval a ha j] using hk
  refine ⟨restored, hm, hglobal, hkeep, hretained, ?_⟩
  intro a ha
  simpa only [hretained a ha] using hscore a ha

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

theorem formal_mark_realEval
    {L M σ : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s t : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (φ : L →ₗ⁅ℚ⁆ M) (w : σ → ℕ)
    (g : F.realification.PolynomialOrbit w) (marked : G.realification.PolynomialOrbit w)
    (hm : map (realLieHomToRat (realificationLieHom φ)).toLinearMap g.log = marked.log)
    (x : σ → ℝ) :
    realificationMap (hnil := F.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ (F.realification.polynomialOrbitRealEval w x g) =
      G.realification.polynomialOrbitRealEval w x marked := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom φ (eval₂ x g.log) = eval₂ x marked.log
  rw [← hm]
  exact (eval₂_map (realificationLieHom φ).toLinearMap x g.log).symm

theorem formal_mark_of_realEval
    {L M σ : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s t : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (φ : L →ₗ⁅ℚ⁆ M) (w : σ → ℕ)
    (g : F.realification.PolynomialOrbit w) (marked : G.realification.PolynomialOrbit w)
    (hm : ∀ x : σ → ℝ, realificationMap (hnil := F.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ (F.realification.polynomialOrbitRealEval w x g) =
      G.realification.polynomialOrbitRealEval w x marked) :
    map (realLieHomToRat (realificationLieHom φ)).toLinearMap g.log = marked.log := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval₂_zero (K := ℝ)
  intro x
  rw [map_sub]
  apply sub_eq_zero.mpr
  calc
    _ = realificationLieHom φ (eval₂ x g.log) :=
      eval₂_map (realificationLieHom φ).toLinearMap x _
    _ = _ := congrArg NilpotentLieBCHGroup.coord (hm x)

end Erdos3.NilpotentLieFiltration

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial NilpotentLieFiltration NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L M σ ι κ Ω J X : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nE nF : ℕ}
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nE)
    (hE : E.filtration = D.filtration.gradedRefiltration W)

variable (EF : RationalFilteredNilmanifold
    (Fmark.filtration.gradedRefiltrationSubalgebra (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (hEF : EF.filtration = Fmark.filtration.gradedRefiltration (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))

include hφ

attribute [local irreducible] NilpotentLieFiltration.associatedGradedMap
  NilpotentLieFiltration.gradedRefiltrationMap
  includedRefilteredOrbit externalCandidateOrbit

theorem refiltered_mark_realification_commutes (z : E.RealGroup) :
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ
      (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (D.filtration.gradedRefiltrationSubalgebra W).incl z) =
    realificationMap (hnil := EF.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.filtration.lowerCentralSeries_eq_bot)
      (Fmark.filtration.gradedRefiltrationSubalgebra (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))).incl
      (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := EF.filtration.lowerCentralSeries_eq_bot) (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) z) := by
  have hc : φ.toLinearMap.comp (D.filtration.gradedRefiltrationSubalgebra W).incl.toLinearMap =
      (Fmark.filtration.gradedRefiltrationSubalgebra (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))).incl.toLinearMap.comp ((D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)).toLinearMap := by
    ext x
    exact (D.filtration.gradedRefiltrationMap_apply Fmark.filtration φ hφ W x).symm
  have he := congrArg (fun g => g.baseChange ℝ) hc
  apply NilpotentLieBCHGroup.ext
  change φ.toLinearMap.baseChange ℝ
      ((D.filtration.gradedRefiltrationSubalgebra W).incl.toLinearMap.baseChange ℝ z.coord) =
    (Fmark.filtration.gradedRefiltrationSubalgebra (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))).incl.toLinearMap.baseChange ℝ
      (((D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)).toLinearMap.baseChange ℝ z.coord)
  simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply] using
    congrArg (fun g => g z.coord) he

theorem externalCandidateOrbit_marked_realEval (w : σ → ℕ)
    (left right : D.filtration.realification.PolynomialOrbit w)
    (leftMarked rightMarked : Fmark.filtration.realification.PolynomialOrbit w)
    (hleft : map (realLieHomToRat (realificationLieHom φ)).toLinearMap left.log = leftMarked.log)
    (hright : map (realLieHomToRat (realificationLieHom φ)).toLinearMap right.log = rightMarked.log)
    (middle : E.filtration.realification.PolynomialOrbit w)
    (markedMiddle : EF.filtration.realification.PolynomialOrbit w)
    (hmiddle : map (realLieHomToRat (realificationLieHom (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W))).toLinearMap middle.log = markedMiddle.log) (x : σ → ℝ) :
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitRealEval w x
        (D.externalCandidateOrbit W E hE w left right middle)) =
      Fmark.filtration.realification.polynomialOrbitRealEval w x
        (Fmark.externalCandidateOrbit
          (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)) EF hEF
          w leftMarked rightMarked markedMiddle) := by
  have hl := D.filtration.formal_mark_realEval Fmark.filtration φ w left leftMarked hleft x
  have hr := D.filtration.formal_mark_realEval Fmark.filtration φ w right rightMarked hright x
  have hm := E.filtration.formal_mark_realEval EF.filtration
    (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) w middle markedMiddle hmiddle x
  rw [D.externalCandidateOrbit_realEval, Fmark.externalCandidateOrbit_realEval]
  simp only [map_mul, hl, hr,
    D.refiltered_mark_realification_commutes Fmark φ hφ W E EF, hm]

theorem externalCandidateOrbit_formal_mark (w : σ → ℕ)
    (left right : D.filtration.realification.PolynomialOrbit w)
    (leftMarked rightMarked : Fmark.filtration.realification.PolynomialOrbit w)
    (hleft : map (realLieHomToRat (realificationLieHom φ)).toLinearMap left.log = leftMarked.log)
    (hright : map (realLieHomToRat (realificationLieHom φ)).toLinearMap right.log = rightMarked.log)
    (middle : E.filtration.realification.PolynomialOrbit w)
    (markedMiddle : EF.filtration.realification.PolynomialOrbit w)
    (hmiddle : map (realLieHomToRat (realificationLieHom (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W))).toLinearMap middle.log = markedMiddle.log) :
    map (realLieHomToRat (realificationLieHom φ)).toLinearMap
        (D.externalCandidateOrbit W E hE w left right middle).log =
      (Fmark.externalCandidateOrbit (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)) EF hEF w leftMarked rightMarked markedMiddle).log := by
  apply D.filtration.formal_mark_of_realEval Fmark.filtration φ w
  intro x
  exact D.externalCandidateOrbit_marked_realEval Fmark φ hφ W E hE EF hEF
    w left right leftMarked rightMarked hleft hright middle markedMiddle hmiddle x

theorem exists_ambient_restored_candidate_of_marked_quotient_score [Fintype J]
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.filtration.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis b ω hD) ω W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    {nQ nQF : ℕ}
    (Q : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s nQ)
    (hQ : Q.filtration = E.filtration.quotientTop)
    (QF : RationalFilteredNilmanifold
      ((Fmark.filtration.gradedRefiltrationSubalgebra (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) ⧸ EF.filtration.layerIdeal (s + 1)) s nQF)
    (hQF : QF.filtration = EF.filtration.quotientTop)
    [PseudoMetricSpace Q.Space] [PseudoMetricSpace EF.Space]
    (w : σ → ℕ) (q : Q.filtration.realification.PolynomialOrbit w)
    (markedMiddle : EF.filtration.realification.PolynomialOrbit w)
    (hcompat : E.topQuotientMarkedOrbit EF (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)
      (D.refilteredMarkedMap_mem_layer Fmark φ hφ W E hE EF hEF) Q hQ QF hQF q =
      EF.topQuotientOrbit QF hQF markedMiddle)
    (left right : D.filtration.realification.PolynomialOrbit w)
    (leftMarked rightMarked desiredMark : Fmark.filtration.realification.PolynomialOrbit w)
    (hleftMark : map (realLieHomToRat (realificationLieHom φ)).toLinearMap left.log = leftMarked.log)
    (hrightMark : map (realLieHomToRat (realificationLieHom φ)).toLinearMap right.log = rightMarked.log)
    (H : Finset Ω) (localLaw : Ω → FiniteProbabilityWeights J)
    (physical : Ω → J → X) (point : Ω → J → σ → ℤ)
    (leftAt rightAt : X → D.RealGroup)
    (hleft : ∀ a ∈ H, ∀ j,
      D.filtration.realification.polynomialOrbitEval w (point a j) left = leftAt (physical a j))
    (hright : ∀ a ∈ H, ∀ j,
      D.filtration.realification.polynomialOrbitEval w (point a j) right = rightAt (physical a j))
    (hmarkAgree : ∀ a ∈ H, ∀ j,
      Fmark.filtration.realification.polynomialOrbitEval w (point a j)
        (Fmark.externalCandidateOrbit (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)) EF hEF w leftMarked rightMarked markedMiddle) =
      Fmark.filtration.realification.polynomialOrbitEval w (point a j) desiredMark)
    (observable : X → D.Space → ℂ) (weight : X → ℂ) (K : ℝ≥0)
    (externalAt : X → EF.Space)
    (hexternal : ∀ a ∈ H, ∀ j, externalAt (physical a j) = QuotientGroup.mk
      (EF.filtration.realification.polynomialOrbitEval w (point a j) markedMiddle))
    (hrecovery : ∀ x source, positiveImageSlice (E.markedTopQuotientDiagram EF (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q) K
      (fun z => observable x (QuotientGroup.mk (leftAt x *
        realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot)
          (D.filtration.gradedRefiltrationSubalgebra W).incl z * rightAt x)))
      (E.markedTopQuotientDiagram EF (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q source).2
      (E.markedTopQuotientDiagram EF (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q source).1 =
      observable x (QuotientGroup.mk (leftAt x *
        realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot)
          (D.filtration.gradedRefiltrationSubalgebra W).incl source * rightAt x)))
    {δ : ℝ}
    (hscore : ∀ a ∈ H, δ ≤ ((localLaw a).complexMean (fun j => weight (physical a j) *
      positiveImageSlice (E.markedTopQuotientDiagram EF (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Q) K
        (fun z => observable (physical a j) (QuotientGroup.mk (leftAt (physical a j) *
          realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
            (hM := D.filtration.lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl z * rightAt (physical a j))))
        (externalAt (physical a j)) (QuotientGroup.mk
          (Q.filtration.realification.polynomialOrbitEval w (point a j) q)))).re) :
    ∃ restored : D.filtration.realification.PolynomialOrbit w,
      map (realLieHomToRat (realificationLieHom φ)).toLinearMap restored.log = desiredMark.log ∧
      (∀ x : σ → ℝ, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ
        (D.filtration.realification.polynomialOrbitRealEval w x restored) =
          Fmark.filtration.realification.polynomialOrbitRealEval w x desiredMark) ∧
      ∀ a ∈ H, δ ≤ ((localLaw a).complexMean (fun j => weight (physical a j) *
        observable (physical a j) (QuotientGroup.mk
          (D.filtration.realification.polynomialOrbitEval w (point a j) restored)))).re := by
  let frozen : X → E.RealGroup → ℂ := fun x z => observable x (QuotientGroup.mk
    (leftAt x * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot)
      (D.filtration.gradedRefiltrationSubalgebra W).incl z * rightAt x))
  obtain ⟨middle, _, hmiddle, hmiddleScore⟩ :=
    E.exists_marked_diagram_external_score_lift EF (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)
      (D.refilteredMarkedMap_mem_layer Fmark φ hφ W E hE EF hEF) Q hQ QF hQF
      K frozen hrecovery
      (D.refilteredMarkedMap_layer_surjective Fmark φ hφ W E hE EF hEF
        b ω hD c ν hF hW hsurj)
      q markedMiddle hcompat H localLaw physical point weight externalAt hexternal hscore
  have hformal := D.externalCandidateOrbit_formal_mark Fmark φ hφ W E hE EF hEF
    w left right leftMarked rightMarked hleftMark hrightMark middle markedMiddle hmiddle
  have hsiteMark : ∀ a ∈ H, ∀ j,
      realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ
        (leftAt (physical a j) *
          realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
            (hM := D.filtration.lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl
            (E.filtration.realification.polynomialOrbitEval w (point a j) middle) *
          rightAt (physical a j)) =
        Fmark.filtration.realification.polynomialOrbitEval w (point a j) desiredMark := by
    intro a ha j
    have he := D.filtration.formal_mark_realEval Fmark.filtration φ w
      (D.externalCandidateOrbit W E hE w left right middle)
      (Fmark.externalCandidateOrbit (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)) EF hEF w leftMarked rightMarked markedMiddle)
      hformal (fun i => (point a j i : ℝ))
    rw [D.externalCandidateOrbit_realEval] at he
    simpa only [polynomialOrbitRealEval_integer, hleft a ha j, hright a ha j,
      hmarkAgree a ha j] using he
  obtain ⟨restored, hm, hglobal, _, _, hscores⟩ :=
    D.exists_restored_external_candidate_of_frozen_score W E hE Fmark.filtration φ hφ
      c ν hF hsurj w left right middle desiredMark H localLaw physical point leftAt rightAt
      hleft hright hsiteMark observable weight hmiddleScore
  exact ⟨restored, hm, hglobal, hscores⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ η L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (S : M →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j)
    (hsection : Function.RightInverse S φ)

include hsection

theorem frozenMarkedOuter_product_mark_eq
    (v : η → ℕ)
    (g E P R : (F.realification.adaptedPolynomialFiltration v).Group)
    (hfactor : E * P * R = g)
    (EF RF : (G.realification.adaptedPolynomialFiltration v).Group)
    (hE : F.realPolynomialGroupMap G φ hφ v E = EF)
    (hR : F.realPolynomialGroupMap G φ hφ v R = RF)
    (w : σ → ℕ) (leftMark rightMark : G.realification.PolynomialOrbit w)
    (kE kR : F.realification.Group)
    (hkE : realificationMap (hnil := F.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ kE = 1)
    (hkR : realificationMap (hnil := F.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ kR = 1)
    (x : η → ℝ) (y : σ → ℝ)
    (hleft : G.adaptedPolynomialRealValueHom v x EF =
      G.realification.polynomialOrbitRealEval w y leftMark)
    (hright : G.adaptedPolynomialRealValueHom v x RF =
      G.realification.polynomialOrbitRealEval w y rightMark) :
    realificationMap (hnil := F.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ
      (F.realification.polynomialOrbitRealEval w y
          (F.frozenMarkedLeftOrbit G w S hS leftMark kE) *
        F.adaptedPolynomialRealValueHom v x P *
        F.realification.polynomialOrbitRealEval w y
          (F.frozenMarkedRightOrbit G w S hS rightMark kR)) =
      realificationMap (hnil := F.lowerCentralSeries_eq_bot)
        (hM := G.lowerCentralSeries_eq_bot) φ
        (F.adaptedPolynomialRealValueHom v x g) := by
  have hl := F.formal_mark_realEval G φ w
    (F.frozenMarkedLeftOrbit G w S hS leftMark kE) leftMark
    (F.frozenMarkedLeftOrbit_formal_mark G w S hS φ hφ hsection leftMark kE hkE) y
  have hr := F.formal_mark_realEval G φ w
    (F.frozenMarkedRightOrbit G w S hS rightMark kR) rightMark
    (F.frozenMarkedRightOrbit_formal_mark G w S hS φ hφ hsection rightMark kR hkR) y
  rw [← hfactor]
  simp only [map_mul, hl, hr]
  rw [← F.realPolynomialGroupMap_value G φ hφ v E x,
    ← F.realPolynomialGroupMap_value G φ hφ v R x, hE, hR, hleft, hright]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PrecenterForecastNativePartners
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators

structure CenteredForecastModel (X : Type*) where
  nterms : ℕ
  positive : 0 < nterms
  models : Fin nterms → X → ℂ
  coefficient : Fin nterms → ℝ
  residual : X → ℂ

variable {X Y F : Type*} [Fintype X] [MeasurableSpace Y]

def CenteredForecastModelBounds
    (jointLaw : Measure Y) (native : Set (X → ℂ))
    (reference : FiniteProbabilityWeights X) (forecast : F → X → ℂ)
    (localSeminorm : (X → ℂ) → ℝ)
    (selectedLocal : (X → ℂ) → (Y → ℂ) → Prop)
    (input : X → ℂ) (coefficientBound residualBound termBound : ℝ)
    (model : CenteredForecastModel X) : Prop :=
  (∀ i, model.models i ∈ native) ∧
  input = (∑ i, model.coefficient i • model.models i) + model.residual ∧
  (∑ i, |model.coefficient i|) ≤ coefficientBound ∧
  localSeminorm model.residual ≤ residualBound ∧
  (∀ f, ‖reference.correlation model.residual (forecast f)‖ ≤ residualBound) ∧
  (model.nterms : ℝ) ≤ termBound ∧
  ∀ errLocal : Y → ℂ, Measurable errLocal → selectedLocal model.residual errLocal →
    Integrable errLocal jointLaw ∧ (∫ y, ‖errLocal y‖ ∂jointLaw) ≤ residualBound

theorem exists_centeredFiniteForecastModels
    {Branch : Type*}
    (jointLaw : Measure Y) (native : Set (X → ℂ))
    (reference : FiniteProbabilityWeights X) (forecast : F → X → ℂ)
    (localSeminorm : (X → ℂ) → ℝ)
    (selectedLocal : (X → ℂ) → (Y → ℂ) → Prop)
    (input : Branch → X → ℂ) (inputBound coefficientBound residualBound termBound : ℝ)
    (hinput : ∀ b x, ‖input b x‖ ≤ inputBound)
    (hmodel : ∀ f : X → ℂ, (∀ x, ‖f x‖ ≤ inputBound) →
      ∃ model : CenteredForecastModel X,
        CenteredForecastModelBounds jointLaw native reference forecast localSeminorm
          selectedLocal f coefficientBound residualBound termBound model) :
    ∃ models : Branch → CenteredForecastModel X, ∀ b,
      CenteredForecastModelBounds jointLaw native reference forecast localSeminorm
        selectedLocal (input b) coefficientBound residualBound termBound (models b) := by
  classical
  exact Classical.skolem.mp (fun b => hmodel (input b) (hinput b))

theorem centeredFiniteForecastModels_integral_sum_norm_le
    {Branch : Type*} [Fintype Branch]
    (jointLaw : Measure Y) (native : Set (X → ℂ))
    (reference : FiniteProbabilityWeights X) (forecast : F → X → ℂ)
    (localSeminorm : (X → ℂ) → ℝ)
    (selectedLocal : (X → ℂ) → (Y → ℂ) → Prop)
    (input : Branch → X → ℂ) (coefficientBound residualBound termBound : ℝ)
    (models : Branch → CenteredForecastModel X)
    (hmodels : ∀ b, CenteredForecastModelBounds jointLaw native reference forecast
      localSeminorm selectedLocal (input b) coefficientBound residualBound termBound (models b))
    (errLocal : Branch → Y → ℂ) (hmeas : ∀ b, Measurable (errLocal b))
    (hselected : ∀ b, selectedLocal (models b).residual (errLocal b)) :
    (∀ b, Integrable (errLocal b) jointLaw) ∧
    Integrable (fun y => ∑ b, ‖errLocal b y‖) jointLaw ∧
    (∫ y, ∑ b, ‖errLocal b y‖ ∂jointLaw) ≤
      (Fintype.card Branch : ℝ) * residualBound := by
  have hlocal (b : Branch) := (hmodels b).2.2.2.2.2.2 (errLocal b) (hmeas b) (hselected b)
  refine ⟨fun b => (hlocal b).1,
    integrable_finsetSum _ (fun b _ => (hlocal b).1.norm), ?_⟩
  rw [integral_finsetSum _ (fun b _ => (hlocal b).1.norm)]
  calc
    _ ≤ ∑ _b : Branch, residualBound := Finset.sum_le_sum (fun b _ => (hlocal b).2)
    _ = _ := by simp

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators

def centeredFiniteForecastResidualBadSet {Y Branch : Type*} [Fintype Branch]
    (errLocal : Branch → Y → ℂ) (δ : ℝ) : Set Y :=
  {y | δ < ∑ b, ‖errLocal b y‖}

theorem centeredFiniteForecastResidualBadSet_bound
    {Y Branch : Type*} [MeasurableSpace Y] [Fintype Branch]
    (jointLaw : Measure Y) [IsFiniteMeasure jointLaw]
    (errLocal : Branch → Y → ℂ) (hmeas : ∀ b, Measurable (errLocal b))
    (hint : Integrable (fun y => ∑ b, ‖errLocal b y‖) jointLaw)
    {residualBound δ : ℝ}
    (hintegral : (∫ y, ∑ b, ‖errLocal b y‖ ∂jointLaw) ≤
      (Fintype.card Branch : ℝ) * residualBound)
    (hδ : 0 < δ) :
    MeasurableSet (centeredFiniteForecastResidualBadSet errLocal δ) ∧
      jointLaw.real (centeredFiniteForecastResidualBadSet errLocal δ) ≤
        (Fintype.card Branch : ℝ) * residualBound / δ ∧
      ∀ y ∉ centeredFiniteForecastResidualBadSet errLocal δ, ∀ b, ‖errLocal b y‖ ≤ δ := by
  classical
  have hsum : Measurable (fun y => ∑ b, ‖errLocal b y‖) :=
    Finset.measurable_sum _ (fun b _ => (hmeas b).norm)
  have hnonneg : ∀ y, 0 ≤ ∑ b, ‖errLocal b y‖ :=
    fun y => Finset.sum_nonneg (fun b _ => norm_nonneg (errLocal b y))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all jointLaw hnonneg) hint δ
  refine ⟨measurableSet_lt measurable_const hsum, ?_, ?_⟩
  · calc
      jointLaw.real (centeredFiniteForecastResidualBadSet errLocal δ) ≤
          jointLaw.real {y | δ ≤ ∑ b, ‖errLocal b y‖} :=
        measureReal_mono (fun y hy => show δ ≤ ∑ b, ‖errLocal b y‖ from le_of_lt hy)
      _ ≤ (∫ y, ∑ b, ‖errLocal b y‖ ∂jointLaw) / δ :=
        (le_div_iff₀ hδ).mpr (by simpa only [mul_comm] using hmarkov)
      _ ≤ (Fintype.card Branch : ℝ) * residualBound / δ :=
        div_le_div_of_nonneg_right hintegral hδ.le
  · intro y hy b
    have hsumBound : (∑ b, ‖errLocal b y‖) ≤ δ := le_of_not_gt hy
    exact (Finset.single_le_sum (fun b _ => norm_nonneg (errLocal b y))
      (Finset.mem_univ b)).trans hsumBound

theorem centeredFiniteForecastModels_residualBadSet
    {X Y F Branch : Type*} [Fintype X] [MeasurableSpace Y] [Fintype Branch]
    (jointLaw : Measure Y) [IsFiniteMeasure jointLaw]
    (native : Set (X → ℂ)) (reference : FiniteProbabilityWeights X)
    (forecast : F → X → ℂ) (localSeminorm : (X → ℂ) → ℝ)
    (selectedLocal : (X → ℂ) → (Y → ℂ) → Prop)
    (input : Branch → X → ℂ) (coefficientBound termBound : ℝ)
    (models : Branch → CenteredForecastModel X)
    {u E Bbranch gainLog gain : ℝ}
    (hmodels : ∀ b, CenteredForecastModelBounds jointLaw native reference forecast
      localSeminorm selectedLocal (input b) coefficientBound (Real.exp (-u)) termBound (models b))
    (errLocal : Branch → Y → ℂ) (hmeas : ∀ b, Measurable (errLocal b))
    (hselected : ∀ b, selectedLocal (models b).residual (errLocal b))
    (hbranch : (Fintype.card Branch : ℝ) ≤ Real.exp Bbranch)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hu : Bbranch + gainLog + E + 6 ≤ u) :
    MeasurableSet (centeredFiniteForecastResidualBadSet errLocal (Real.exp (-E))) ∧
      jointLaw.real (centeredFiniteForecastResidualBadSet errLocal (Real.exp (-E))) ≤ gain / 32 ∧
      ∀ y ∉ centeredFiniteForecastResidualBadSet errLocal (Real.exp (-E)),
        ∀ b, ‖errLocal b y‖ ≤ Real.exp (-E) := by
  obtain ⟨_, hint, hintegral⟩ := centeredFiniteForecastModels_integral_sum_norm_le
    jointLaw native reference forecast localSeminorm selectedLocal input coefficientBound
    (Real.exp (-u)) termBound models hmodels errLocal hmeas hselected
  obtain ⟨hbadMeas, hbadMass, hbranchBound⟩ :=
    centeredFiniteForecastResidualBadSet_bound jointLaw errLocal hmeas hint hintegral
      (Real.exp_pos (-E))
  exact ⟨hbadMeas, hbadMass.trans (forecastResidualExponentialBudget hbranch hgain hu),
    hbranchBound⟩

theorem centeredFiniteForecastModels_centeredResidualBadSet
    {X C Ω F Branch : Type*} [Fintype X] [MeasurableSpace C]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Branch]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω)
    (hweight : ∀ z, Measurable (fun center => (law center).weight z))
    (native : Set (X → ℂ)) (reference : FiniteProbabilityWeights X)
    (forecast : F → X → ℂ) (localSeminorm : (X → ℂ) → ℝ)
    (selectedLocal : (X → ℂ) → (C × Ω → ℂ) → Prop)
    (input : Branch → X → ℂ) (coefficientBound termBound : ℝ)
    (models : Branch → CenteredForecastModel X)
    {u E Bbranch gainLog gain : ℝ}
    (hmodels : ∀ b, CenteredForecastModelBounds (centeredFiniteProbabilityMeasure μ law)
      native reference forecast localSeminorm selectedLocal (input b)
      coefficientBound (Real.exp (-u)) termBound (models b))
    (errLocal : Branch → C × Ω → ℂ) (hmeas : ∀ b, Measurable (errLocal b))
    (hselected : ∀ b, selectedLocal (models b).residual (errLocal b))
    (hbranch : (Fintype.card Branch : ℝ) ≤ Real.exp Bbranch)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hu : Bbranch + gainLog + E + 6 ≤ u) :
    MeasurableSet (centeredFiniteForecastResidualBadSet errLocal (Real.exp (-E))) ∧
      (centeredFiniteProbabilityMeasure μ law).real
        (centeredFiniteForecastResidualBadSet errLocal (Real.exp (-E))) ≤ gain / 32 ∧
      ∀ y ∉ centeredFiniteForecastResidualBadSet errLocal (Real.exp (-E)),
        ∀ b, ‖errLocal b y‖ ≤ Real.exp (-E) := by
  let := centeredFiniteProbabilityMeasure_probability μ law hweight
  exact centeredFiniteForecastModels_residualBadSet (centeredFiniteProbabilityMeasure μ law)
    native reference forecast localSeminorm selectedLocal input coefficientBound termBound
    models hmodels errLocal hmeas hselected hbranch hgain hu

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators

def centeredFiniteForecastUniformResidualBadSet
    {C Ω T X Branch : Type*} [Fintype T] [Fintype Branch] {J : Ω → Type*}
    (physical : Ω → T → X) (slices : ∀ z, J z → Finset T)
    (tests : ∀ z, J z → T → ℂ) (signal : Branch → X → ℂ) (δ : ℝ) : Set (C × Ω) :=
  {y | δ < ∑ b, centeredFiniteSliceResidualEnvelope physical slices tests (signal b) y.2}

theorem centeredFiniteForecastUniformResidualBadSet_bound
    {C Ω T X Branch : Type*} [MeasurableSpace C] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype T] [Nonempty T] [Fintype Branch] {J : Ω → Type*}
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω)
    (hweight : ∀ z, Measurable (fun c => (law c).weight z))
    (physical : Ω → T → X) (slices : ∀ z, J z → Finset T)
    (tests : ∀ z, J z → T → ℂ) {K : ℝ}
    (hslices : ∀ z j, (slices z j).Nonempty)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (signal : Branch → X → ℂ) {residualBound δ : ℝ}
    (hlocal : ∀ b, sampledSliceSeminorm (centeredFiniteMarginal μ law hweight)
      physical slices tests (signal b) ≤ residualBound)
    (hδ : 0 < δ) :
    MeasurableSet (centeredFiniteForecastUniformResidualBadSet (C := C) physical slices tests signal δ) ∧
      (centeredFiniteProbabilityMeasure μ law).real
        (centeredFiniteForecastUniformResidualBadSet (C := C) physical slices tests signal δ) ≤
          (Fintype.card Branch : ℝ) * residualBound / δ ∧
      ∀ y ∉ centeredFiniteForecastUniformResidualBadSet (C := C) physical slices tests signal δ,
        ∀ b j, ‖𝔼 t ∈ slices y.2 j, signal b (physical y.2 t) * tests y.2 j t‖ ≤ δ := by
  classical
  let := centeredFiniteProbabilityMeasure_probability μ law hweight
  have henv (b : Branch) := centeredFiniteSliceResidualEnvelope_joint
    μ law hweight physical slices tests (signal b)
  have hsumMeas : Measurable (fun y : C × Ω =>
      ∑ b, centeredFiniteSliceResidualEnvelope physical slices tests (signal b) y.2) :=
    Finset.measurable_sum _ (fun b _ => (henv b).1)
  have hsumInt : Integrable (fun y : C × Ω =>
      ∑ b, centeredFiniteSliceResidualEnvelope physical slices tests (signal b) y.2)
      (centeredFiniteProbabilityMeasure μ law) :=
    integrable_finsetSum _ (fun b _ => (henv b).2.1)
  have hsumBound : (∫ y, ∑ b,
      centeredFiniteSliceResidualEnvelope physical slices tests (signal b) y.2
      ∂centeredFiniteProbabilityMeasure μ law) ≤ (Fintype.card Branch : ℝ) * residualBound := by
    rw [integral_finsetSum _ (fun b _ => (henv b).2.1)]
    calc
      _ ≤ ∑ _b : Branch, residualBound := Finset.sum_le_sum (fun b _ => by
        rw [(henv b).2.2]
        exact hlocal b)
      _ = _ := by simp
  have hnonneg (y : C × Ω) :
      0 ≤ ∑ b, centeredFiniteSliceResidualEnvelope physical slices tests (signal b) y.2 :=
    Finset.sum_nonneg (fun b _ =>
      centeredFiniteSliceResidualEnvelope_nonneg physical slices tests (signal b) y.2)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (centeredFiniteProbabilityMeasure μ law) hnonneg) hsumInt δ
  refine ⟨measurableSet_lt measurable_const hsumMeas, ?_, ?_⟩
  · calc
      _ ≤ (centeredFiniteProbabilityMeasure μ law).real
          {y | δ ≤ ∑ b, centeredFiniteSliceResidualEnvelope physical slices tests (signal b) y.2} :=
        measureReal_mono (fun y hy => show δ ≤ ∑ b,
          centeredFiniteSliceResidualEnvelope physical slices tests (signal b) y.2 from le_of_lt hy)
      _ ≤ (∫ y, ∑ b, centeredFiniteSliceResidualEnvelope physical slices tests (signal b) y.2
          ∂centeredFiniteProbabilityMeasure μ law) / δ :=
        (le_div_iff₀ hδ).mpr (by simpa only [mul_comm] using hmarkov)
      _ ≤ (Fintype.card Branch : ℝ) * residualBound / δ :=
        div_le_div_of_nonneg_right hsumBound hδ.le
  · intro y hy b j
    have hsumSmall : (∑ b,
        centeredFiniteSliceResidualEnvelope physical slices tests (signal b) y.2) ≤ δ :=
      le_of_not_gt hy
    have hbranch := (Finset.single_le_sum
      (fun b _ => centeredFiniteSliceResidualEnvelope_nonneg physical slices tests (signal b) y.2)
      (Finset.mem_univ b)).trans hsumSmall
    exact (centeredFiniteSliceResidualEnvelope_dominates physical slices tests
      hslices hsize htests (signal b) y.2 j).trans hbranch

theorem centeredFiniteForecastModels_uniformResidualBadSet
    {X C Ω T F Branch : Type*} [Fintype X] [MeasurableSpace C] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype T] [Nonempty T]
    [Fintype Branch] {J : Ω → Type*}
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω)
    (hweight : ∀ z, Measurable (fun center => (law center).weight z))
    (physical : Ω → T → X) (slices : ∀ z, J z → Finset T)
    (tests : ∀ z, J z → T → ℂ) {K : ℝ}
    (hslices : ∀ z j, (slices z j).Nonempty)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (native : Set (X → ℂ)) (reference : FiniteProbabilityWeights X)
    (forecast : F → X → ℂ) (selectedLocal : (X → ℂ) → (C × Ω → ℂ) → Prop)
    (input : Branch → X → ℂ) (coefficientBound termBound : ℝ)
    (models : Branch → CenteredForecastModel X)
    {u E Bbranch gainLog gain : ℝ}
    (hmodels : ∀ b, CenteredForecastModelBounds (centeredFiniteProbabilityMeasure μ law)
      native reference forecast
      (sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) physical slices tests)
      selectedLocal (input b) coefficientBound (Real.exp (-u)) termBound (models b))
    (hbranch : (Fintype.card Branch : ℝ) ≤ Real.exp Bbranch)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hu : Bbranch + gainLog + E + 6 ≤ u) :
    MeasurableSet (centeredFiniteForecastUniformResidualBadSet (C := C) physical slices tests
      (fun b => (models b).residual) (Real.exp (-E))) ∧
      (centeredFiniteProbabilityMeasure μ law).real
        (centeredFiniteForecastUniformResidualBadSet (C := C) physical slices tests
          (fun b => (models b).residual) (Real.exp (-E))) ≤ gain / 32 ∧
      ∀ y ∉ centeredFiniteForecastUniformResidualBadSet (C := C) physical slices tests
          (fun b => (models b).residual) (Real.exp (-E)), ∀ b j,
        ‖𝔼 t ∈ slices y.2 j, (models b).residual (physical y.2 t) * tests y.2 j t‖ ≤
          Real.exp (-E) := by
  obtain ⟨hmeas, hmass, hlocal⟩ := centeredFiniteForecastUniformResidualBadSet_bound
    μ law hweight physical slices tests hslices hsize htests (fun b => (models b).residual)
    (fun b => (hmodels b).2.2.2.1) (Real.exp_pos (-E))
  exact ⟨hmeas, hmass.trans (forecastResidualExponentialBudget hbranch hgain hu), hlocal⟩

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators

def centeredStagedForecastUniformResidualBadSet
    {C Ω T X Stage : Type*} [Fintype T]
    {Branch : Stage → Type*} [∀ k, Fintype (Branch k)]
    {Tests : Stage → Ω → Type*}
    (physical : Ω → T → X)
    (slices : ∀ k z, Tests k z → Finset T)
    (tests : ∀ k z, Tests k z → T → ℂ)
    (signal : ∀ k, Branch k → X → ℂ) (Eres : Stage → ℝ) : Set (C × Ω) :=
  ⋃ k, centeredFiniteForecastUniformResidualBadSet (C := C)
    physical (slices k) (tests k) (signal k) (Real.exp (-Eres k))

theorem centeredStagedForecastUniformResidualBadSet_bound
    {C Ω T X Stage : Type*} [MeasurableSpace C] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype T] [Nonempty T] [Fintype Stage]
    {Branch : Stage → Type*} [∀ k, Fintype (Branch k)]
    {Tests : Stage → Ω → Type*}
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω)
    (hweight : ∀ z, Measurable (fun c => (law c).weight z))
    (physical : Ω → T → X)
    (slices : ∀ k z, Tests k z → Finset T)
    (tests : ∀ k z, Tests k z → T → ℂ) {K : Stage → ℝ}
    (hslices : ∀ k z j, (slices k z j).Nonempty)
    (hsize : ∀ k z j, (Fintype.card T : ℝ) / (slices k z j).card ≤ K k)
    (htests : ∀ k z j t, ‖tests k z j t‖ ≤ 1)
    (signal : ∀ k, Branch k → X → ℂ)
    (u B Eres : Stage → ℝ) {gainLog gain stageLog : ℝ}
    (hlocal : ∀ k b, sampledSliceSeminorm (centeredFiniteMarginal μ law hweight)
      physical (slices k) (tests k) (signal k b) ≤ Real.exp (-u k))
    (hbranch : ∀ k, (Fintype.card (Branch k) : ℝ) ≤ Real.exp (B k))
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hstage : (Fintype.card Stage : ℝ) + 1 ≤ Real.exp stageLog)
    (hu : ∀ k, B k + gainLog + Eres k + stageLog + 6 ≤ u k) :
    MeasurableSet (centeredStagedForecastUniformResidualBadSet (C := C)
      physical slices tests signal Eres) ∧
      (centeredFiniteProbabilityMeasure μ law).real
        (centeredStagedForecastUniformResidualBadSet (C := C) physical slices tests signal Eres) ≤
          gain / 32 ∧
      ∀ y ∉ centeredStagedForecastUniformResidualBadSet (C := C)
          physical slices tests signal Eres, ∀ k b j,
        ‖𝔼 t ∈ slices k y.2 j, signal k b (physical y.2 t) * tests k y.2 j t‖ ≤
          Real.exp (-Eres k) := by
  classical
  let := centeredFiniteProbabilityMeasure_probability μ law hweight
  let stageBad := fun k => centeredFiniteForecastUniformResidualBadSet (C := C)
    physical (slices k) (tests k) (signal k) (Real.exp (-Eres k))
  have hsplitGain := stagedForecastResidual_gain_lower hstage hgain
  have hstageBounds (k : Stage) : MeasurableSet (stageBad k) ∧
      (centeredFiniteProbabilityMeasure μ law).real (stageBad k) ≤
        (gain / ((Fintype.card Stage : ℝ) + 1)) / 32 ∧
      ∀ y ∉ stageBad k, ∀ b j,
        ‖𝔼 t ∈ slices k y.2 j, signal k b (physical y.2 t) * tests k y.2 j t‖ ≤
          Real.exp (-Eres k) := by
    obtain ⟨hmeas, hmass, hpoint⟩ := centeredFiniteForecastUniformResidualBadSet_bound
      μ law hweight physical (slices k) (tests k) (hslices k) (hsize k) (htests k)
      (signal k) (hlocal k) (Real.exp_pos (-Eres k))
    refine ⟨hmeas, hmass.trans ?_, hpoint⟩
    exact forecastResidualExponentialBudget (hbranch k) hsplitGain
      (by linarith only [hu k])
  refine ⟨MeasurableSet.iUnion (fun k => (hstageBounds k).1), ?_, ?_⟩
  · calc
      _ ≤ ∑ k, (centeredFiniteProbabilityMeasure μ law).real (stageBad k) :=
        measureReal_iUnion_fintype_le stageBad
      _ ≤ ∑ _k : Stage, (gain / ((Fintype.card Stage : ℝ) + 1)) / 32 :=
        Finset.sum_le_sum (fun k _ => (hstageBounds k).2.1)
      _ ≤ gain / 32 := stagedForecastResidual_sum_bound
        ((Real.exp_nonneg (-gainLog)).trans hgain)
  · intro y hy k b j
    have hyStage : y ∉ stageBad k := fun hk => hy (Set.mem_iUnion.mpr ⟨k, hk⟩)
    exact (hstageBounds k).2.2 y hyStage b j

theorem centeredStagedForecastModels_uniformResidualBadSet
    {C Ω T X Stage : Type*} [MeasurableSpace C] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype T] [Nonempty T] [Fintype Stage]
    {Branch : Stage → Type*} [∀ k, Fintype (Branch k)]
    {Tests : Stage → Ω → Type*}
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω)
    (hweight : ∀ z, Measurable (fun c => (law c).weight z))
    (physical : Ω → T → X)
    (slices : ∀ k z, Tests k z → Finset T)
    (tests : ∀ k z, Tests k z → T → ℂ) {K : Stage → ℝ}
    (hslices : ∀ k z j, (slices k z j).Nonempty)
    (hsize : ∀ k z j, (Fintype.card T : ℝ) / (slices k z j).card ≤ K k)
    (htests : ∀ k z j t, ‖tests k z j t‖ ≤ 1)
    (models : ∀ k, Branch k → CenteredForecastModel X)
    (u B Eres : Stage → ℝ) {gainLog gain stageLog : ℝ}
    (hlocal : ∀ k b, sampledSliceSeminorm (centeredFiniteMarginal μ law hweight)
      physical (slices k) (tests k) (models k b).residual ≤ Real.exp (-u k))
    (hbranch : ∀ k, (Fintype.card (Branch k) : ℝ) ≤ Real.exp (B k))
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hstage : (Fintype.card Stage : ℝ) + 1 ≤ Real.exp stageLog)
    (hu : ∀ k, B k + gainLog + Eres k + stageLog + 6 ≤ u k) :
    MeasurableSet (centeredStagedForecastUniformResidualBadSet (C := C)
      physical slices tests (fun k b => (models k b).residual) Eres) ∧
      (centeredFiniteProbabilityMeasure μ law).real
        (centeredStagedForecastUniformResidualBadSet (C := C)
          physical slices tests (fun k b => (models k b).residual) Eres) ≤ gain / 32 ∧
      ∀ y ∉ centeredStagedForecastUniformResidualBadSet (C := C)
          physical slices tests (fun k b => (models k b).residual) Eres, ∀ k b j,
        ‖𝔼 t ∈ slices k y.2 j, (models k b).residual (physical y.2 t) * tests k y.2 j t‖ ≤
          Real.exp (-Eres k) :=
  centeredStagedForecastUniformResidualBadSet_bound μ law hweight physical slices tests
    hslices hsize htests (fun k b => (models k b).residual) u B Eres
    hlocal hbranch hgain hstage hu

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem exists_fixed_linear_model_partners_of_pointwise_error
    {Ω K V : Type*} {I : K → Type*}
    [Fintype Ω] [Fintype K] [∀ k, Fintype (I k)] [∀ k, Nonempty (I k)]
    [AddCommGroup V] [Module ℂ V]
    (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
    (v e : K → V) (Q : ∀ k, I k → V) (c : ∀ k, I k → ℂ)
    (test : Ω → K → V →ₗ[ℂ] ℂ)
    (hmodel : ∀ k, v k = (∑ i, c k i • Q k i) + e k)
    {delta M : ℝ} (hdelta : 0 < delta) (hM : 0 < M)
    (hc : ∀ k, (∑ i, ‖c k i‖) ≤ M)
    (herr : ∀ a ∈ productive, ∀ k, ‖test a k (e k)‖ ≤ delta / 2)
    (hscore : ∀ a ∈ productive, ∀ k, delta ≤ ‖test a k (v k)‖) :
    ∃ (partner : ∀ k, I k) (retained : Finset Ω),
      retained ⊆ productive ∧
      outer.mass productive / (∏ k, (Fintype.card (I k) : ℝ)) ≤ outer.mass retained ∧
      ∀ a ∈ retained, ∀ k, delta / (2 * M) ≤ ‖test a k (Q k (partner k))‖ := by
  have hex (a : Ω) (ha : a ∈ productive) (k : K) :
      ∃ i, delta / (2 * M) ≤ ‖test a k (Q k i)‖ :=
    exists_linear_model_partner (test a k) (v k) (e k) (Q k) (c k) (hmodel k)
      hdelta hM (hc k) (herr a ha k) (hscore a ha k)
  let choice : Ω → ∀ k, I k := fun a k =>
    if ha : a ∈ productive then Classical.choose (hex a ha k)
    else Classical.choice inferInstance
  have hchoice (a : Ω) (ha : a ∈ productive) (k : K) :
      delta / (2 * M) ≤ ‖test a k (Q k (choice a k))‖ := by
    dsimp only [choice]
    rw [dite_eq_left ha]
    exact Classical.choose_spec (hex a ha k)
  obtain ⟨partner, hmass⟩ := outer.exists_code_fiber_mass productive choice
  refine ⟨partner, productive.filter (fun a => choice a = partner),
    Finset.filter_subset _ _, ?_, ?_⟩
  · rw [Fintype.card_pi, Nat.cast_prod] at hmass
    convert hmass using 1
    congr 1
    ext a
    simp only [Finset.mem_filter]
  · intro a ha k
    obtain ⟨hap, heq⟩ := Finset.mem_filter.mp ha
    rw [← heq]
    exact hchoice a hap k

theorem exists_precenter_forecast_native_partners
    {Ω T X Branch K σ Θ : Type*}
    [Fintype Ω] [Fintype T] [Nonempty T] [Fintype K]
    (input : Branch → X → ℂ) (models : Branch → CenteredForecastModel X)
    (nativeWeight : σ → ℕ) (degree : ℕ) (budget : ℝ)
    (sample : X → σ → ℤ) (twist : Θ → X → ℂ)
    (hnative : ∀ b i, (models b).models i ∈
      twistedNativeSampleFunctions nativeWeight degree budget sample twist)
    (hmodel : ∀ b, input b =
      (∑ i, (models b).coefficient i • (models b).models i) + (models b).residual)
    {M termBound delta : ℝ} {rank : ℕ}
    (hM : 0 < M) (hterm : 1 ≤ termBound) (hdelta : 0 < delta)
    (hc : ∀ b, (∑ i, |(models b).coefficient i|) ≤ M)
    (hterms : ∀ b, ((models b).nterms : ℝ) ≤ termBound)
    (selectedBranch : K → Branch) (hrank : Fintype.card K ≤ rank)
    (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
    (hproductive : 0 < outer.mass productive)
    (physical : Ω → T → X) (slices : Ω → K → Finset T)
    (weight : Ω → K → T → ℂ) (hS : ∀ a k, (slices a k).Nonempty)
    (herr : ∀ a ∈ productive, ∀ k,
      ‖𝔼 t ∈ slices a k, (models (selectedBranch k)).residual (physical a t) *
        weight a k t‖ ≤ delta / 2)
    (hscore : ∀ a ∈ productive, ∀ k, delta ≤
      ‖𝔼 t ∈ slices a k, input (selectedBranch k) (physical a t) * weight a k t‖) :
    ∃ (fixedTwist : K → Θ) (nativeValue : K → X → ℂ)
      (_native : ∀ k, NativeSampleModel nativeWeight degree budget sample (nativeValue k))
      (retained : Finset Ω),
      retained ⊆ productive ∧ 0 < outer.mass retained ∧
      outer.mass productive / termBound ^ rank ≤ outer.mass retained ∧
      ∀ a ∈ retained, ∀ k, delta / (2 * M) ≤
        ‖𝔼 t ∈ slices a k,
          (star (twist (fixedTwist k) (physical a t)) * nativeValue k (physical a t)) *
            weight a k t‖ := by
  let selectedModel := fun k => models (selectedBranch k)
  let : ∀ k, Nonempty (Fin (selectedModel k).nterms) :=
    fun k => ⟨⟨0, (selectedModel k).positive⟩⟩
  let test := fun a k => sampledTestLinearMap (physical a)
    (normalizedSliceTest (slices a k) (weight a k))
  have heval (a) (k) (f : X → ℂ) : test a k f =
      𝔼 t ∈ slices a k, f (physical a t) * weight a k t :=
    normalizedSliceTest_mean _ (hS a k) _ _
  have hmodelComplex (k : K) : input (selectedBranch k) =
      (∑ i, ((selectedModel k).coefficient i : ℂ) • (selectedModel k).models i) +
        (selectedModel k).residual := hmodel (selectedBranch k)
  have hcComplex (k : K) : ∑ i, ‖((selectedModel k).coefficient i : ℂ)‖ ≤ M := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hc (selectedBranch k)
  obtain ⟨partner, retained, hsub, hmass, hcorr⟩ :=
    exists_fixed_linear_model_partners_of_pointwise_error outer productive
      (fun k => input (selectedBranch k)) (fun k => (selectedModel k).residual)
      (fun k => (selectedModel k).models)
      (fun k i => ((selectedModel k).coefficient i : ℂ)) test
      hmodelComplex hdelta hM hcComplex
      (by intro a ha k; rw [heval]; exact herr a ha k)
      (by intro a ha k; rw [heval]; exact hscore a ha k)
  have hmasspos : 0 < outer.mass retained :=
    (div_pos hproductive (Finset.prod_pos (fun k _ =>
      Nat.cast_pos.mpr Fintype.card_pos))).trans_le hmass
  have hne : retained.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro he
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty] at hmasspos
    linarith)
  obtain ⟨a₀, ha₀⟩ := hne
  have hchosen (k : K) : ∃ (t : Θ) (g : X → ℂ),
      Nonempty (NativeSampleModel nativeWeight degree budget sample g) ∧
      (selectedModel k).models (partner k) = fun x => star (twist t x) * g x := by
    rcases hnative (selectedBranch k) (partner k) with hzero | hgood
    · have hn := hcorr a₀ ha₀ k
      change delta / (2 * M) ≤ ‖test a₀ k ((models (selectedBranch k)).models (partner k))‖ at hn
      rw [hzero, map_zero, norm_zero] at hn
      have hpos : 0 < delta / (2 * M) := div_pos hdelta (by positivity)
      linarith
    · exact hgood
  choose fixedTwist nativeValue hnativeValue heq using hchosen
  refine ⟨fixedTwist, nativeValue, fun k => Classical.choice (hnativeValue k),
    retained, hsub, hmasspos, ?_, ?_⟩
  · apply le_trans _ hmass
    apply div_le_div_of_nonneg_left hproductive.le
      (Finset.prod_pos (fun k _ => Nat.cast_pos.mpr Fintype.card_pos))
    calc
      (∏ k, (Fintype.card (Fin (selectedModel k).nterms) : ℝ))
          ≤ ∏ _k : K, termBound := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        intro k _
        simpa only [Fintype.card_fin] using hterms (selectedBranch k)
      _ = termBound ^ Fintype.card K := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ termBound ^ rank := pow_le_pow_right₀ hterm hrank
  · intro a ha k
    have h := hcorr a ha k
    rw [heval, heq] at h
    exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PrecenterForecastNativeAtomDictionary
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

noncomputable def FiniteProbabilityWeights.sampledComplexTest
    {T X : Type*} [Fintype T] (law : FiniteProbabilityWeights T)
    (physical : T → X) (weight : T → ℂ) : (X → ℂ) →ₗ[ℂ] ℂ where
  toFun f := law.complexMean (fun t => f (physical t) * weight t)
  map_add' f g := by
    simp only [FiniteProbabilityWeights.complexMean, Pi.add_apply, add_mul,
      mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [FiniteProbabilityWeights.complexMean, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring

theorem exists_precenter_forecast_finiteLaw_native_partners
    {Ω T X Branch K σ Θ : Type*}
    [Fintype Ω] [Fintype T] [Fintype K]
    (input : Branch → X → ℂ) (models : Branch → CenteredForecastModel X)
    (nativeWeight : σ → ℕ) (degree : ℕ) (budget : ℝ)
    (sample : X → σ → ℤ) (twist : Θ → X → ℂ)
    (hnative : ∀ b i, (models b).models i ∈
      twistedNativeSampleFunctions nativeWeight degree budget sample twist)
    (hmodel : ∀ b, input b =
      (∑ i, (models b).coefficient i • (models b).models i) + (models b).residual)
    {M termBound delta : ℝ} {rank : ℕ}
    (hM : 0 < M) (hterm : 1 ≤ termBound) (hdelta : 0 < delta)
    (hc : ∀ b, (∑ i, |(models b).coefficient i|) ≤ M)
    (hterms : ∀ b, ((models b).nterms : ℝ) ≤ termBound)
    (selectedBranch : K → Branch) (hrank : Fintype.card K ≤ rank)
    (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
    (hproductive : 0 < outer.mass productive)
    (localLaw : Ω → K → FiniteProbabilityWeights T)
    (physical : Ω → T → X) (weight : Ω → K → T → ℂ)
    (herr : ∀ a ∈ productive, ∀ k,
      ‖(localLaw a k).complexMean (fun t =>
        (models (selectedBranch k)).residual (physical a t) * weight a k t)‖ ≤ delta / 2)
    (hscore : ∀ a ∈ productive, ∀ k, delta ≤
      ‖(localLaw a k).complexMean (fun t =>
        input (selectedBranch k) (physical a t) * weight a k t)‖) :
    ∃ (fixedTwist : K → Θ) (nativeValue : K → X → ℂ)
      (_native : ∀ k, NativeSampleModel nativeWeight degree budget sample (nativeValue k))
      (retained : Finset Ω),
      retained ⊆ productive ∧ 0 < outer.mass retained ∧
      outer.mass productive / termBound ^ rank ≤ outer.mass retained ∧
      ∀ a ∈ retained, ∀ k, delta / (2 * M) ≤
        ‖(localLaw a k).complexMean (fun t =>
          (star (twist (fixedTwist k) (physical a t)) * nativeValue k (physical a t)) *
            weight a k t)‖ := by
  let selectedModel := fun k => models (selectedBranch k)
  let : ∀ k, Nonempty (Fin (selectedModel k).nterms) :=
    fun k => ⟨⟨0, (selectedModel k).positive⟩⟩
  let test := fun a k => (localLaw a k).sampledComplexTest (physical a) (weight a k)
  have heval (a) (k) (f : X → ℂ) : test a k f =
      (localLaw a k).complexMean (fun t => f (physical a t) * weight a k t) := rfl
  have hmodelComplex (k : K) : input (selectedBranch k) =
      (∑ i, ((selectedModel k).coefficient i : ℂ) • (selectedModel k).models i) +
        (selectedModel k).residual := hmodel (selectedBranch k)
  have hcComplex (k : K) : ∑ i, ‖((selectedModel k).coefficient i : ℂ)‖ ≤ M := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hc (selectedBranch k)
  obtain ⟨partner, retained, hsub, hmass, hcorr⟩ :=
    exists_fixed_linear_model_partners_of_pointwise_error outer productive
      (fun k => input (selectedBranch k)) (fun k => (selectedModel k).residual)
      (fun k => (selectedModel k).models)
      (fun k i => ((selectedModel k).coefficient i : ℂ)) test
      hmodelComplex hdelta hM hcComplex
      (by intro a ha k; rw [heval]; exact herr a ha k)
      (by intro a ha k; rw [heval]; exact hscore a ha k)
  have hmasspos : 0 < outer.mass retained :=
    (div_pos hproductive (Finset.prod_pos (fun k _ =>
      Nat.cast_pos.mpr Fintype.card_pos))).trans_le hmass
  have hne : retained.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro he
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty] at hmasspos
    linarith)
  obtain ⟨a₀, ha₀⟩ := hne
  have hchosen (k : K) : ∃ (t : Θ) (g : X → ℂ),
      Nonempty (NativeSampleModel nativeWeight degree budget sample g) ∧
      (selectedModel k).models (partner k) = fun x => star (twist t x) * g x := by
    rcases hnative (selectedBranch k) (partner k) with hzero | hgood
    · have hn := hcorr a₀ ha₀ k
      change delta / (2 * M) ≤ ‖test a₀ k ((models (selectedBranch k)).models (partner k))‖ at hn
      rw [hzero, map_zero, norm_zero] at hn
      have hpos : 0 < delta / (2 * M) := div_pos hdelta (by positivity)
      linarith
    · exact hgood
  choose fixedTwist nativeValue hnativeValue heq using hchosen
  refine ⟨fixedTwist, nativeValue, fun k => Classical.choice (hnativeValue k),
    retained, hsub, hmasspos, ?_, ?_⟩
  · apply le_trans _ hmass
    apply div_le_div_of_nonneg_left hproductive.le
      (Finset.prod_pos (fun k _ => Nat.cast_pos.mpr Fintype.card_pos))
    calc
      (∏ k, (Fintype.card (Fin (selectedModel k).nterms) : ℝ))
          ≤ ∏ _k : K, termBound := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        intro k _
        simpa only [Fintype.card_fin] using hterms (selectedBranch k)
      _ = termBound ^ Fintype.card K := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ termBound ^ rank := pow_le_pow_right₀ hterm hrank
  · intro a ha k
    have h := hcorr a ha k
    rw [heval, heq] at h
    exact h

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

abbrev PrecenterForecastNativeAtomLabel {X Branch : Type*}
    (models : Branch → CenteredForecastModel X) :=
  {label : Σ b, Fin (models b).nterms // (models label.1).models label.2 ≠ 0}

noncomputable instance precenterForecastNativeAtomLabelFintype
    {X Branch : Type*} [Fintype Branch] (models : Branch → CenteredForecastModel X) :
    Fintype (PrecenterForecastNativeAtomLabel models) := by
  unfold PrecenterForecastNativeAtomLabel
  infer_instance

theorem precenterForecastNativeAtomLabel_card_le
    {X Branch : Type*} [Fintype Branch] (models : Branch → CenteredForecastModel X)
    {termBound : ℝ} (hterms : ∀ b, ((models b).nterms : ℝ) ≤ termBound) :
    (Fintype.card (PrecenterForecastNativeAtomLabel models) : ℝ) ≤
      (Fintype.card Branch : ℝ) * termBound := by
  calc
    _ ≤ (Fintype.card (Σ b, Fin (models b).nterms) : ℝ) :=
      Nat.cast_le.mpr (Fintype.card_subtype_le _)
    _ = ∑ b, ((models b).nterms : ℝ) := by
      simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    _ ≤ ∑ _b : Branch, termBound := Finset.sum_le_sum (fun b _ => hterms b)
    _ = _ := by simp

structure PrecenterForecastNativeAtomDictionary
    {X Branch σ Θ : Type*} (models : Branch → CenteredForecastModel X)
    (nativeWeight : σ → ℕ) (degree : ℕ) (budget : ℝ)
    (sample : X → σ → ℤ) (twist : Θ → X → ℂ) where
  twistIndex : PrecenterForecastNativeAtomLabel models → Θ
  nativeValue : PrecenterForecastNativeAtomLabel models → X → ℂ
  native : ∀ label, NativeSampleModel nativeWeight degree budget sample (nativeValue label)
  realizes : ∀ label,
    (models label.val.1).models label.val.2 =
      fun x => star (twist (twistIndex label) x) * nativeValue label x

theorem exists_precenterForecastNativeAtomDictionary
    {X Branch σ Θ : Type*} (models : Branch → CenteredForecastModel X)
    (nativeWeight : σ → ℕ) (degree : ℕ) (budget : ℝ)
    (sample : X → σ → ℤ) (twist : Θ → X → ℂ)
    (hnative : ∀ b i, (models b).models i ∈
      twistedNativeSampleFunctions nativeWeight degree budget sample twist) :
    Nonempty (PrecenterForecastNativeAtomDictionary models nativeWeight degree budget sample twist) := by
  have hterm (label : PrecenterForecastNativeAtomLabel models) :
      ∃ (t : Θ) (g : X → ℂ),
        Nonempty (NativeSampleModel nativeWeight degree budget sample g) ∧
        (models label.val.1).models label.val.2 = fun x => star (twist t x) * g x := by
    rcases hnative label.val.1 label.val.2 with hzero | hreal
    · exact (label.property hzero).elim
    · exact hreal
  choose twistIndex nativeValue hnativeValue hrealizes using hterm
  exact ⟨{
    twistIndex := twistIndex
    nativeValue := nativeValue
    native := fun label => Classical.choice (hnativeValue label)
    realizes := hrealizes }⟩

theorem exists_precenter_forecast_finiteLaw_native_atom_labels
    {Ω T X Branch K σ Θ : Type*}
    [Fintype Ω] [Fintype T] [Fintype K]
    (input : Branch → X → ℂ) (models : Branch → CenteredForecastModel X)
    (nativeWeight : σ → ℕ) (degree : ℕ) (budget : ℝ)
    (sample : X → σ → ℤ) (twist : Θ → X → ℂ)
    (dictionary : PrecenterForecastNativeAtomDictionary models nativeWeight degree budget sample twist)
    (hmodel : ∀ b, input b =
      (∑ i, (models b).coefficient i • (models b).models i) + (models b).residual)
    {M termBound delta : ℝ} {rank : ℕ}
    (hM : 0 < M) (hterm : 1 ≤ termBound) (hdelta : 0 < delta)
    (hc : ∀ b, (∑ i, |(models b).coefficient i|) ≤ M)
    (hterms : ∀ b, ((models b).nterms : ℝ) ≤ termBound)
    (selectedBranch : K → Branch) (hrank : Fintype.card K ≤ rank)
    (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
    (hproductive : 0 < outer.mass productive)
    (localLaw : Ω → K → FiniteProbabilityWeights T)
    (physical : Ω → T → X) (weight : Ω → K → T → ℂ)
    (herr : ∀ a ∈ productive, ∀ k,
      ‖(localLaw a k).complexMean (fun t =>
        (models (selectedBranch k)).residual (physical a t) * weight a k t)‖ ≤ delta / 2)
    (hscore : ∀ a ∈ productive, ∀ k, delta ≤
      ‖(localLaw a k).complexMean (fun t =>
        input (selectedBranch k) (physical a t) * weight a k t)‖) :
    ∃ (labels : K → PrecenterForecastNativeAtomLabel models) (retained : Finset Ω),
      (∀ k, (labels k).val.1 = selectedBranch k) ∧
      retained ⊆ productive ∧ 0 < outer.mass retained ∧
      outer.mass productive / termBound ^ rank ≤ outer.mass retained ∧
      ∀ a ∈ retained, ∀ k, delta / (2 * M) ≤
        ‖(localLaw a k).complexMean (fun t =>
          (star (twist (dictionary.twistIndex (labels k)) (physical a t)) *
            dictionary.nativeValue (labels k) (physical a t)) * weight a k t)‖ := by
  let selectedModel := fun k => models (selectedBranch k)
  let : ∀ k, Nonempty (Fin (selectedModel k).nterms) :=
    fun k => ⟨⟨0, (selectedModel k).positive⟩⟩
  let test := fun a k => (localLaw a k).sampledComplexTest (physical a) (weight a k)
  have heval (a) (k) (f : X → ℂ) : test a k f =
      (localLaw a k).complexMean (fun t => f (physical a t) * weight a k t) := rfl
  have hmodelComplex (k : K) : input (selectedBranch k) =
      (∑ i, ((selectedModel k).coefficient i : ℂ) • (selectedModel k).models i) +
        (selectedModel k).residual := hmodel (selectedBranch k)
  have hcComplex (k : K) : ∑ i, ‖((selectedModel k).coefficient i : ℂ)‖ ≤ M := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hc (selectedBranch k)
  obtain ⟨partner, retained, hsub, hmass, hcorr⟩ :=
    exists_fixed_linear_model_partners_of_pointwise_error outer productive
      (fun k => input (selectedBranch k)) (fun k => (selectedModel k).residual)
      (fun k => (selectedModel k).models)
      (fun k i => ((selectedModel k).coefficient i : ℂ)) test
      hmodelComplex hdelta hM hcComplex
      (by intro a ha k; rw [heval]; exact herr a ha k)
      (by intro a ha k; rw [heval]; exact hscore a ha k)
  have hmasspos : 0 < outer.mass retained :=
    (div_pos hproductive (Finset.prod_pos (fun k _ =>
      Nat.cast_pos.mpr Fintype.card_pos))).trans_le hmass
  have hne : retained.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro he
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty] at hmasspos
    linarith)
  obtain ⟨a₀, ha₀⟩ := hne
  have hnonzero (k : K) : (selectedModel k).models (partner k) ≠ 0 := by
    intro hzero
    have h := hcorr a₀ ha₀ k
    rw [hzero, map_zero, norm_zero] at h
    have hpos : 0 < delta / (2 * M) := div_pos hdelta (by positivity)
    linarith
  let labels : K → PrecenterForecastNativeAtomLabel models :=
    fun k => ⟨⟨selectedBranch k, partner k⟩, hnonzero k⟩
  refine ⟨labels, retained, fun _ => rfl, hsub, hmasspos, ?_, ?_⟩
  · apply le_trans _ hmass
    apply div_le_div_of_nonneg_left hproductive.le
      (Finset.prod_pos (fun k _ => Nat.cast_pos.mpr Fintype.card_pos))
    calc
      (∏ k, (Fintype.card (Fin (selectedModel k).nterms) : ℝ))
          ≤ ∏ _k : K, termBound := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        intro k _
        simpa only [Fintype.card_fin] using hterms (selectedBranch k)
      _ = termBound ^ Fintype.card K := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ termBound ^ rank := pow_le_pow_right₀ hterm hrank
  · intro a ha k
    have h := hcorr a ha k
    rw [heval] at h
    have heq := dictionary.realizes (labels k)
    change (selectedModel k).models (partner k) = _ at heq
    rw [heq] at h
    exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ExternalKernelPrecenterNativePointPartners
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators TensorProduct Classical

noncomputable def externalNetMaskFamily
    {Freq X Y I : Type*} (F : Freq → X → Y → ℂ)
    (centers : Freq → I → Y → ℂ) {ε : ℝ}
    (hnet : ∀ f x, ∃ i, ∀ y, ‖F f x y - centers f i y‖ ≤ ε)
    (input : X → ℂ) : (Freq × I) → X → ℂ :=
  fun b x => if externalNetIndex (F b.1) (centers b.1) (hnet b.1) x = b.2
    then input x else 0

theorem exists_external_kernel_precenter_native_partners
    {L σ τ X Ω T I Freq NativeCoord Θ : Type*}
    [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [Fintype Ω] [Fintype T] [Fintype I] [Nonempty I]
    {s d r : ℕ} (D : RationalFilteredNilmanifold L s d)
    {w : σ → ℕ} {v : τ → ℕ}
    (U : Freq → X → D.Niltest w) (representative : I → X)
    {p B ε δ M termBound : ℝ}
    (hcomplex : ∀ f x, (U f x).ComplexityLE p)
    (hnet : ∀ f x, ∃ i, ∀ y, ‖(U f x).observable y -
      (U f (representative i)).observable y‖ ≤ ε)
    (input : X → ℂ) (models : (Freq × I) → CenteredForecastModel X)
    (nativeWeight : NativeCoord → ℕ) (degree : ℕ) (budget : ℝ)
    (sample : X → NativeCoord → ℤ) (twist : Θ → X → ℂ)
    (hnative : ∀ b i, (models b).models i ∈
      twistedNativeSampleFunctions nativeWeight degree budget sample twist)
    (hmodel : ∀ b, externalNetMaskFamily (fun f x => (U f x).observable)
      (fun f i => (U f (representative i)).observable) hnet input b =
        (∑ i, (models b).coefficient i • (models b).models i) + (models b).residual)
    (hc : ∀ b, (∑ i, |(models b).coefficient i|) ≤ M)
    (hterms : ∀ b, ((models b).nterms : ℝ) ≤ termBound)
    (hM : 0 < M) (hterm : 1 ≤ termBound)
    (code : Fin r → Option Freq)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (localLaw : Ω → FiniteProbabilityWeights T)
    (localOrbit : Ω → D.filtration.realification.PolynomialOrbit v)
    (physical : Ω → T → X) (point : Ω → T → τ → ℤ)
    (hB : 0 ≤ B) (hδ : 0 < δ) (herror : B * ε ≤ δ / 2)
    (hinput : ∀ x, ‖input x‖ ≤ B)
    (hresidual : ∀ a ∈ H, ∀ f i,
      ‖(localLaw a).complexMean (fun t => (models (f, i)).residual (physical a t) *
        ((U f (representative i)).withOrbit (localOrbit a)).eval (point a t))‖ ≤
          (δ / (2 * Fintype.card I)) / 2)
    (hscore : ∀ a ∈ H, ∀ i f, code i = some f → δ ≤
      ‖(localLaw a).complexMean (fun t => input (physical a t) *
        ((U f (physical a t)).withOrbit (localOrbit a)).eval (point a t))‖) :
    ∃ (chosen : KernelProjectionPresentPivot code → I)
      (fixedTwist : KernelProjectionPresentPivot code → Θ)
      (nativeValue : KernelProjectionPresentPivot code → X → ℂ)
      (_native : ∀ k, NativeSampleModel nativeWeight degree budget sample (nativeValue k))
      (retained : Finset Ω),
      retained ⊆ H ∧ 0 < outer.mass retained ∧
      outer.mass H / ((Fintype.card I : ℝ) ^ r * termBound ^ r) ≤ outer.mass retained ∧
      (∀ a k, ((U (kernelProjectionSelectedPivot code k) (representative (chosen k))).withOrbit
        (localOrbit a)).ComplexityLE p) ∧
      ∀ a ∈ retained, ∀ k, (δ / (2 * Fintype.card I)) / (2 * M) ≤
        ‖(localLaw a).complexMean (fun t =>
          (star (twist (fixedTwist k) (physical a t)) * nativeValue k (physical a t)) *
            ((U (kernelProjectionSelectedPivot code k) (representative (chosen k))).withOrbit
              (localOrbit a)).eval (point a t))‖ := by
  obtain ⟨chosen, masked, H', hmask, _, hsub, hpos, hmass, hlocalComplex, hlocal⟩ :=
    exists_external_kernel_pivot_masks D code U representative hcomplex hnet
      outer H hH localLaw localOrbit physical point input hB hδ herror hinput hscore
  let selectedBranch := fun k : KernelProjectionPresentPivot code =>
    (kernelProjectionSelectedPivot code k, chosen k)
  let family := externalNetMaskFamily (fun f x => (U f x).observable)
    (fun f i => (U f (representative i)).observable) hnet input
  have hfamily (k : KernelProjectionPresentPivot code) :
      family (selectedBranch k) = masked k := by
    funext x
    exact (hmask k x).symm
  obtain ⟨fixedTwist, nativeValue, native, retained, hretSub, hretPos, hretMass, hretScore⟩ :=
    exists_precenter_forecast_finiteLaw_native_partners family models
      nativeWeight degree budget sample twist hnative hmodel hM hterm
      (div_pos hδ (by positivity)) hc hterms selectedBranch
      (kernelProjectionPresentPivot_card_le code) outer H' hpos
      (fun a _ => localLaw a) physical
      (fun a k t => ((U (kernelProjectionSelectedPivot code k)
        (representative (chosen k))).withOrbit (localOrbit a)).eval (point a t))
      (fun a ha k => hresidual a (hsub ha) _ _)
      (by intro a ha k; rw [hfamily]; exact hlocal a ha k)
  refine ⟨chosen, fixedTwist, nativeValue, native, retained,
    fun a ha => hsub (hretSub ha), hretPos, ?_, hlocalComplex, hretScore⟩
  calc
    outer.mass H / ((Fintype.card I : ℝ) ^ r * termBound ^ r)
        = (outer.mass H / (Fintype.card I : ℝ) ^ r) / termBound ^ r := by
      rw [div_div]
    _ ≤ outer.mass H' / termBound ^ r :=
      div_le_div_of_nonneg_right hmass (pow_nonneg (by linarith) _)
    _ ≤ outer.mass retained := hretMass

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators TensorProduct Classical

theorem exists_external_kernel_precenter_native_point_partners
    {L σ X Ω T I Freq NativeCoord Θ : Type*}
    [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [Fintype Ω] [Fintype T] [Fintype I] [Nonempty I]
    {s d r : ℕ} (D : RationalFilteredNilmanifold L s d)
    {w : σ → ℕ}
    (U : Freq → X → D.Niltest w) (representative : I → X)
    {p B ε δ M termBound : ℝ}
    (hcomplex : ∀ f x, (U f x).ComplexityLE p)
    (hnet : ∀ f x, ∃ i, ∀ y, ‖(U f x).observable y -
      (U f (representative i)).observable y‖ ≤ ε)
    (input : X → ℂ) (models : (Freq × I) → CenteredForecastModel X)
    (nativeWeight : NativeCoord → ℕ) (degree : ℕ) (budget : ℝ)
    (sample : X → NativeCoord → ℤ) (twist : Θ → X → ℂ)
    (hnative : ∀ b i, (models b).models i ∈
      twistedNativeSampleFunctions nativeWeight degree budget sample twist)
    (hmodel : ∀ b, externalNetMaskFamily (fun f x => (U f x).observable)
      (fun f i => (U f (representative i)).observable) hnet input b =
        (∑ i, (models b).coefficient i • (models b).models i) + (models b).residual)
    (hc : ∀ b, (∑ i, |(models b).coefficient i|) ≤ M)
    (hterms : ∀ b, ((models b).nterms : ℝ) ≤ termBound)
    (hM : 0 < M) (hterm : 1 ≤ termBound)
    (code : Fin r → Option Freq)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (localLaw : Ω → FiniteProbabilityWeights T)
    (localPoint : Ω → T → D.Space) (physical : Ω → T → X)
    (hB : 0 ≤ B) (hδ : 0 < δ) (herror : B * ε ≤ δ / 2)
    (hinput : ∀ x, ‖input x‖ ≤ B)
    (hresidual : ∀ a ∈ H, ∀ f i,
      ‖(localLaw a).complexMean (fun t => (models (f, i)).residual (physical a t) *
        (U f (representative i)).observable (localPoint a t))‖ ≤
          (δ / (2 * Fintype.card I)) / 2)
    (hscore : ∀ a ∈ H, ∀ i f, code i = some f → δ ≤
      ‖(localLaw a).complexMean (fun t => input (physical a t) *
        (U f (physical a t)).observable (localPoint a t))‖) :
    ∃ (chosen : KernelProjectionPresentPivot code → I)
      (fixedTwist : KernelProjectionPresentPivot code → Θ)
      (nativeValue : KernelProjectionPresentPivot code → X → ℂ)
      (_native : ∀ k, NativeSampleModel nativeWeight degree budget sample (nativeValue k))
      (retained : Finset Ω),
      retained ⊆ H ∧ 0 < outer.mass retained ∧
      outer.mass H / ((Fintype.card I : ℝ) ^ r * termBound ^ r) ≤ outer.mass retained ∧
      (∀ k, (U (kernelProjectionSelectedPivot code k)
        (representative (chosen k))).ComplexityLE p) ∧
      ∀ a ∈ retained, ∀ k, (δ / (2 * Fintype.card I)) / (2 * M) ≤
        ‖(localLaw a).complexMean (fun t =>
          (star (twist (fixedTwist k) (physical a t)) * nativeValue k (physical a t)) *
            (U (kernelProjectionSelectedPivot code k)
              (representative (chosen k))).observable (localPoint a t))‖ := by
  let K := KernelProjectionPresentPivot code
  let functions := fun (k : K) x => (U (kernelProjectionSelectedPivot code k) x).observable
  let centers := fun (k : K) i =>
    (U (kernelProjectionSelectedPivot code k) (representative i)).observable
  have hselected (a : Ω) (ha : a ∈ H) (k : K) : δ ≤
      ‖(localLaw a).complexMean (fun t => input (physical a t) *
        functions k (physical a t) (localPoint a t))‖ :=
    hscore a ha k.val (kernelProjectionSelectedPivot code k)
      (kernelProjectionSelectedPivot_spec code k)
  obtain ⟨chosen, masked, H', hmask, _, hsub, hpos, hmass, hlocal⟩ :=
    exists_simultaneous_external_pivot_masks functions centers
      (fun k => hnet (kernelProjectionSelectedPivot code k)) outer H hH
      (fun a _ => localLaw a) physical (fun a _ t => localPoint a t)
      input hB hδ herror hinput hselected
  have hmassRank : outer.mass H / (Fintype.card I : ℝ) ^ r ≤ outer.mass H' := by
    apply le_trans _ hmass
    apply div_le_div_of_nonneg_left (outer.mass_nonneg H)
      (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
    exact pow_le_pow_right₀
      (by exact_mod_cast Fintype.card_pos : (1 : ℝ) ≤ Fintype.card I)
      (kernelProjectionPresentPivot_card_le code)
  let selectedBranch := fun k : KernelProjectionPresentPivot code =>
    (kernelProjectionSelectedPivot code k, chosen k)
  let family := externalNetMaskFamily (fun f x => (U f x).observable)
    (fun f i => (U f (representative i)).observable) hnet input
  have hfamily (k : KernelProjectionPresentPivot code) :
      family (selectedBranch k) = masked k := by
    funext x
    exact (hmask k x).symm
  obtain ⟨fixedTwist, nativeValue, native, retained, hretSub, hretPos, hretMass, hretScore⟩ :=
    exists_precenter_forecast_finiteLaw_native_partners family models
      nativeWeight degree budget sample twist hnative hmodel hM hterm
      (div_pos hδ (by positivity)) hc hterms selectedBranch
      (kernelProjectionPresentPivot_card_le code) outer H' hpos
      (fun a _ => localLaw a) physical
      (fun a k t => (U (kernelProjectionSelectedPivot code k)
        (representative (chosen k))).observable (localPoint a t))
      (fun a ha k => hresidual a (hsub ha) _ _)
      (by intro a ha k; rw [hfamily]; exact hlocal a ha k)
  refine ⟨chosen, fixedTwist, nativeValue, native, retained,
    fun a ha => hsub (hretSub ha), hretPos, ?_, fun k => hcomplex _ _, hretScore⟩
  calc
    outer.mass H / ((Fintype.card I : ℝ) ^ r * termBound ^ r)
        = (outer.mass H / (Fintype.card I : ℝ) ^ r) / termBound ^ r := by
      rw [div_div]
    _ ≤ outer.mass H' / termBound ^ r :=
      div_le_div_of_nonneg_right hmassRank (pow_nonneg (by linarith) _)
    _ ≤ outer.mass retained := hretMass

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ControlledMarkedPolynomialFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

theorem exists_controlled_prescribed_real_polynomial_lift
    {σ ι κ L M : Type*} [Fintype ι] [Fintype κ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (τ : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (w : σ → ℕ)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hentries : ∀ k i, RationalHeightLE (c.repr (φ (b i)) k) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 11) ∧ l ∣ m ∧
      ∀ (x : F.RealPolynomialSymbolGroup w)
        (q : (G.realification.adaptedPolynomialFiltration w).Group),
      (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ x.coord =
        (G.realPolynomialSymbolHom c τ hG w q).coord →
      ∃ z : (F.realification.adaptedPolynomialFiltration w).Group,
        F.realPolynomialSymbolHom b ω hF w z = x ∧
        F.realPolynomialGroupMap G φ hφ w z = q ∧
        (∀ (a : ℕ) (T : σ → ℝ), (∀ i, 0 < T i) →
          F.SymbolSlowBound b ω hF w T (Real.exp ((p + 2) ^ a)) x →
          CoefficientBound (c.baseChange ℝ) T (Real.exp ((p + 2) ^ a)) q.coord.val →
          CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + 2) ^ (a + 12))) z.coord.val) ∧
        (F.SymbolRationalGrid b ω hF w l x → CoefficientGrid (c.baseChange ℝ) l q.coord.val →
          CoefficientGrid (b.baseChange ℝ) m z.coord.val) := by
  classical
  obtain ⟨S, hS, hSlayer, hheight⟩ := F.exists_bounded_filtered_section G b ω hF c τ hG
    φ.toLinearMap hsurj hH hentries
  have hφm : ∀ i j, RationalHeightLE (LinearMap.toMatrix b c φ.toLinearMap i j) H := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    exact hentries i j
  have hSm : ∀ i j, RationalHeightLE (LinearMap.toMatrix c b S i j)
      (rationalKernelHeight (Fintype.card κ) H) := by
    intro i j
    simpa only [LinearMap.toMatrix_apply] using hheight i j
  let m := matrixDenominator (LinearMap.toMatrix c b S) *
    matrixDenominator (LinearMap.toMatrix b c φ.toLinearMap) * l
  obtain ⟨hm, hlm, _⟩ := sectionCorrectedPolynomial_denominator_bounds b c φ.toLinearMap S hφm hSm hl
  refine ⟨m, hm, filtered_section_pair_denominator_le_exp
    (LinearMap.toMatrix b c φ.toLinearMap) (LinearMap.toMatrix c b S) l hp hι hκ hHp hφm hSm hlp,
    hlm, ?_⟩
  intro x q hcompat
  obtain ⟨z, hz, hsymbol, hmarked⟩ := F.sectionCorrectedPolynomial_prescribed_symbol G φ hφ
    b ω hF c τ hG w S hS hSlayer x.coord q.coord hcompat
  refine ⟨⟨z⟩, NilpotentLieBCHGroup.ext hsymbol, NilpotentLieBCHGroup.ext hmarked, ?_, ?_⟩
  · intro a T hT hx hq
    change CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + 2) ^ (a + 12))) z.val
    rw [hz]
    have hx' : CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + 2) ^ a))
        (F.realSymbolRepresentative b ω hF w x.coord) :=
      F.realSymbolRepresentative_slow_coefficients b ω hF w T hT (Real.exp_nonneg _) x hx
    have hout := sectionCorrectedPolynomial_coefficientBound b c φ.toLinearMap S hφm hSm
      (F.realSymbolRepresentative b ω hF w x.coord) q.coord.val T hT
      (Real.exp_nonneg _) (Real.exp_nonneg _) hx' hq
    exact hout.mono _ T hT
      (filtered_section_coefficient_loss_le_exp (Fintype.card ι) (Fintype.card κ) H a hp hι hκ hHp)
  · intro hx hq
    change CoefficientGrid (b.baseChange ℝ) m z.val
    rw [hz]
    have hx' : CoefficientGrid (b.baseChange ℝ) l
        (F.realSymbolRepresentative b ω hF w x.coord) := by
      obtain ⟨v, hv⟩ := F.realSymbolRepresentative_rational_coefficients b ω hF w l x hx
      intro α
      exact ⟨fun i => v (α, i), funext (fun i => congrFun hv (α, i))⟩
    exact sectionCorrectedPolynomial_coefficientGrid b c φ.toLinearMap S
      (F.realSymbolRepresentative b ω hF w x.coord) q.coord.val hl hx' hq

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

theorem exists_controlled_marked_polynomial_factorization
    {σ ι κ L M : Type*} [Fintype ι] [Fintype κ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (τ : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (w : σ → ℕ)
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hentries : ∀ k i, RationalHeightLE (c.repr (φ (b i)) k) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 11) ∧ l ∣ m ∧
      ∀ (a : ℕ) (T : σ → ℝ), (∀ i, 0 < T i) →
      ∀ (g : (F.realification.adaptedPolynomialFiltration w).Group)
        (E P R : F.RealPolynomialSymbolGroup w),
      E * P * R = F.realPolynomialSymbolHom b ω hF w g →
      ∀ EF RF : (G.realification.adaptedPolynomialFiltration w).Group,
      (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ E.coord =
        (G.realPolynomialSymbolHom c τ hG w EF).coord →
      (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ R.coord =
        (G.realPolynomialSymbolHom c τ hG w RF).coord →
      F.SymbolSlowBound b ω hF w T (Real.exp ((p + 2) ^ a)) E →
      CoefficientBound (c.baseChange ℝ) T (Real.exp ((p + 2) ^ a)) EF.coord.val →
      F.SymbolRationalGrid b ω hF w l R →
      CoefficientGrid (c.baseChange ℝ) l RF.coord.val →
      ∃ e middle r : (F.realification.adaptedPolynomialFiltration w).Group,
        e * middle * r = g ∧
        F.realPolynomialSymbolHom b ω hF w e = E ∧
        F.realPolynomialSymbolHom b ω hF w middle = P ∧
        F.realPolynomialSymbolHom b ω hF w r = R ∧
        F.realPolynomialGroupMap G φ hφ w e = EF ∧
        F.realPolynomialGroupMap G φ hφ w r = RF ∧
        F.realPolynomialGroupMap G φ hφ w middle =
          EF⁻¹ * F.realPolynomialGroupMap G φ hφ w g * RF⁻¹ ∧
        CoefficientBound (b.baseChange ℝ) T (Real.exp ((p + 2) ^ (a + 12))) e.coord.val ∧
        CoefficientGrid (b.baseChange ℝ) m r.coord.val := by
  obtain ⟨m, hm, hmp, hlm, hlift⟩ := F.exists_controlled_prescribed_real_polynomial_lift
    G φ hφ b ω hF c τ hG w hsurj hH hl hentries hp hι hκ hHp hlp
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro a T hT g E P R hprod EF RF hE hR hEslow hEFbound hRgrid hRFgrid
  obtain ⟨e, he, heF, hebound, _⟩ := hlift E EF hE
  obtain ⟨r, hr, hrF, _, hrgrid⟩ := hlift R RF hR
  refine ⟨e, e⁻¹ * g * r⁻¹, r, by group, he, ?_, hr, heF, hrF, ?_,
    hebound a T hT hEslow hEFbound, hrgrid hRgrid hRFgrid⟩
  · rw [map_mul, map_mul, map_inv, map_inv, he, hr, ← hprod]
    group
  · rw [map_mul, map_mul, map_inv, map_inv, heF, hrF]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ControlledFixedMarkedNativeFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

def markedNativeLiftInput (p : ℝ) : ℝ := (p + 2) ^ 11 + p

theorem exists_controlled_marked_native_factorization (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι κ ξ L M : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype ξ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
      (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
      (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (c : Basis κ ℚ M) (τ : κ → ℕ)
      (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      (∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y) →
    ∀ (bk : Basis ξ ℚ (LinearMap.ker φ.toLinearMap))
      (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (Fintype.card ξ : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      (∀ i j, RationalHeightLE (b.repr (bk j : L) i) H) →
      (∀ k i, RationalHeightLE (c.repr (φ (b i)) k) H) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((markedNativeLiftInput p + C) ^ C) ∧ l ∣ m ∧
    ∀ (U : LieSubalgebra ℚ F.AssociatedGraded),
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω U.toSubmodule →
    ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
    ∀ (g : (F.realification.adaptedPolynomialFiltration w).Group)
      (E P R : F.RealPolynomialSymbolGroup w),
      E * P * R = F.realPolynomialSymbolHom b ω hF w g →
      P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U) →
    ∀ EF RF : (G.realification.adaptedPolynomialFiltration w).Group,
      (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ E.coord =
        (G.realPolynomialSymbolHom c τ hG w EF).coord →
      (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ R.coord =
        (G.realPolynomialSymbolHom c τ hG w RF).coord →
      F.SymbolSlowBound b ω hF w T (Real.exp ((p + 2) ^ a)) E →
      CoefficientBound (c.baseChange ℝ) T (Real.exp ((p + 2) ^ a)) EF.coord.val →
      F.SymbolRationalGrid b ω hF w l R →
      CoefficientGrid (c.baseChange ℝ) l RF.coord.val →
      coefficients ((EF⁻¹ * F.realPolynomialGroupMap G φ hφ w g * RF⁻¹).coord :
        VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) 0 ∈
        G.realGradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) 1 →
    ∃ (e middle r : (F.realification.adaptedPolynomialFiltration w).Group)
      (q : (F.gradedRefiltration U).realification.PolynomialOrbit w),
      e * middle * r = g ∧
      F.realPolynomialSymbolHom b ω hF w e = E ∧
      F.realPolynomialSymbolHom b ω hF w middle = P ∧
      F.realPolynomialSymbolHom b ω hF w r = R ∧
      F.realPolynomialGroupMap G φ hφ w e = EF ∧
      F.realPolynomialGroupMap G φ hφ w r = RF ∧
      F.realPolynomialGroupMap G φ hφ w middle =
        EF⁻¹ * F.realPolynomialGroupMap G φ hφ w g * RF⁻¹ ∧
      F.PolynomialSlowBound b w T (Real.exp ((markedNativeLiftInput p + C) ^ C)) e ∧
      F.PolynomialRationalGrid b w m r ∧
      VectorPolynomial.map
        (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra U).incl)).toLinearMap
        q.log = (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∧
      ∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := (F.gradedRefiltration U).lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra U).incl
        ((F.gradedRefiltration U).realification.polynomialOrbitRealEval w z q) =
          F.adaptedPolynomialRealValueHom w z middle := by
  obtain ⟨C, hC, hnormalize⟩ := exists_controlled_marked_kernel_normalization s (a + 12)
  refine ⟨C, hC, ?_⟩
  intro σ ι κ ξ L M _ _ _ _ _ _ _ _ F G φ hφ b ω hF c τ hG w hw hsurj
    bk H l p hH hl hp hι hκ hξ hσ hHp hlp hbracket hkernel hentries
  obtain ⟨m₀, hm₀, hm₀p, hlm₀, hlift⟩ := F.exists_controlled_marked_polynomial_factorization
    G φ hφ b ω hF c τ hG w hsurj hH hl hentries hp hι hκ hHp hlp
  let B := markedNativeLiftInput p
  have hpB : p ≤ B := by
    dsimp [B, markedNativeLiftInput]
    exact le_add_of_nonneg_left (by positivity)
  have hB : 0 ≤ B := hp.trans hpB
  have hm₀B : (m₀ : ℝ) ≤ Real.exp B := hm₀p.trans (Real.exp_le_exp.mpr
    (by dsimp [B, markedNativeLiftInput]; exact le_add_of_nonneg_right hp))
  obtain ⟨m, hm, hmp, hm₀m, hnorm⟩ := hnormalize F G φ hφ b ω hF w hw bk H m₀ B
    hH hm₀ hB (hι.trans hpB) (hξ.trans hpB) (hσ.trans hpB)
    (hHp.trans (Real.exp_le_exp.mpr hpB)) hm₀B hbracket hkernel
  refine ⟨m, hm, hmp, hlm₀.trans hm₀m, ?_⟩
  intro U hU T hT g E P R hprod hP EF RF hE hR hEslow hEF hRgrid hRF hconstant
  obtain ⟨e₀, middle₀, r₀, hprod₀, he₀, hp₀, hr₀, heF₀, hrF₀, hpF₀,
    hebound₀, hrgrid₀⟩ := hlift a T hT g E P R hprod EF RF hE hR hEslow hEF hRgrid hRF
  have hebound : F.PolynomialSlowBound b w T (Real.exp ((B + 2) ^ (a + 12))) e₀ :=
    F.polynomialSlowBound_mono b w T hT
      (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by linarith) _)) e₀ hebound₀
  have hrgrid : F.PolynomialRationalGrid b w m₀ r₀ := by
    choose v hv using hrgrid₀
    exact ⟨fun z => v z.1 z.2, funext (fun z => congrFun (hv z.1) z.2)⟩
  have hpc : realificationLieHom φ
      (coefficients (middle₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0) ∈
      ((F.gradedRefiltrationLayer U 1).map φ.toLinearMap).baseChange ℝ := by
    rw [F.gradedRefiltrationLayer_map G b ω hF c τ hG φ hφ U hU hsurj]
    have hlog := congrArg (fun z => coefficients
      (z.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) 0) hpF₀
    rw [F.realPolynomialGroupMap_log, coefficients_map] at hlog
    change realificationLieHom φ (coefficients
      (middle₀.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0) = _ at hlog
    rwa [hlog]
  obtain ⟨u, v, e, middle, r, _, _, _, _, hproduct, hEs, hPs, hRs,
    hEm, hPm, hRm, hconst, heslow, hrgrid⟩ := hnorm (F.gradedRefiltrationLayer U 1)
      (F.layer_succ_le_gradedRefiltrationLayer U 1) T hT e₀ middle₀ r₀ hebound hrgrid hpc
  have hmiddle : F.realPolynomialSymbolHom b ω hF w middle = P := hPs.trans hp₀
  have hvalues := (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF w U
    (F.realPolynomialSymbolHom b ω hF w middle).coord).mp
      (by rw [hmiddle]; exact hP)
  obtain ⟨q, hq, hqvalues⟩ := F.exists_native_pointwise_refiltered_orbit_of_constant U
    b ω hF w hw middle.coord hconst hvalues
  exact ⟨e, middle, r, q, hproduct.trans hprod₀, hEs.trans he₀, hmiddle, hRs.trans hr₀,
    hEm.trans heF₀, hRm.trans hrF₀, hPm.trans hpF₀, heslow, hrgrid, hq, hqvalues⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

def fixedMarkedNativeInput (a C : ℕ) (p : ℝ) : ℝ :=
  (p + C) ^ C + (p + 2) ^ a + p

theorem exists_controlled_fixed_marked_native_factorizations (s a : ℕ) :
    ∃ C₀ C₁ : ℕ, 2 ≤ C₀ ∧ 2 ≤ C₁ ∧
    ∀ {σ ι κ ξ L M : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype ξ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
      (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
      (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (c : Basis κ ℚ M) (τ : κ → ℕ)
      (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      (∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y) →
    ∀ (bk : Basis ξ ℚ (LinearMap.ker φ.toLinearMap))
      (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (Fintype.card ξ : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      (∀ i j k, RationalHeightLE (c.repr ⁅c i, c j⁆ k) H) →
      (∀ i j, RationalHeightLE (b.repr (bk j : L) i) H) →
      (∀ k i, RationalHeightLE (c.repr (φ (b i)) k) H) →
    ∃ m : ℕ, 0 < m ∧
      (m : ℝ) ≤ Real.exp ((markedNativeLiftInput (fixedMarkedNativeInput a C₀ p) + C₁) ^ C₁) ∧
      l ∣ m ∧
    ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
    ∀ X EF RF : (G.realification.adaptedPolynomialFiltration w).Group,
      G.PolynomialSlowBound c w T (Real.exp ((p + 2) ^ a)) EF →
      G.PolynomialRationalGrid c w l RF →
    ∃ (u : ℝ ⊗[ℚ] M) (v : M)
      (EF' RF' : (G.realification.adaptedPolynomialFiltration w).Group),
      (∀ i, 0 ≤ (c.baseChange ℝ).repr u i ∧ (c.baseChange ℝ).repr u i < 1) ∧
      (∀ i, ∃ z : ℤ, c.repr v i = z) ∧
      EF' = EF * G.realification.adaptedConstantGroupHom w ⟨u⟩ ∧
      RF' = G.realification.adaptedConstantGroupHom w ⟨(1 : ℝ) ⊗ₜ[ℚ] v⟩ * RF ∧
      G.realPolynomialSymbolHom c τ hG w EF' = G.realPolynomialSymbolHom c τ hG w EF ∧
      G.realPolynomialSymbolHom c τ hG w RF' = G.realPolynomialSymbolHom c τ hG w RF ∧
      G.PolynomialSlowBound c w T (Real.exp ((p + C₀) ^ C₀)) EF' ∧
      G.PolynomialRationalGrid c w m RF' ∧
    ∀ (U : LieSubalgebra ℚ F.AssociatedGraded),
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω U.toSubmodule →
    ∀ (g : (F.realification.adaptedPolynomialFiltration w).Group),
      F.realPolynomialGroupMap G φ hφ w g = X →
    ∀ E P R : F.RealPolynomialSymbolGroup w,
      E * P * R = F.realPolynomialSymbolHom b ω hF w g →
      P.coord ∈ realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w U) →
      (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ E.coord =
        (G.realPolynomialSymbolHom c τ hG w EF).coord →
      (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ R.coord =
        (G.realPolynomialSymbolHom c τ hG w RF).coord →
      F.SymbolSlowBound b ω hF w T (Real.exp ((p + 2) ^ a)) E →
      F.SymbolRationalGrid b ω hF w l R →
    ∃ (e middle r : (F.realification.adaptedPolynomialFiltration w).Group)
      (q : (F.gradedRefiltration U).realification.PolynomialOrbit w),
      e * middle * r = g ∧
      F.realPolynomialSymbolHom b ω hF w e = E ∧
      F.realPolynomialSymbolHom b ω hF w middle = P ∧
      F.realPolynomialSymbolHom b ω hF w r = R ∧
      F.realPolynomialGroupMap G φ hφ w e = EF' ∧
      F.realPolynomialGroupMap G φ hφ w r = RF' ∧
      F.realPolynomialGroupMap G φ hφ w middle = EF'⁻¹ * X * RF'⁻¹ ∧
      F.PolynomialSlowBound b w T
        (Real.exp ((markedNativeLiftInput (fixedMarkedNativeInput a C₀ p) + C₁) ^ C₁)) e ∧
      F.PolynomialRationalGrid b w m r ∧
      VectorPolynomial.map
        (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra U).incl)).toLinearMap
        q.log = (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∧
      ∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := (F.gradedRefiltration U).lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra U).incl
        ((F.gradedRefiltration U).realification.polynomialOrbitRealEval w z q) =
          F.adaptedPolynomialRealValueHom w z middle := by
  obtain ⟨C₀, hC₀, htarget⟩ := exists_controlled_marked_target_normalization s a
  obtain ⟨C₁, hC₁, hnative⟩ := exists_controlled_marked_native_factorization s 1
  refine ⟨C₀, C₁, hC₀, hC₁, ?_⟩
  intro σ ι κ ξ L M _ _ _ _ _ _ _ _ F G φ hφ b ω hF c τ hG w hw hsurj
    bk H l p hH hl hp hι hκ hξ hσ hHp hlp hbracket htargetBracket hkernel hentries
  obtain ⟨n, hn, hnp, hln, hnorm⟩ :=
    htarget G c τ hG w hw H l p hH hl hp hκ hσ hHp hlp htargetBracket
  let B := fixedMarkedNativeInput a C₀ p
  have htarget0 : 0 ≤ (p + C₀) ^ C₀ := by positivity
  have hslow0 : 0 ≤ (p + 2) ^ a := by positivity
  have hpB : p ≤ B := by dsimp [B, fixedMarkedNativeInput]; linarith
  have htargetB : (p + C₀) ^ C₀ ≤ B := by dsimp [B, fixedMarkedNativeInput]; linarith
  have hslowB : (p + 2) ^ a ≤ B := by dsimp [B, fixedMarkedNativeInput]; linarith
  have hB : 0 ≤ B := hp.trans hpB
  obtain ⟨m, hm, hmp, hnm, hfactor⟩ := hnative F G φ hφ b ω hF c τ hG w hw hsurj
    bk H n B hH hn hB (hι.trans hpB) (hκ.trans hpB) (hξ.trans hpB) (hσ.trans hpB)
    (hHp.trans (Real.exp_le_exp.mpr hpB)) (hnp.trans (Real.exp_le_exp.mpr htargetB))
    hbracket hkernel hentries
  refine ⟨m, hm, hmp, hln.trans hnm, ?_⟩
  intro T hT X EF RF hEF hRF
  obtain ⟨u, v, EF', PH', RF', hu, hv, hEF', hRF', hproduct, hESym, _, hRSym,
    hconstant, hEFslow, hRFgrid⟩ := hnorm T hT EF (EF⁻¹ * X * RF⁻¹) RF hEF hRF
  have hproduct' : EF' * PH' * RF' = X := hproduct.trans (by group)
  have hmiddle : PH' = EF'⁻¹ * X * RF'⁻¹ := by
    calc
      PH' = EF'⁻¹ * (EF' * PH' * RF') * RF'⁻¹ := by group
      _ = _ := by rw [hproduct']
  refine ⟨u, v, EF', RF', hu, hv, hEF', hRF', hESym, hRSym, hEFslow,
    G.polynomialRationalGrid_of_dvd c w hn hnm RF' hRFgrid, ?_⟩
  intro U hU g hg E P R hprod hP hE hR hEslow hRgrid
  have hfirst : coefficients ((EF'⁻¹ * F.realPolynomialGroupMap G φ hφ w g * RF'⁻¹).coord :
      VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) 0 ∈
      G.realGradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) 1 := by
    rw [hg, ← hmiddle]
    exact Submodule.baseChange_mono ℝ
      (G.layer_succ_le_gradedRefiltrationLayer (U.map (F.associatedGradedMap G φ hφ)) 1) hconstant
  have hEslow' : F.SymbolSlowBound b ω hF w T (Real.exp ((B + 2) ^ 1)) E :=
    F.symbolSlowBound_mono b ω hF w T hT
      (Real.exp_le_exp.mpr (by simpa only [pow_one] using hslowB.trans (by linarith))) E hEslow
  have hEFslow' : CoefficientBound (c.baseChange ℝ) T (Real.exp ((B + 2) ^ 1)) EF'.coord.val :=
    G.polynomialSlowBound_mono c w T hT
      (Real.exp_le_exp.mpr (by simpa only [pow_one] using htargetB.trans (by linarith))) EF' hEFslow
  have hRFgrid' : CoefficientGrid (c.baseChange ℝ) n RF'.coord.val := by
    obtain ⟨z, hz⟩ := hRFgrid
    intro α
    exact ⟨fun i => z (α, i), funext (fun i => congrFun hz (α, i))⟩
  obtain ⟨e, middle, r, q, hprod', he, hmid, hr, heF, hrF, hmidF, heslow,
    hrgrid, hq, hvalues⟩ := hfactor U hU T hT g E P R hprod hP EF' RF'
      (hE.trans (congrArg NilpotentLieBCHGroup.coord hESym).symm)
      (hR.trans (congrArg NilpotentLieBCHGroup.coord hRSym).symm)
      hEslow' hEFslow' (F.symbolRationalGrid_mono b ω hF w hl hln R hRgrid) hRFgrid' hfirst
  exact ⟨e, middle, r, q, hprod', he, hmid, hr, heF, hrF, hmidF.trans (by rw [hg]),
    heslow, hrgrid, hq, hvalues⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FormalMarkedOrbitTranslation
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration
open VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {L M σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}

theorem map_log_constantGroupOrbit_mul_of_realificationMap_eq_one
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (φ : L →ₗ⁅ℚ⁆ M) (w : σ → ℕ)
    (orbit : F.realification.PolynomialOrbit w) (z : F.realification.Group)
    (hz : realificationMap (hnil := F.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ z = 1) :
    VectorPolynomial.map (realLieHomToRat (realificationLieHom φ)).toLinearMap
        (F.realification.constantGroupOrbit w z * orbit).log =
      VectorPolynomial.map (realLieHomToRat (realificationLieHom φ)).toLinearMap orbit.log := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval₂_zero (K := ℝ)
  intro x
  rw [map_sub]
  apply sub_eq_zero.mpr
  have he : realificationMap (hnil := F.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ
        (F.realification.polynomialOrbitRealEval w x
          (F.realification.constantGroupOrbit w z * orbit)) =
      realificationMap (hnil := F.lowerCentralSeries_eq_bot)
        (hM := G.lowerCentralSeries_eq_bot) φ
          (F.realification.polynomialOrbitRealEval w x orbit) := by
    rw [map_mul, polynomialOrbitRealEval_constantGroupOrbit, map_mul, hz, one_mul]
  have hc := congrArg NilpotentLieBCHGroup.coord he
  calc
    _ = realificationLieHom φ
        (eval₂ x (F.realification.constantGroupOrbit w z * orbit).log) :=
      eval₂_map (realificationLieHom φ).toLinearMap x _
    _ = realificationLieHom φ (eval₂ x orbit.log) := hc
    _ = _ := (eval₂_map (realificationLieHom φ).toLinearMap x orbit.log).symm

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.MarkedExternalKernelProjectionScoreRestoration
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open VectorPolynomial NilpotentLieFiltration
open scoped TensorProduct

variable {L M σ τ Ω J X : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d t : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [Fintype Ω] [Fintype J]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ} {v : τ → ℕ}

theorem exists_external_kernelProjection_prescribed_marked_orbit
    (tests : X → D.Niltest w) (htests : ∀ x, (tests x).UnitIntervalValued)
    (G : NilpotentLieFiltration M t) (φ : L →ₗ⁅ℚ⁆ M)
    (K : Submodule ℚ L) (hK : K ≤ D.filtration.layer s)
    (hkernel : K ≤ LinearMap.ker φ.toLinearMap)
    (orbit : D.filtration.realification.PolynomialOrbit v)
    (marked : G.realification.PolynomialOrbit v)
    (hmark : map (realLieHomToRat (realificationLieHom φ)).toLinearMap orbit.log = marked.log)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (localLaw : Ω → FiniteProbabilityWeights J)
    (physical : Ω → J → X) (point : Ω → J → τ → ℤ) (weight : Ω → J → ℂ)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hweight : ∀ a ∈ H, ∀ j, ‖weight a j‖ ≤ B)
    (hscore : ∀ a ∈ H, δ ≤ ((localLaw a).complexMean
      (fun j => weight a j * (((tests (physical a j)).kernelProjection K hK).withOrbit orbit).eval
        (point a j))).re) :
    ∃ restored : D.filtration.realification.PolynomialOrbit v,
      map (realLieHomToRat (realificationLieHom φ)).toLinearMap restored.log = marked.log ∧
      ∃ z : D.RealGroup,
        restored = D.filtration.realification.constantGroupOrbit v z * orbit ∧
        z.coord ∈ K.baseChange ℝ ∧
        NilpotentLieBCHGroup.realificationMap
          (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := G.lowerCentralSeries_eq_bot) φ z = 1 ∧
        (∀ x, ((tests x).withOrbit restored).observable = (tests x).observable ∧
          ((tests x).withOrbit restored).normBound = (tests x).normBound ∧
          ((tests x).withOrbit restored).lipBound = (tests x).lipBound ∧
          ((tests x).withOrbit restored).UnitIntervalValued ∧
          ∀ p, ((tests x).withOrbit restored).ComplexityLE p ↔ (tests x).ComplexityLE p) ∧
        ∃ H' : Finset Ω, H' ⊆ H ∧ 0 < outer.mass H' ∧
          δ / (2 * B) * outer.mass H ≤ outer.mass H' ∧
          ∀ a ∈ H', δ / 2 ≤ ((localLaw a).complexMean
            (fun j => weight a j * ((tests (physical a j)).withOrbit restored).eval
              (point a j))).re := by
  obtain ⟨z, hz, _, H', hsub, hpos, hmass, hs⟩ :=
    exists_external_kernelProjection_restored_orbit tests htests K hK orbit
      outer H hH localLaw physical point weight hB hδ hweight hscore
  have hzmark : NilpotentLieBCHGroup.realificationMap
      (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ z = 1 :=
    (NilpotentLieBCHGroup.coord_mem_realificationKernel_iff
      (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := G.lowerCentralSeries_eq_bot) φ z).mp
        (Submodule.baseChange_mono ℝ hkernel hz)
  let restored := D.filtration.realification.constantGroupOrbit v z * orbit
  have hrestored : map (realLieHomToRat (realificationLieHom φ)).toLinearMap
      restored.log = marked.log :=
    (D.filtration.map_log_constantGroupOrbit_mul_of_realificationMap_eq_one
      G φ v orbit z hzmark).trans hmark
  refine ⟨restored, hrestored, z, rfl, hz, hzmark, ?_, H', hsub, hpos, hmass, ?_⟩
  · intro x
    exact ⟨rfl, rfl, rfl, htests x, fun _ => Iff.rfl⟩
  · intro a ha
    exact hs a ha

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ExternalFamilyKernelProjectionQuantitative
noncomputable section
namespace OAI

section

namespace Erdos3

open Module CircleFourier
open scoped TensorProduct BigOperators Classical

theorem exists_external_family_quantitative_kernel_projection_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L σ X Ω G : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [Fintype Ω] [Fintype G]
      {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
      (T : X → D.Niltest w) (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (∀ x, (T x).UnitIntervalValued) → (∀ x, (T x).ComplexityLE p) →
      ∀ (P : Submodule ℚ L) (hP : P ≤ D.filtration.layer s),
      ∀ (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
        (localLaw : Ω → FiniteProbabilityWeights G) (physical : Ω → G → X)
        (path : Ω → G → D.Space) (weight : Ω → G → ℂ),
      (∀ a x, ‖weight a x‖ ≤ Real.exp p) →
      (∀ a ∈ productive, Real.exp (-p) ≤ ((localLaw a).complexMean
        (fun x => weight a x * (T (physical a x)).observable (path a x))).re) →
      ∃ (J : Type) (inst : Fintype J), letI := inst
      ∃ (eta : J → L →ₗ[ℚ] ℚ) (U : J → X → D.Niltest w)
        (code : Fin (finrank ℚ P) → Option J) (S : X → D.Niltest w) (retained : Finset Ω),
        (Fintype.card J : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ (p + 2) ^ C) ∧
        (∀ j x, (U j x).ComplexityLE ((p + 2) ^ C) ∧
          (U j x).orbit = (T x).orbit ∧ (U j x).normBound = (T x).normBound ∧
          (U j x).lipBound = (T x).lipBound) ∧
        (∀ j a (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
          (U j a).observable (z • x) =
            character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) *
              (U j a).observable x) ∧
        (∀ x, (S x).UnitIntervalValued ∧ (S x).ComplexityLE ((p + 2) ^ C) ∧
          (S x).orbit = (T x).orbit) ∧
        (∀ x, S x = (T x).kernelProjection (frequencyCodeKernel P eta code)
          ((finiteFrequencyKernel_le P _ _).trans hP)) ∧
        (∀ a (z : D.RealGroup), z.coord ∈ (frequencyCodeKernel P eta code).baseChange ℝ →
          ∀ x, (S a).observable (z • x) = (S a).observable x) ∧
        retained ⊆ productive ∧
        outer.mass productive * Real.exp (-((p + 2) ^ C)) ≤ outer.mass retained ∧
        ∀ a ∈ retained,
          (∀ i j, code i = some j → Real.exp (-((p + 2) ^ C)) <
            ‖(localLaw a).complexMean (fun x =>
              weight a x * (U j (physical a x)).observable (path a x))‖) ∧
          Real.exp (-((p + 2) ^ C)) ≤ ((localLaw a).complexMean
            (fun x => weight a x * (S (physical a x)).observable (path a x))).re := by
  let R : Polynomial ℕ := Polynomial.X
  let Q := 2 * R + 8
  let A := (Q + 3) ^ 9 + 2 * Q + 2
  let V := 2 * A * (2 * A + 2) ^ 4 + ((2 * A + 2) ^ 4 + A + (Q + 3) ^ 5 + 2) ^ 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    (Q + 2 * V + R + 10 + R * (V + 1))
  refine ⟨C, hC, ?_⟩
  intro L σ X Ω G _ _ s d _ _ _ _ _ _ D w T p hp hD hT hTc P hP
    outer productive localLaw physical path weight hweight hscore
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let q := 2 * p + 8
  let v := verticalDecompositionBudget q
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hv : 0 ≤ v := verticalDecompositionBudget_nonneg hq
  have hprod : 0 ≤ p * (v + 1) := by positivity
  have hb : q + 2 * v + p + 10 + p * (v + 1) ≤ (p + 2) ^ C := by
    simpa [R, Q, A, V, q, v, verticalDecompositionBudget, centralActionBudget,
      Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + 2) ^ C := by linarith
  have hvC : v ≤ (p + 2) ^ C := by linarith
  have htC : p + v + 8 ≤ (p + 2) ^ C := by linarith
  have hnC : p * (v + 1) ≤ (p + 2) ^ C := by linarith
  have hsC : p + 1 ≤ (p + 2) ^ C := by linarith
  obtain ⟨J, inst, eta, U, hJ, hheight, hU, hvert, hint, hchar, happrox, hintError, hrealError⟩ :=
    D.exists_externalFamily_vertical_expansion hq (hD.mono D hpq) T
      (fun x => (hTc x).mono hpq) (Real.exp (-q)) (Real.exp_pos (-q))
      (by rw [Real.exp_neg, inv_inv])
  let _ := inst
  have hsmall := frequency_projection_error_bound hp hJ
  obtain ⟨code, S, retained, hidentity, hS, hSinv, hretained, hmass, hlocal⟩ :=
    RationalFilteredNilmanifold.Niltest.exists_external_family_common_positive_kernel_projection
      T hT hTc P hP eta U hvert outer productive localLaw physical path weight
      (Real.exp_nonneg p) (Real.exp_nonneg (-(p + v + 8))) hweight happrox hscore hsmall
  have hdim : (finrank ℚ P : ℝ) ≤ p := by
    have h := Submodule.finrank_le P
    rw [finrank_eq_card_basis D.basis, Fintype.card_fin] at h
    exact (Nat.cast_le.mpr h).trans hD.1
  refine ⟨J, inst, eta, U, code, S, retained,
    hJ.trans (Real.exp_le_exp.mpr hvC), fun j i => (hheight j i).trans hvC,
    fun j x => ⟨(hU j x).1.mono hqC, (hU j x).2⟩, hvert,
    fun x => ⟨(hS x).1, (hS x).2.1.mono (hpq.trans hqC), (hS x).2.2⟩,
    hidentity, hSinv, hretained, ?_, ?_⟩
  · exact (mass_div_frequency_count (outer.mass_nonneg productive) hp hv hdim hJ hnC).trans hmass
  · intro a ha
    obtain ⟨hpivot, hpositive⟩ := hlocal a ha
    refine ⟨fun i j hij => (Real.exp_le_exp.mpr (neg_le_neg htC)).trans_lt (hpivot i j hij), ?_⟩
    exact ((Real.exp_le_exp.mpr (by linarith : -((p + 2) ^ C) ≤ -p - 1)).trans
      (exp_sub_one_le_half_exp (-p))).trans hpositive

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeOptionTargetObservableRegularity
noncomputable section
namespace OAI

section

universe u v w₀ w₁ w₂

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct NNReal

def nativeOptionTargetObservableBudget (p : ℝ) : ℝ :=
  (p + 3) ^ 2 + 2 + 2 * ((p + 3) ^ 2 + 4) ^ 2

variable {Pivot : Type v} {LQ : Type u} {LS : Type w₀} {Param : Type w₁} {σ : Type w₂}
    [Fintype Pivot] {LP : Pivot → Type u}
    [LieRing LQ] [LieAlgebra ℚ LQ] [LieRing LS] [LieAlgebra ℚ LS]
    [∀ j, LieRing (LP j)] [∀ j, LieAlgebra ℚ (LP j)]
    {s t dQ dS : ℕ} {dp : Pivot → ℕ}
    (Q : RationalFilteredNilmanifold LQ s dQ)
    (partners : ∀ j, RationalFilteredNilmanifold (LP j) s (dp j))
    {Source : RationalFilteredNilmanifold LS t dS}
    {ψ : LS →ₗ⁅ℚ⁆ (∀ i : Option Pivot, optionLieSpace LQ LP i)}
    [TopologicalSpace (ℝ ⊗[ℚ] LQ)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LQ)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LQ)] [T2Space (ℝ ⊗[ℚ] LQ)]
    [∀ j, TopologicalSpace (ℝ ⊗[ℚ] LP j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] LP j)]
    [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] LP j)] [∀ j, T2Space (ℝ ⊗[ℚ] LP j)]
    [TopologicalSpace (ℝ ⊗[ℚ] (∀ i : Option Pivot, optionLieSpace LQ LP i))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i : Option Pivot, optionLieSpace LQ LP i))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i : Option Pivot, optionLieSpace LQ LP i))]
    [T2Space (ℝ ⊗[ℚ] (∀ i : Option Pivot, optionLieSpace LQ LP i))]

theorem AdaptedMapGeometryData.optionTarget_observable_regularity
    {p0 q : ℝ}
    (geometry : Source.AdaptedMapGeometryData (optionProduct Q partners) ψ ((p0 + 3) ^ 2) q)
    {w : σ → ℕ} (descended : Param → Q.Niltest w)
    (hp0 : 0 ≤ p0) (hQ : Q.GeometryComplexityLE p0)
    (hunit : ∀ x, (descended x).UnitIntervalValued)
    (hcomplexity : ∀ x, (descended x).ComplexityLE p0) :
    (∀ x (y : geometry.target.model.Space),
      (optionOriginalObservable Q partners (fun x => (descended x).observable) x y).im = 0 ∧
      0 ≤ (optionOriginalObservable Q partners (fun x => (descended x).observable) x y).re ∧
      (optionOriginalObservable Q partners (fun x => (descended x).observable) x y).re ≤ 1) ∧
    (∀ x (y : geometry.target.model.Space),
      ‖optionOriginalObservable Q partners (fun x => (descended x).observable) x y‖ ≤ 1) ∧
    (∀ x, letI := geometry.target.model.metricSpace;
      LipschitzWith ⟨Real.exp (nativeOptionTargetObservableBudget p0), Real.exp_nonneg _⟩
        (fun y : geometry.target.model.Space =>
          optionOriginalObservable Q partners (fun x => (descended x).observable) x y)) ∧
    ∀ (sites : Set Param) (entropy : ℝ → ℝ),
      (∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
        (n : ℝ) ≤ entropy η ∧ ∃ rep : Fin n → {x : Param // x ∈ sites},
          ∀ x ∈ sites, ∃ i, ∀ y,
            ‖(descended x).observable y - (descended (rep i).val).observable y‖ ≤ η) →
      ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
        (n : ℝ) ≤ entropy η ∧ ∃ rep : Fin n → {x : Param // x ∈ sites},
          ∀ x ∈ sites, ∃ i, ∀ y : geometry.target.model.Space,
            ‖optionOriginalObservable Q partners (fun x => (descended x).observable) x y -
              optionOriginalObservable Q partners (fun x => (descended x).observable)
                (rep i).val y‖ ≤ η := by
  classical
  let ℓ : ℝ≥0 := ⟨Real.exp p0, Real.exp_nonneg _⟩
  have hLip (x : Param) : letI := Q.metricSpace; LipschitzWith ℓ (descended x).observable := by
    let := Q.metricSpace
    apply (descended x).lipschitz.weaken
    change ((descended x).lipBound : ℝ) ≤ Real.exp p0
    have hb := (descended x).observable_budget (hcomplexity x)
    linarith [(descended x).normBound.coe_nonneg]
  let jointGeo := (p0 + 3) ^ 2
  let r := jointGeo + 2
  have hjoint : 0 ≤ jointGeo := by dsimp [jointGeo]; positivity
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hpr : p0 ≤ r := by dsimp [r, jointGeo]; nlinarith
  have htotal : (Fintype.card (Σ i : Option Pivot, Fin (optionDimension dQ dp i)) : ℝ) ≤
      jointGeo := by
    simpa only [finrank_eq_card_basis (optionProduct Q partners).basis, Fintype.card_fin] using
      geometry.target_dimension
  have hH : (⌈Real.exp (jointGeo + 1)⌉₊ : ℝ) ≤ Real.exp r := by
    simpa only [r, show jointGeo + 1 + 1 = jointGeo + 2 by ring] using
      ceil_exp_le_exp_add_one (show 0 ≤ jointGeo + 1 by linarith)
  have hbound := optionOriginalAdaptedLipschitzBound_le_exp Q partners ℓ
    ⌈Real.exp (jointGeo + 1)⌉₊ hr (Real.exp_le_exp.mpr hpr) (hQ.1.trans hpr)
    (htotal.trans (by dsimp [r]; linarith)) hH
  refine ⟨optionOriginalObservable_adapted_unit_interval Q partners
      (fun x => (descended x).observable) geometry.target hunit,
    fun x y => (hunit x).norm_le_one (optionOriginalSpaceProjection Q partners y), ?_, ?_⟩
  · intro x
    let := geometry.target.model.metricSpace
    have hl := optionOriginalObservable_adapted_lipschitz_of_logHeight Q partners
      (fun x => (descended x).observable) geometry.target ℓ (jointGeo + 1)
      geometry.target_forward hLip x
    apply hl.weaken
    change (optionOriginalAdaptedLipschitzBound (L₀ := LQ) (L := LP)
      (d₀ := dQ) (d := dp) ℓ ⌈Real.exp (jointGeo + 1)⌉₊ : ℝ) ≤
        Real.exp (nativeOptionTargetObservableBudget p0)
    convert hbound using 1
    unfold nativeOptionTargetObservableBudget r jointGeo
    congr 1
    ring
  · intro sites entropy hnets
    exact optionOriginalObservable_adapted_member_nets Q partners
      (fun x => (descended x).observable) geometry.target sites entropy hnets

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NativeAdaptedOrdinaryResetGeometry
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {L QL ML : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing QL] [LieAlgebra ℚ QL] [LieRing ML] [LieAlgebra ℚ ML]
    {s t r d e f : ℕ}
    {D : RationalFilteredNilmanifold L s d}
    {Q : RationalFilteredNilmanifold QL t e}
    {Mmark : RationalFilteredNilmanifold ML r f}
    {ψ : L →ₗ⁅ℚ⁆ QL} {φ : QL →ₗ⁅ℚ⁆ ML}
    {pg qg pm qm p0 : ℝ}

namespace AdaptedMapGeometryData

theorem ordinaryResetGeometry
    (geometry : D.AdaptedMapGeometryData Q ψ pg qg)
    (markGeometry : Q.FixedSourceAdaptedMarkGeometryData Mmark geometry.target φ pm qm)
    (hp0 : 0 ≤ p0) (hgeom : qg ≤ p0) (hmark : qm ≤ p0) (hgen : pg ≤ p0) :
    geometry.target.model.GeometryComplexityLE p0 ∧
    markGeometry.target.model.GeometryComplexityLE p0 ∧
    (∀ i j, rationalLogHeight
      (markGeometry.target.model.basis.repr (markGeometry.target.basis j) i) ≤ p0) ∧
    (∀ i j, rationalLogHeight
      (markGeometry.target.basis.repr (φ (geometry.target.basis j)) i) ≤ p0) ∧
    (∀ i j, rationalLogHeight
      (markGeometry.target.model.basis.repr (φ (geometry.target.model.basis j)) i) ≤ p0) ∧
    (Fintype.card (Fin (finrank ℚ L)) : ℝ) ≤ p0 ∧
    (Fintype.card (Fin (finrank ℚ QL)) : ℝ) ≤ p0 ∧
    (Fintype.card (Fin (finrank ℚ ML)) : ℝ) ≤ p0 := by
  have hsourceGeometry := geometry.target_geometry.mono geometry.target.model hgeom
  have hmarkedGeometry := markGeometry.target_geometry.mono markGeometry.target.model hmark
  refine ⟨hsourceGeometry, hmarkedGeometry, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    change rationalLogHeight (markGeometry.target.basis.repr
      (markGeometry.target.basis j) i) ≤ p0
    rw [Basis.repr_self]
    simp only [Finsupp.single_apply]
    split_ifs <;> simpa [rationalLogHeight] using hp0
  · exact fun i j => (markGeometry.entries_logHeight i j).trans hmark
  · exact fun i j => (markGeometry.entries_logHeight i j).trans hmark
  · simpa only [Fintype.card_fin] using geometry.source_dimension.trans hgen
  · simpa only [Fintype.card_fin] using geometry.target_dimension.trans hgen
  · simpa only [Fintype.card_fin] using hmarkedGeometry.1

end AdaptedMapGeometryData
end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

