import ResearchSupport.GRHSource.New.RealPlace.LocalTheorem
import ResearchSupport.GRHSource.New.RealPlace.ComplexGauge

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Summing the local theorem over shells at C; explicit band bound for forms. -/

noncomputable section


open MeasureTheory Size Fintype Real Level Shape ENNReal Finset Gauge RealPlaceSizes
variable {j s : ℕ} {𝔰 : Shape} {I : Type} [Fintype I] (F : C(𝔰.G₁, EuclideanSpace ℂ I))
  {p q : ℕ → ℂˣ} {ρ L t ε b : ℝ} {rep F₀ n W}

/-- A pair (F₀, F) of a Bessel function and its cut satisfying `IsCutPair` b n, with numerical
conditions: ρ a fixed power of b, |κ| = s + 3(ϱ+1) + 2, and lower bounds on ρ, s, |κ|, ϱ, b. -/
structure IsCutBessel rep ρ s b F₀ n extends IsCutPair b n rep (·.rec F₀ F), RealPlaceSizes 𝔰 ρ s b

namespace IsCutBessel

variable {F} (hF : IsCutBessel F rep ρ s b F₀ n) (hj : j ≤ 𝔰.ϱ)

/-- The number (vol U(k)/vol U(r))/(λ|I|)², with k, r the ranks of X₀ and the whole space, and λ
= `RealPlaceSizes.haarRatio` the ratio of 𝖬 to the Haar measure of G₁. -/
def formConst := volU 𝔰.k / volU 𝔰.r / (hF.haarRatio.toReal * card I) ^ 2

lemma isCut_complexLevel : hF.complexLevel.IsCut F := have h := hF.isBesselFunction .cut
  ⟨⟨h.1, by simpa using h.2⟩,
    (_root_.exists_norm_le_of_besselSize_le <| hF.rho_eq ▸ hF.inCut_of_ne_zero _ ·)⟩

lemma volumeExponent_eq : hF.complexLevel.volumeExponent =
  s := by simp [Level.volumeExponent, hF.k_eq]

/-- For F satisfying `IsCutBessel`, some L ≥ ρ makes p, q heads of length j for the gauge of size
L, and L^K ≤ R^{(K+6)(2j+1)}·𝗁(p)𝗁(q), 𝗁 = `headWeight` K j, for every R ≥ ρ bounding all
|p₁⋯p_l|, |q₁⋯q_l|, l ≤ j. -/
lemma exists_gauge_isHead j p q K : ∃ L, ∃ h : ρ ≤ L, (hF.gauge h).IsHead j p ∧ (hF.gauge h).IsHead
  j q ∧ ∀ R ≥ ρ, (∀ l ≤ j, ‖(∏ a ∈ range l, p a).1‖ ≤ R ∧ ‖(∏ a ∈ range l, q a).1‖ ≤ R) →
  L ^ K ≤ R ^ ((K + 6) * (2 * j + 1)) * (headWeight K j p * headWeight K j q) := by
  have n {L B R} {x : ℂˣ} (c : L ^ K ≤ B) (h : ‖x.1‖ ≤ R) (_ : 1 ≤ L) (_ : 1 ≤ R) :
      max L ‖x.1‖⁻¹ ^ K ≤ B * (R ^ (K + 6) * dampedPower K ‖x.1‖⁻¹) := by
    grw [dampedPower, ← c, max_def, min_def]
    split_ifs <;> simp [field, pow_add] <;> (try grw [h]) <;> bound
  simp [IsHead, RealPlaceSizes.gauge, headWeight, -Units.coe_prod]
  refine' j.rec ⟨ρ, by simp; grw [← le_self_add]; bound [hF.ten_le]⟩
    fun j ⟨L, a, b, h, c⟩ ↦ ⟨_, _, _, _, fun R r z ↦ (n (n (c R r _) (z _ .refl).1 ..) (z _
    .refl).2 ..).trans_eq (by simp [prod_range_succ]; ring)⟩ <;> clear n <;> grind [hF.ten_le]

private lemma compact_shell_band_exponent (N i S : ℕ) (hN : 0 < N)
    (hS : 1000000000 * N ^ 3 < S) :
    9999 * N + 2 * (1500000 * N ^ 3) + 11 * N * (i + 1) * (9900000 * N ^ 3) + 2 + (i + 1) ≤
      11 * N * i * S + 1000000000 * N ^ 4 := by
  let K := 9900000 * N ^ 3
  have hn3 : 0 < N ^ 3 := pow_pos hN _
  have hn4 : 0 < N ^ 4 := pow_pos hN _
  have hN4 : N ≤ N ^ 4 := by simpa only [pow_one] using Nat.pow_le_pow_right hN (show 1 ≤ 4 by decide)
  have h34 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN (by decide)
  have hKS : K + 1 ≤ S := by dsimp only [K]; omega
  have h11 : 1 ≤ 11 * N := by omega
  have hiLe : i ≤ 11 * N * i := by simpa only [one_mul] using Nat.mul_le_mul_right i h11
  have hiPart : 11 * N * i * K + i ≤ 11 * N * i * S := calc
    _ ≤ 11 * N * i * K + 11 * N * i := Nat.add_le_add_left hiLe _
    _ = (11 * N * i) * (K + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hKS
  have hBase : 9999 * N + 3000000 * N ^ 3 + 108900000 * N ^ 4 + 3 ≤
      1000000000 * N ^ 4 := by omega
  calc
    _ = (9999 * N + 3000000 * N ^ 3 + 108900000 * N ^ 4 + 3) + (11 * N * i * K + i) := by
      dsimp only [K]
      ring
    _ ≤ (1000000000 * N ^ 4) + (11 * N * i * S) := Nat.add_le_add hBase hiPart
    _ = _ := Nat.add_comm _ _

include hj

/-- Let F be cut, j ≤ ϱ, p, q heads for L ≥ ρ, W Bessel, supported on points near at j, ‖W‖₂² ≤
ε²|I|, ε ≥ 0, t ≥ 1, f ≤ `Level.formMajorant`, and f² ≤ (π^kρ^{24k}t^{−s})²`Gauge.selfNormProduct`
if t > 1. Then `IsCutBessel.formConst`·κ_j∫ f d𝖬 ≤ ΘL^{10⁹(ϱ+1)⁴}ρ^{24k}t^{9.9·10⁶(ϱ+1)³−s}ε, with k
= rank X₀, κ_j = `Level.headDensity`, Θ = `Shape.bandConst`. -/
lemma formConst_mul_lintegral_le [Nonempty I] (hW : Place.IsBessel W 1)
  (hε : ∫⁻ y, ‖W y‖ₑ ^ 2 ∂besselQuotMeasure ≤ .ofReal ε ^ 2 * card I) (ε0 : 0 ≤ ε) {hL : ρ ≤
  L} (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) (hs : ∀ {y}, W y ≠ 0 →
  hF.complexLevel.IsNear j y) {f} (ht : 1 ≤ t) (hf : f ≤ hF.complexLevel.formMajorant j p q F W)
  (h : ∀ {x}, 1 < t → f x ^ 2 ≤ .ofReal ((π * ρ ^ 24) ^ 𝔰.k / t ^ s) ^ 2 *
  (hF.gauge hL).selfNormProduct j p q F W x) : ‖(hF.formConst : ℂ)‖ₑ * (hF.complexLevel.headDensity
  j p q * ∫⁻ x, f x ∂hF.complexLevel.groupMeasure) ≤ .ofReal (𝔰.bandConst * L ^ (10 ^ 9 * 𝔰.n ^ 4) *
  ρ ^ (24 * 𝔰.k) * t ^ (9900000 * 𝔰.n ^ 3) / t ^ s * ε) := by
  obtain ⟨⟨l, _, _⟩ : 2 ≤ L ∧ 1 ≤ ρ ∧ 1 ≤ L, c, _, ⟨_, _⟩, -, N, -⟩ := by bound [hF.ten_le],
    hF.isCut_complexLevel, one_le_two.trans two_le_pi, hF.haarRatio_spec
  let T i := t * L ^ (11 * 𝔰.n * i)
  have o i a b (h : a ≤ 11 * 𝔰.n * i * b := by lia) : L ^ a ≤ T i ^ b := by
    grw [h, pow_mul, ← one_mul (L ^ _), ht]
  have g i b := hL.trans (pow_one L ▸ o (.succ i) 1 (.succ b))
  grw [← mul_one (ENNReal.ofReal _), ← setLIntegral_univ, ← Set.iUnion_eq_univ_iff (f := fun i ↦
    (hF.gauge (g i (99 * 𝔰.ϱ + 98))).positionsOfSize).2 fun x ↦
    (pow_unbounded_of_one_lt _ (by linarith)).imp
    fun i e ↦ ⟨⟨⟩, fun _ _ ↦ (norm_apply_le_l2_opNorm ..).trans (e.le.trans ((o _ i _).trans_eq
    (pow_mul ..)))⟩, ← iUnion_disjointed, lintegral_iUnion_le, ← tsum_two_zpow_neg_add_one]
  simp [← ENNReal.tsum_mul_left, disjointed]; gcongr 1 with i; grw [lintegral_positions_le _ _ c hW
    hj hq (Θ := .ofReal ε * (hF.haarRatio * card I) ^ 2) ?_ sdiff_le (e := .ofReal
    ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) / T i ^ s)) fun x m ↦ ?_]
  have hGauge {L' : ℝ} (hρ' : ρ ≤ L') : (hF.gauge hρ').Λ = ENNReal.ofReal L' ^ 2 := rfl
  have := @toReal_ne_zero
  have hfloor (a : ℕ) : hF.complexLevel.floorModulus a = 1 := by simp [Level.floorModulus]
  have hHaarFinite : hF.haarRatio ≠ ∞ := hF.haarRatio_spec.1.2
  have hC : Place.c ℂ ≠ ∞ := by simp
  have hI : (↑(Fintype.card I) : ℝ≥0∞) ≠ ∞ := by simp
  simp only [hGauge, hfloor, Finset.prod_const_one, mul_one]
  refine (ENNReal.toReal_le_toReal ?_ ?_).1 ?_
  · refine ENNReal.mul_ne_top (eNorm_ne_top (x := (hF.formConst : ℂ))) ?_
    refine ENNReal.mul_ne_top ?_ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    refine ENNReal.mul_ne_top ?_ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (ENNReal.mul_ne_top hHaarFinite hI)))
    refine ENNReal.mul_ne_top ?_ (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    refine ENNReal.mul_ne_top ?_ (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hC)
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.zpow_ne_top (by norm_num) (by norm_num) _)
  · simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]
    simp (disch := positivity) [formConst, bandConst, volU]
    simp (disch := positivity) [T, field, mul_pow, ← pow_mul, abs_of_nonneg, ENNReal.zpow_sub,
      ENNReal.zpow_neg, hF.haarRatio_spec.1.1, hHaarFinite]
    have hHaarReal : hF.haarRatio.toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.2 ⟨hF.haarRatio_spec.1.1, hHaarFinite⟩
    have hCancel (u : ℝ) : hF.haarRatio.toReal * u / hF.haarRatio.toReal = u := by
      field_simp [hHaarReal]
    have hzpow : (((2 : ℝ≥0∞) ^ (-1 - (i : ℤ))).toReal) = ((2 : ℝ) ^ (i + 1))⁻¹ := by
      rw [show (-1 - (i : ℤ)) = -(↑(i + 1) : ℤ) by push_cast; ring,
        ENNReal.zpow_neg, zpow_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    rw [hzpow]
    simp only [mul_assoc, hCancel]
    let K : ℕ := 9900000 * 𝔰.n ^ 3
    let A : ℕ := 9999 * 𝔰.n + 2 * (1500000 * 𝔰.n ^ 3) + 11 * 𝔰.n * (i + 1) * K + 2
    let B : ℕ := 11 * 𝔰.n * i * s + 1000000000 * 𝔰.n ^ 4
    have hTE : (99 * 𝔰.ϱ + 98 + 1) * (2 * (50000 * 𝔰.n ^ 2)) = K := by
      simp only [K, Shape.n]
      ring
    have hLE : 11 * (𝔰.n * ((i + 1) * ((99 * 𝔰.ϱ + 98 + 1) * (2 * (50000 * 𝔰.n ^ 2))))) =
        11 * 𝔰.n * (i + 1) * K := by
      rw [hTE]
      ring
    have hPi : π ^ 𝔰.k * π ^ (2 * (Fintype.card 𝔰.κ * 𝔰.ϱ)) = π ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k) := by
      rw [← pow_add]
      congr 1
      simp only [Shape.k]
      ring
    have hE : A + (i + 1) ≤ B :=
      compact_shell_band_exponent 𝔰.n i s (by simp [Shape.n]) hF.mul_cube_lt_s
    have hPow : L ^ A ≤ L ^ B * ((2 : ℝ) ^ (i + 1))⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity)).2
      calc
        L ^ A * (2 : ℝ) ^ (i + 1) ≤ L ^ A * L ^ (i + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) l _) (by positivity)
        _ = L ^ (A + (i + 1)) := (pow_add ..).symm
        _ ≤ L ^ B := pow_le_pow_right₀ (by linarith) hE
    calc
      _ ≤ ε * π ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k) * t ^ K * L ^ A := by
        rw [hLE, hTE, ← hPi]
        grw [hL, Nat.sub_le (Fintype.card 𝔰.κ) 1]
        simp only [A, pow_add]
        ring_nf <;> exact le_rfl
      _ ≤ ε * π ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k) * t ^ K * (L ^ B * ((2 : ℝ) ^ (i + 1))⁻¹) :=
        mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = _ := by dsimp only [B, K]; rw [pow_add]; ring
  repeat grw [Level.pairingNorm, (ofReal_norm _).ge, norm_inner_le_norm]
  simp +contextual [mul_pow, lintegral_mul_const, N, hW.2, c.law, -upperMeasure, enorm_smul,
    ← ofReal_norm (wave _), hW.stronglyMeasurable.enorm.pow, c.stronglyMeasurable.enorm.pow]
  grw [hε, hF.lintegral_sq_cut_le]; ring_nf; rfl
  by_cases hi : i = 0 ∧ 1 < t
  · rcases hi with ⟨rfl, ht'⟩
    refine (h (x := x) ht').trans ?_
    have hR : 1 ≤ ρ ^ (9999 * 𝔰.n) := one_le_pow₀ (by linarith [hF.ten_le])
    have hnum : 0 ≤ (π * ρ ^ 24) ^ 𝔰.k := by positivity
    have hden : 0 ≤ t ^ s := by positivity
    have hcross : (π * ρ ^ 24) ^ 𝔰.k / t ^ s ≤
        (π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) / t ^ s :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right hnum hR) hden
    have he : ENNReal.ofReal ((π * ρ ^ 24) ^ 𝔰.k / t ^ s) ≤
        ENNReal.ofReal ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) / T 0 ^ s) := by
      apply ENNReal.ofReal_le_ofReal
      simpa [T] using hcross
    exact mul_le_mul_left (pow_le_pow_left' he 2) _
  let G := hF.gauge (L := ρ) le_rfl
  let V := G.Λ ^ (99 * 𝔰.n * (7 + 6)) * (G.Λ ^ (11 + 1)) ^ Fintype.card {i // i ≠ 𝔰.k₀}
  have hGaugeRho : G.Λ = ENNReal.ofReal ρ ^ 2 := rfl
  have hMass : hF.complexLevel.FloorMassLe j V 1 := by
    have hMass0 := G.floorMassLe_one ⟨j, by lia⟩
      (hasFibreBound_floorQuadric (Γ := G) (j := 7))
    intro y
    refine (hMass0 y).trans ?_
    dsimp only [V]
    gcongr
    exact G.volume_le 11
  have hV : 1 ≤ V := one_le_mul_of_one_le_of_one_le (one_le_pow₀ G.one_le_Lambda)
    (one_le_pow₀ (one_le_pow₀ G.one_le_Lambda))
  grw [hf x, formMajorant_sq_le _ c hW hj hp ⟨⟩ hMass (σ :=
    volume (Metric.ball (0 : ℂ) (T i)⁻¹)) hV hs fun z _ a b d ↦ ?_, hF.volumeExponent_eq]
  gcongr
  simp (disch := positivity) [V, hGaugeRho, ← toReal_le_toReal]
  ring_nf
  have hTp : 0 < T i := mul_pos (lt_of_lt_of_le zero_lt_one ht) (pow_pos (by linarith) _)
  have hπcast : ENNReal.ofReal π = (NNReal.pi : ℝ≥0∞) := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hπ1 : 1 ≤ ENNReal.ofReal π := by
    simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ π from ‹1 ≤ π›)
  have hρ1 : 1 ≤ ENNReal.ofReal ρ := by
    simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ ρ from ‹1 ≤ ρ›)
  have hk : Fintype.card 𝔰.κ - 1 ≤ 𝔰.k := Nat.sub_le _ _
  have hπe : s ≤ 𝔰.k * 2 := by rw [hF.k_eq]; omega
  have hρe : 5148 + 𝔰.ϱ * 5148 + (Fintype.card 𝔰.κ - 1) * 48 ≤
      9999 * 2 + (𝔰.ϱ * 9999) * 2 + (𝔰.k * 24) * 2 := by
    change 𝔰.k - 1 ≤ 𝔰.k at hk
    change 5148 + 𝔰.ϱ * 5148 + (𝔰.k - 1) * 48 ≤
      9999 * 2 + (𝔰.ϱ * 9999) * 2 + (𝔰.k * 24) * 2
    omega
  calc
    _ = (ENNReal.ofReal (T i))⁻¹ ^ (s * 2) *
        (ENNReal.ofReal π ^ s *
          ENNReal.ofReal ρ ^ (5148 + 𝔰.ϱ * 5148 + (Fintype.card 𝔰.κ - 1) * 48)) := by
      rw [hπcast]
      simp only [pow_add, mul_assoc]
    _ ≤ (ENNReal.ofReal (T i))⁻¹ ^ (s * 2) *
        (ENNReal.ofReal π ^ (𝔰.k * 2) *
          ENNReal.ofReal ρ ^ (9999 * 2 + (𝔰.ϱ * 9999) * 2 + (𝔰.k * 24) * 2)) :=
      mul_le_mul_right (mul_le_mul' (pow_le_pow_right' hπ1 hπe) (pow_le_pow_right' hρ1 hρe)) _
    _ = _ := by
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos hTp,
        mul_pow, ← pow_mul, pow_add]
      rw [mul_comm _ ((ENNReal.ofReal (T i))⁻¹ ^ (s * 2))]
      simp only [mul_assoc]
  cases i; simp_all [T, ht.antisymm', ← NNReal.coe_lt_one, not_lt_of_ge]
  contrapose m
  simpa using fun _ ↦ ⟨_, le_rfl, ⟨⟩, by simpa [RealPlaceSizes.gauge, HasMatSize] using!
    ((hF.gauge (g _ 0)).hasMatSize_sub_one_of_floorValues _ hj hp hq (by
    simpa [RealPlaceSizes.gauge] using fun _ _ ↦
      (o _ _ 1).trans') ((c.2 (by aesop)).imp fun u ⟨h, j⟩ ↦ ⟨h, (c.2 (by aesop)).imp fun v ⟨k, l⟩ ↦
    ⟨k, j, l, by simpa using (hasMatSize_box _ l).sub (hasMatSize_box _ j)⟩⟩)
    b d fun a h ↦ (Set.not_subset.1 (m ⟨a, h, measure_mono ·⟩)).elim fun c ⟨d, r⟩ ↦ ⟨.mk0 c
    (r <| by simp [·]; bound), d, by simp [RealPlaceSizes.gauge] at r ⊢; grw [← r, inv_inv]⟩)⟩

/-- If F satisfies `IsCutBessel`, j ≤ ϱ and p, q are sequences in ℂ^×, the majorant 𝓘_j⁺
(`Level.formMajorant`, both functions equal to F) has finite integral over G₁ for the measure 𝖬
of the level. -/
lemma lintegral_formMajorant_ne_top [Nonempty I] : ∫⁻ x, hF.complexLevel.formMajorant j p q F F x
  ∂hF.complexLevel.groupMeasure ≠ ∞ := (hF.exists_gauge_isHead j p q 0).elim fun _ ⟨_, a, b, _⟩ z ↦
  (z ▸ hF.formConst_mul_lintegral_le hj hF.isCut_complexLevel.1 (by simp [hF.lintegral_sq_cut_le])
  zero_le_one a b hF.isCut_complexLevel.isNear_of_ne_zero le_rfl le_rfl (by simp)).not_gt
  (by simp [headDensity, formConst, prod_eq_zero_iff, toReal_ne_zero, ne_of_gt, haarRatio_spec])

/-- For a cut F, j ≤ ϱ, |ω| ≤ 1: if `Level.formModulus`² ≤ (π/|y|)^{2(k−1)}·`Gauge.selfNormProduct`
at all positions in every gauge with head p, then |`IsCutBessel.formConst`·𝓘_j(p, q; ω)| ≤ Θ
b^{2000n⁹} ℓ_{k−n⁷}(1/|y|) 𝗁(p)𝗁(q), with ℓ = `dampedPower`, 𝗁 = `headWeight` n⁶ j, n = ϱ+1. -/
lemma norm_floorForm_le [Nonempty I]
    (y : ℂˣ) {ω} (hω : ∀ x, ‖ω x‖ ≤ 1) (h : ∀ Γ : Gauge hF.complexLevel,
  Γ.IsHead j p → ∀ {x}, hF.complexLevel.formModulus j p q F x ω ^ 2 ≤
  (complexPlace.c / complexPlace.md y) ^ card {i // i ≠ 𝔰.k₀} * Γ.selfNormProduct j p q F F x) :
  ‖hF.formConst * hF.complexLevel.floorForm j p q F ω‖ ≤ 𝔰.bandConst * b ^ (2000 * 𝔰.n ^ 9) *
  dampedPower (𝔰.k - 𝔰.n ^ 7) ‖y.1‖⁻¹ * (headWeight (𝔰.n ^ 6) j p * headWeight (𝔰.n ^ 6) j q) := by
  obtain ⟨⟨_, _, hp, hq, Z⟩, c, _, _, _, ⟨_, N⟩, K, k⟩ := hF.exists_gauge_isHead j p q (𝔰.n ^ 6),
    hF.isCut_complexLevel, hF.ten_le, y.norm_pos, hF.two_le_b,
    exists_add_of_le hF.ten_pow_le_varrho, exists_add_of_le hF.pow_seven_le_k
  grw [← ofReal_le_ofReal_iff, ofReal_norm, enorm_mul, enorm_floorForm_le]
  obtain z | Z := not_or_of_imp (Z (ρ ^ (9 * 𝔰.n)) (by bound))
  have := (formMajorant_sq_le _ c c.1 hj hp (x := ·) ⟨⟩ (σ := 0) (by tauto) le_top
    c.isNear_of_ne_zero fun _ _ _ u v ↦ z.elim fun l m ↦ ⟨minors_mem_ofSize hF.gauge.hasMatSize_box
    hj u (c.isNear_of_ne_zero (by aesop)).choose_spec l m, minors_mem_ofSize hF.gauge.hasMatSize_box
    hj v (c.isNear_of_ne_zero (by aesop)).choose_spec l m⟩)
  simp_all [hF.volumeExponent_eq, hF.mul_cube_lt_s.ne_zero,
    (c.formModulus_le_formMajorant _).antisymm]
  let t := 1 ⊔ ρ ^ 24 * ‖y.1‖
  grw [hF.formConst_mul_lintegral_le hj c.1 (by simp [hF.lintegral_sq_cut_le]) zero_le_one hp hq
    c.isNear_of_ne_zero le_sup_left (fun _ ↦ c.formModulus_le_formMajorant hω) fun m ↦ ?_,
    (?_ : _ * _ ≤ 𝔰.n ^ 6), Z, ← (?_ : 9900000 * 𝔰.n ^ 3 + (K + 6) ≤ s), hj, dampedPower, k,
    ← (by simp [field, t] : ρ ^ 24 / t ≤ _⁻¹), ← (by simp [field, t]; bound : t⁻¹ ≤ 1 ⊓ _)]
  gcongr 1; simp [field, pow_add, div_pow, hF.rho_eq]; ring_nf
  simp [mul_assoc, ← pow_add]; gcongr
  any_goals first | clear Z; delta headWeight dampedPower bandConst volU; positivity
                  | rw [hF.k_eq, Shape.n, N] at *; lia | bound
  grw [h _ hp, hF.volumeExponent_eq.ge.trans tsub_le_self, max_eq_right (by grind)]
  gcongr 1
  simp (disch := finiteness) [← ofReal_norm, ← toReal_le_toReal, div_pow, field]
  ring_nf; repeat bound [two_le_pi]

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
