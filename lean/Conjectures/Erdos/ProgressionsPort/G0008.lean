import Conjectures.Erdos.ProgressionsPort.G0000
import Conjectures.Erdos.ProgressionsPort.G0001
import Conjectures.Erdos.ProgressionsPort.G0002
import Conjectures.Erdos.ProgressionsPort.G0003

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.RealPolynomialMassBox
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped NNReal

theorem abs_aeval_sub_aeval_mass_box_bound {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ)
    (v w : σ → ℝ) {B δ : ℝ} {s : ℕ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hv : ∀ i, |v i| ≤ B) (hw : ∀ i, |w i| ≤ B) (hvw : ∀ i, |v i - w i| ≤ δ)
    (hdegree : P.totalDegree ≤ s) :
    |aeval v P - aeval w P| ≤
      realPolynomialMass P * Fintype.card σ * s * B ^ (s * (Fintype.card σ + 1)) * δ := by
  classical
  have hmonomial (m : σ →₀ ℕ) (hm : m ∈ P.support) :
      |(∏ i, v i ^ m i) - ∏ i, w i ^ m i| ≤
        Fintype.card σ * (δ * s * B ^ s) * (B ^ s) ^ Fintype.card σ := by
    have hmdeg (i : σ) : m i ≤ s :=
      (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hdegree)
    have hpow (u : σ → ℝ) (hu : ∀ i, |u i| ≤ B) (i : σ) : |u i ^ m i| ≤ B ^ s := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hu i) _).trans (pow_le_pow_right₀ hB (hmdeg i))
    simpa only [Finset.card_univ] using
      abs_finset_prod_sub_prod_le Finset.univ (fun i => v i ^ m i) (fun i => w i ^ m i)
        (one_le_pow₀ hB) (by positivity)
        (fun i _ => hpow v hv i) (fun i _ => hpow w hw i)
        (fun i _ => abs_pow_sub_pow_box_bound hB hδ (hv i) (hw i) (hvw i) (hmdeg i))
  change |P.eval₂ (RingHom.id ℝ) v - P.eval₂ (RingHom.id ℝ) w| ≤ _
  rw [eval₂_eq', eval₂_eq', ← Finset.sum_sub_distrib]
  simp only [RingHom.id_apply]
  calc
    _ ≤ ∑ m ∈ P.support, |P.coeff m * ∏ i, v i ^ m i - P.coeff m * ∏ i, w i ^ m i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ P.support, |P.coeff m| *
        (Fintype.card σ * (δ * s * B ^ s) * (B ^ s) ^ Fintype.card σ) := by
      apply Finset.sum_le_sum
      intro m hm
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hmonomial m hm) (abs_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      simp only [realPolynomialMass, Nat.mul_add, Nat.mul_one, pow_add, pow_mul]
      ring

theorem lipschitzOn_realPolynomial_mass_box {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ)
    (C B : ℝ≥0) {s : ℕ} (hB : 1 ≤ B) (hC : realPolynomialMass P ≤ C)
    (hdegree : P.totalDegree ≤ s) :
    LipschitzOnWith (C * Fintype.card σ * s * B ^ (s * (Fintype.card σ + 1)))
      (fun v : σ → ℝ => aeval v P) {v | ∀ i, |v i| ≤ B} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  rw [Real.dist_eq]
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hdiff (i : σ) : |v i - w i| ≤ dist v w := by
    simpa only [Real.dist_eq] using dist_le_pi_dist v w i
  have h := abs_aeval_sub_aeval_mass_box_bound P v w hBr dist_nonneg hv hw hdiff hdegree
  apply h.trans
  simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (pow_nonneg B.coe_nonneg _)) dist_nonneg

theorem lipschitzOn_realPolynomialVector_mass_box {σ τ : Type*} [Fintype σ] [Fintype τ]
    (P : τ → MvPolynomial σ ℝ) (C B : ℝ≥0) {s : ℕ} (hB : 1 ≤ B)
    (hC : ∀ j, realPolynomialMass (P j) ≤ C) (hdegree : ∀ j, (P j).totalDegree ≤ s) :
    LipschitzOnWith (C * Fintype.card σ * s * B ^ (s * (Fintype.card σ + 1)))
      (fun v : σ → ℝ => fun j => aeval v (P j)) {v | ∀ i, |v i| ≤ B} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  apply (dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)).mpr
  intro j
  exact (lipschitzOn_realPolynomial_mass_box (P j) C B hB (hC j) (hdegree j)).dist_le_mul v hv w hw

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RiemannianLocalCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal NNReal Bundle Topology

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, ENorm (TangentSpace I x)]

theorem coordinate_edist_le_mul_pathELength {f : M → F} {C : ℝ≥0}
    (hf : ContMDiff I 𝓘(ℝ, F) 1 f) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ)
    {a b : ℝ} (hab : a ≤ b)
    (hbound : ∀ t ∈ Icc a b, ∀ v : TangentSpace I (γ t),
      ‖tangentModelVector (mfderiv I 𝓘(ℝ, F) f (γ t) v)‖ₑ ≤ C * ‖v‖ₑ) :
    edist (f (γ a)) (f (γ b)) ≤ C * pathELength I γ a b := by
  have hsmooth : ContDiff ℝ 1 (f ∘ γ) := (hf.comp hγ).contDiff
  calc
    _ = ‖(f ∘ γ) b - (f ∘ γ) a‖ₑ := by rw [edist_comm, edist_eq_enorm_sub]; rfl
    _ ≤ ∫⁻ t in Icc a b, ‖deriv (f ∘ γ) t‖ₑ :=
      enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hsmooth.contDiffOn hab
    _ ≤ ∫⁻ t in Icc a b, C * ‖mfderiv 𝓘(ℝ) I γ t 1‖ₑ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      have hchain := mfderiv_comp_apply t (hf.mdifferentiableAt one_ne_zero)
        (hγ.mdifferentiableAt one_ne_zero) 1
      rw [mfderiv_eq_fderiv] at hchain
      change deriv (f ∘ γ) t = tangentModelVector
        (mfderiv I 𝓘(ℝ, F) f (γ t) (mfderiv 𝓘(ℝ) I γ t 1)) at hchain
      rw [hchain]
      exact hbound t ht _
    _ = C * pathELength I γ a b := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, pathELength_eq_lintegral_mfderiv_Icc]

theorem coordinate_path_stays_in_closedBall {f : M → F} {C r : ℝ≥0}
    (hf : ContMDiff I 𝓘(ℝ, F) 1 f) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ)
    (hbound : ∀ x, f x ∈ Metric.closedBall (f (γ 0)) r → ∀ v : TangentSpace I x,
      ‖tangentModelVector (mfderiv I 𝓘(ℝ, F) f x v)‖ₑ ≤ C * ‖v‖ₑ)
    (hshort : (C : ℝ≥0∞) * pathELength I γ 0 1 < r) :
    ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) ∈ Metric.closedBall (f (γ 0)) r := by
  let A := {t : ℝ | f (γ t) ∈ Metric.closedBall (f (γ 0)) r}
  have hA : IsClosed (A ∩ Icc 0 1) :=
    ((Metric.isClosed_closedBall).preimage (hf.continuous.comp hγ.continuous)).inter isClosed_Icc
  have hzero : (0 : ℝ) ∈ A := Metric.mem_closedBall_self r.coe_nonneg
  apply hA.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hzero
  intro t ht hAt
  have hvariation := coordinate_edist_le_mul_pathELength hf hγ ht.1
    (fun u hu => hbound (γ u) (hAt hu))
  have hlength : (C : ℝ≥0∞) * pathELength I γ 0 t ≤ C * pathELength I γ 0 1 := by
    gcongr
    exact ht.2.le
  have hlt : edist (f (γ 0)) (f (γ t)) < r := hvariation.trans_lt
    (hlength.trans_lt hshort)
  have hball : f (γ t) ∈ Metric.ball (f (γ 0)) r := by
    rw [← Metric.eball_coe, Metric.mem_eball, edist_comm]
    exact hlt
  have hnhds : {u | f (γ u) ∈ Metric.ball (f (γ 0)) r} ∈ 𝓝 t :=
    (Metric.isOpen_ball.preimage (hf.continuous.comp hγ.continuous)).mem_nhds hball
  exact Filter.mem_of_superset (nhdsWithin_le_nhds hnhds)
    (fun u hu => Metric.ball_subset_closedBall hu)

theorem coordinate_edist_le_of_short_path {f : M → F} {C r : ℝ≥0}
    (hf : ContMDiff I 𝓘(ℝ, F) 1 f) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ)
    (hbound : ∀ x, f x ∈ Metric.closedBall (f (γ 0)) r → ∀ v : TangentSpace I x,
      ‖tangentModelVector (mfderiv I 𝓘(ℝ, F) f x v)‖ₑ ≤ C * ‖v‖ₑ)
    (hshort : (C : ℝ≥0∞) * pathELength I γ 0 1 < r) :
    edist (f (γ 0)) (f (γ 1)) ≤ C * pathELength I γ 0 1 :=
  coordinate_edist_le_mul_pathELength hf hγ zero_le_one
    (fun t ht => hbound (γ t) (coordinate_path_stays_in_closedBall hf hγ hbound hshort t ht))

end Erdos3

end

section

namespace Erdos3

open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal NNReal Bundle Topology

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, ENorm (TangentSpace I x)] [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]

theorem coordinate_edist_le_of_riemannianEDist_lt {f : M → F} {C r : ℝ≥0}
    (hC : 0 < C) (hf : ContMDiff I 𝓘(ℝ, F) 1 f) (x y : M)
    (hbound : ∀ z, f z ∈ Metric.closedBall (f x) r → ∀ v : TangentSpace I z,
      ‖tangentModelVector (mfderiv I 𝓘(ℝ, F) f z v)‖ₑ ≤ C * ‖v‖ₑ)
    (hnear : (C : ℝ≥0∞) * riemannianEDist I x y < r) :
    edist (f x) (f y) ≤ C * riemannianEDist I x y := by
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have hCt : (C : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  apply le_of_forall_gt
  intro q hq
  have hmin : (C : ℝ≥0∞) * riemannianEDist I x y < min q r := lt_min hq hnear
  have hinput : riemannianEDist I x y < min q r / C := by
    apply (ENNReal.lt_div_iff_mul_lt (.inl hC0) (.inl hCt)).mpr
    simpa only [mul_comm] using hmin
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hinput zero_lt_one
  have hmul : (C : ℝ≥0∞) * pathELength I γ 0 1 < min q r := by
    simpa only [mul_comm] using
      (ENNReal.lt_div_iff_mul_lt (.inl hC0) (.inl hCt)).mp hlen
  have hb : ∀ z, f z ∈ Metric.closedBall (f (γ 0)) r → ∀ v : TangentSpace I z,
      ‖tangentModelVector (mfderiv I 𝓘(ℝ, F) f z v)‖ₑ ≤ C * ‖v‖ₑ := by
    simpa only [hγ0] using hbound
  have hv := coordinate_edist_le_of_short_path hf hγ hb (hmul.trans_le (min_le_right q r))
  rw [hγ0, hγ1] at hv
  exact hv.trans_lt (hmul.trans_le (min_le_left q r))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AmbientImageExtension
noncomputable section
namespace OAI

section

namespace Erdos3

open Set

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]
  [IsTopologicalGroup G]

theorem rightCosetMetricSpace_image_ball (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G))
    (g : G) (r : ℝ) :
    letI := rightCosetMetricSpace Γ hΓ
    (QuotientGroup.mk : G → G ⧸ Γ) '' Metric.ball g r =
      Metric.ball (QuotientGroup.mk g) r := by
  let := rightCosetMetricSpace Γ hΓ
  have h := quotientRightEDist_image_eball Γ g (ENNReal.ofReal r)
  change (QuotientGroup.mk : G → G ⧸ Γ) '' Metric.eball g (ENNReal.ofReal r) =
    {y | edist (QuotientGroup.mk g : G ⧸ Γ) y < ENNReal.ofReal r} at h
  have h' : (QuotientGroup.mk : G → G ⧸ Γ) '' Metric.eball g (ENNReal.ofReal r) =
      Metric.eball (QuotientGroup.mk g) (ENNReal.ofReal r) := h.trans (by
    ext y
    simp only [mem_ofPred_eq, Metric.mem_eball, edist_comm])
  simpa only [Metric.eball_ofReal] using h'

theorem rightCosetMetricSpace_exists_lift (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G))
    (g : G) (r : ℝ) :
    letI := rightCosetMetricSpace Γ hΓ
    ∀ x : G ⧸ Γ, dist x (QuotientGroup.mk g) < r →
      ∃ h : G, dist h g < r ∧ (QuotientGroup.mk h : G ⧸ Γ) = x := by
  let := rightCosetMetricSpace Γ hΓ
  intro x hx
  have hx' : x ∈ Metric.ball (QuotientGroup.mk g : G ⧸ Γ) r := hx
  rw [← rightCosetMetricSpace_image_ball Γ hΓ g r] at hx'
  exact hx'

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {H G E : Type*} [Group H] [Group G] [MetricSpace H] [MetricSpace G]
  [IsIsometricSMul Hᵐᵒᵖ H] [IsIsometricSMul Gᵐᵒᵖ G] [IsTopologicalGroup G]
  [NormedAddCommGroup E]

theorem cosetImage_local_lifts (φ : H →* G) (Λ : Subgroup G)
    (hΛ : IsClosed (Λ : Set G)) (S : Set G) (K δ ε : ℝ≥0)
    (hrep : ∀ y : CosetImage φ Λ, ∃ x : H, projectToCosetImage φ Λ x = y ∧ φ x ∈ S)
    (hgap : ∀ a ∈ S, ∀ b ∈ S, ∀ γ ∈ Λ, dist a (b * γ) < ε → γ ∈ φ.range)
    (hlift : ∀ g ∈ φ.range, dist 1 g < δ → ∃ h : H, φ h = g ∧ dist 1 h ≤ K * dist 1 g) :
    letI := rightCosetMetricSpace Λ hΛ
    ∀ y z : CosetImage φ Λ, dist y z < min δ ε / 2 →
      ∃ x x' : H, projectToCosetImage φ Λ x = y ∧ projectToCosetImage φ Λ x' = z ∧
        dist x x' ≤ (2 * K) * dist y z := by
  let := rightCosetMetricSpace Λ hΛ
  intro y z hyz
  obtain ⟨x, hx, hxS⟩ := hrep y
  obtain ⟨w, hw, hwS⟩ := hrep z
  by_cases heq : y = z
  · refine ⟨x, x, hx, hx.trans heq, ?_⟩
    simp only [heq, dist_self, mul_zero, le_refl]
  have hd : 0 < dist y z := dist_pos.mpr heq
  have hqx : (QuotientGroup.mk (φ x) : G ⧸ Λ) = y.val := congrArg Subtype.val hx
  have hqw : (QuotientGroup.mk (φ w) : G ⧸ Λ) = z.val := congrArg Subtype.val hw
  obtain ⟨b, hb, hbq⟩ := rightCosetMetricSpace_exists_lift Λ hΛ (φ x) (2 * dist y z) z.val (by
    rw [hqx, dist_comm]
    change dist y z < 2 * dist y z
    linarith)
  let γ := (φ w)⁻¹ * b
  have hγ : γ ∈ Λ := QuotientGroup.eq.mp (hqw.trans hbq.symm)
  have hprod : φ w * γ = b := by simp only [γ, mul_inv_cancel_left]
  have hγrange : γ ∈ φ.range := by
    apply hgap (φ x) hxS (φ w) hwS γ hγ
    rw [hprod, dist_comm]
    have hmin : (min δ ε : ℝ≥0) ≤ ε := min_le_right _ _
    have hminr : ((min δ ε : ℝ≥0) : ℝ) ≤ ε := hmin
    linarith
  have hbrange : b ∈ φ.range := by
    rw [← hprod]
    exact φ.range.mul_mem ⟨w, rfl⟩ hγrange
  let g := b * (φ x)⁻¹
  have hgrange : g ∈ φ.range := φ.range.mul_mem hbrange (φ.range.inv_mem ⟨x, rfl⟩)
  have hgdist : dist 1 g = dist b (φ x) := by
    simpa only [g, mul_inv_cancel, dist_comm] using dist_mul_right (φ x) b (φ x)⁻¹
  have hgnear : dist 1 g < δ := by
    rw [hgdist]
    have hmin : (min δ ε : ℝ≥0) ≤ δ := min_le_left _ _
    have hminr : ((min δ ε : ℝ≥0) : ℝ) ≤ δ := hmin
    linarith
  obtain ⟨u, hu, hudist⟩ := hlift g hgrange hgnear
  refine ⟨x, u * x, hx, ?_, ?_⟩
  · apply Subtype.ext
    change (QuotientGroup.mk (φ (u * x)) : G ⧸ Λ) = z.val
    rw [map_mul, hu]
    simpa only [g, inv_mul_cancel_right] using hbq
  · have hdist : dist x (u * x) = dist 1 u := by
      simpa only [one_mul] using dist_mul_right (1 : H) u x
    rw [hdist]
    calc
      dist 1 u ≤ (K : ℝ) * dist 1 g := hudist
      _ ≤ K * (2 * dist y z) := mul_le_mul_of_nonneg_left (by rw [hgdist]; exact hb.le) K.coe_nonneg
      _ = (2 * K) * dist y z := by ring

theorem exists_lipschitz_cosetImage_reconstruction (φ : H →* G)
    (Γ : Subgroup H) (Λ : Subgroup G) (hΛ : IsClosed (Λ : Set G))
    (hcover : Λ ⊓ φ.range ≤ Γ.map φ) (f : H → E)
    (hker : ∀ k ∈ φ.ker, ∀ x, f (k * x) = f x)
    (hΓ : ∀ γ ∈ Γ, ∀ x, f (x * γ) = f x)
    (S : Set G) (L K B δ ε : ℝ≥0) (hδ : 0 < δ) (hε : 0 < ε)
    (hf : LipschitzWith L f) (hbound : ∀ x, ‖f x‖ ≤ B)
    (hrep : ∀ y : CosetImage φ Λ, ∃ x : H, projectToCosetImage φ Λ x = y ∧ φ x ∈ S)
    (hgap : ∀ a ∈ S, ∀ b ∈ S, ∀ γ ∈ Λ, dist a (b * γ) < ε → γ ∈ φ.range)
    (hlift : ∀ g ∈ φ.range, dist 1 g < δ → ∃ h : H, φ h = g ∧ dist 1 h ≤ K * dist 1 g) :
    letI := rightCosetMetricSpace Λ hΛ
    ∃ F : CosetImage φ Λ → E,
      (∀ x, F (projectToCosetImage φ Λ x) = f x) ∧
      LipschitzWith (max (L * (2 * K)) (2 * B / (min δ ε / 2))) F ∧ ∀ y, ‖F y‖ ≤ B := by
  let := rightCosetMetricSpace Λ hΛ
  obtain ⟨F, hF, _⟩ := exists_unique_cosetImage_reconstruction φ Γ Λ hcover f hker hΓ
  have hπ := projectToCosetImage_surjective φ Λ
  refine ⟨F, hF, ?_, reconstruction_norm_le _ hπ f F hF hbound⟩
  apply lipschitz_reconstruction_of_local_lifts (projectToCosetImage φ Λ) hπ f F hF
    L (2 * K) B (min δ ε / 2) (by positivity) hf hbound
  exact cosetImage_local_lifts φ Λ hΛ S K δ ε hrep hgap hlift

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {H G E : Type*} [Group H] [Group G] [MetricSpace H] [MetricSpace G]
  [IsIsometricSMul Hᵐᵒᵖ H] [IsIsometricSMul Gᵐᵒᵖ G]
  [IsTopologicalGroup H] [IsTopologicalGroup G] [NormedAddCommGroup E]

omit [IsTopologicalGroup H] in

theorem quotient_local_lifts_of_identity_lifts (φ : H →* G)
    (hφ : Function.Surjective φ) (Λ : Subgroup G) (hΛ : IsClosed (Λ : Set G))
    (K δ : ℝ≥0) (_hδ : 0 < δ)
    (hlift : ∀ g : G, dist 1 g < δ → ∃ h : H, φ h = g ∧ dist 1 h ≤ K * dist 1 g) :
    letI := rightCosetMetricSpace Λ hΛ
    ∀ y z : G ⧸ Λ, dist y z < δ / 2 →
      ∃ x x' : H, (QuotientGroup.mk (φ x) : G ⧸ Λ) = y ∧
        (QuotientGroup.mk (φ x') : G ⧸ Λ) = z ∧ dist x x' ≤ (2 * K) * dist y z := by
  let := rightCosetMetricSpace Λ hΛ
  intro y z hyz
  have hπ : Function.Surjective (fun x : H => (QuotientGroup.mk (φ x) : G ⧸ Λ)) :=
    QuotientGroup.mk_surjective.comp hφ
  obtain ⟨x, hx⟩ := hπ y
  change (QuotientGroup.mk (φ x) : G ⧸ Λ) = y at hx
  by_cases heq : y = z
  · refine ⟨x, x, hx, hx.trans heq, ?_⟩
    simp only [dist_self, heq, mul_zero, le_refl]
  have hd : 0 < dist y z := dist_pos.mpr heq
  obtain ⟨b, hb, hbq⟩ := rightCosetMetricSpace_exists_lift Λ hΛ (φ x) (2 * dist y z) z (by
    rw [hx, dist_comm]
    linarith)
  let g := b * (φ x)⁻¹
  have hgdist : dist 1 g = dist b (φ x) := by
    simpa only [g, mul_inv_cancel, dist_comm] using
      (dist_mul_right (φ x) b (φ x)⁻¹)
  have hgnear : dist 1 g < δ := by rw [hgdist]; linarith
  obtain ⟨u, hu, hudist⟩ := hlift g hgnear
  refine ⟨x, u * x, hx, ?_, ?_⟩
  · rw [map_mul, hu]
    simpa only [g, inv_mul_cancel_right] using hbq
  · have hdist : dist x (u * x) = dist 1 u := by
      simpa only [one_mul] using dist_mul_right (1 : H) u x
    rw [hdist]
    calc
      dist 1 u ≤ (K : ℝ) * dist 1 g := hudist
      _ ≤ K * (2 * dist y z) := mul_le_mul_of_nonneg_left (by rw [hgdist]; exact hb.le) K.coe_nonneg
      _ = (2 * K) * dist y z := by ring

theorem exists_lipschitz_observable_reconstruction (φ : H →* G)
    (hφ : Function.Surjective φ) (Γ : Subgroup H) (Λ : Subgroup G)
    (hΓ : IsClosed (Γ : Set H)) (hΛ : IsClosed (Λ : Set G))
    (hcover : Λ ≤ Γ.map φ) (f : H ⧸ Γ → E)
    (hker : ∀ k ∈ φ.ker, ∀ x, f (QuotientGroup.mk (k * x)) = f (QuotientGroup.mk x))
    (L K B δ : ℝ≥0) (hδ : 0 < δ)
    (hf : letI := rightCosetMetricSpace Γ hΓ; LipschitzWith L f)
    (hbound : ∀ x, ‖f x‖ ≤ B)
    (hlift : ∀ g : G, dist 1 g < δ → ∃ h : H, φ h = g ∧ dist 1 h ≤ K * dist 1 g) :
    letI := rightCosetMetricSpace Λ hΛ
    ∃ F : G ⧸ Λ → E,
      (∀ x, F (QuotientGroup.mk (φ x)) = f (QuotientGroup.mk x)) ∧
      LipschitzWith (max (L * (2 * K)) (2 * B / (δ / 2))) F ∧ ∀ y, ‖F y‖ ≤ B := by
  let := rightCosetMetricSpace Γ hΓ
  let := rightCosetMetricSpace Λ hΛ
  obtain ⟨F, hF, _⟩ := exists_unique_observable_reconstruction φ hφ Γ Λ hcover f hker
  let π : H → G ⧸ Λ := fun x => QuotientGroup.mk (φ x)
  have hπ : Function.Surjective π := QuotientGroup.mk_surjective.comp hφ
  have hf' : LipschitzWith L (fun x : H => f (QuotientGroup.mk x)) := by
    simpa only [mul_one, Function.comp_def] using hf.comp (rightCosetMetricSpace_lipschitz_mk Γ hΓ)
  refine ⟨F, hF, ?_, reconstruction_norm_le π hπ _ F hF (fun x => hbound _)⟩
  apply lipschitz_reconstruction_of_local_lifts π hπ _ F hF L (2 * K) B (δ / 2)
    (by positivity) hf' (fun x => hbound _)
  exact quotient_local_lifts_of_identity_lifts φ hφ Λ hΛ K δ hδ hlift

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {H G : Type*} [Group H] [Group G] [MetricSpace H] [MetricSpace G]
  [IsIsometricSMul Hᵐᵒᵖ H] [IsIsometricSMul Gᵐᵒᵖ G] [IsTopologicalGroup G]

theorem exists_ambient_image_reconstruction (φ : H →* G)
    (Γ : Subgroup H) (Λ : Subgroup G) (hΛ : IsClosed (Λ : Set G))
    (hcover : Λ ⊓ φ.range ≤ Γ.map φ) (f : H → ℂ)
    (hker : ∀ k ∈ φ.ker, ∀ x, f (k * x) = f x)
    (hΓ : ∀ γ ∈ Γ, ∀ x, f (x * γ) = f x)
    (S : Set G) (L K B δ ε : ℝ≥0) (hδ : 0 < δ) (hε : 0 < ε)
    (hf : LipschitzWith L f) (hbound : ∀ x, ‖f x‖ ≤ B)
    (hrep : ∀ y : CosetImage φ Λ, ∃ x : H, projectToCosetImage φ Λ x = y ∧ φ x ∈ S)
    (hgap : ∀ a ∈ S, ∀ b ∈ S, ∀ γ ∈ Λ, dist a (b * γ) < ε → γ ∈ φ.range)
    (hlift : ∀ g ∈ φ.range, dist 1 g < δ → ∃ h : H, φ h = g ∧ dist 1 h ≤ K * dist 1 g) :
    letI := rightCosetMetricSpace Λ hΛ
    ∃ F : G ⧸ Λ → ℂ,
      (∀ x, F (QuotientGroup.mk (φ x)) = f x) ∧
      LipschitzWith (2 * max (L * (2 * K)) (2 * B / (min δ ε / 2))) F ∧
      ∀ y, ‖F y‖ ≤ 2 * B := by
  let := rightCosetMetricSpace Λ hΛ
  obtain ⟨F, hF, hLip, hb⟩ := exists_lipschitz_cosetImage_reconstruction φ Γ Λ hΛ hcover
    f hker hΓ S L K B δ ε hδ hε hf hbound hrep hgap hlift
  obtain ⟨u, hu, heq, hub⟩ := exists_complex_extension_from_subset (CosetImage φ Λ) F
    (max (L * (2 * K)) (2 * B / (min δ ε / 2))) B hLip hb
  exact ⟨u, fun x => (heq (projectToCosetImage φ Λ x)).trans (hF x), hu, hub⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.QuantitativeMetricPartition
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

theorem metric_cover_of_box_grid (f : (ι → ℝ) → X) {K : ℝ≥0} {B : ℝ} (hB : 0 < B)
    (hLip : LipschitzOnWith K f {v | ∀ i, |v i| ≤ B})
    (hcover : ∀ x, ∃ v, (∀ i, |v i| ≤ B) ∧ f v = x) (N : ℕ) (hN : 0 < N) :
    ∀ x, ∃ k : ι → Fin (N + 1),
      dist x (f (uniformBoxGrid B N k)) ≤ K * (2 * B / N) := by
  intro x
  obtain ⟨v, hv, rfl⟩ := hcover x
  obtain ⟨k, hk⟩ := exists_uniformBoxGrid_approx hB hN v hv
  refine ⟨k, ?_⟩
  exact (hLip.dist_le_mul v hv _ (uniformBoxGrid_mem hB.le hN k)).trans
    (mul_le_mul_of_nonneg_left hk K.coe_nonneg)

noncomputable def boxCoverMeshCount (B : ℝ) (K : ℝ≥0) (ε : ℝ) : ℕ :=
  ⌈2 * B * K / ε⌉₊ + 1

theorem boxCoverMeshCount_pos (B : ℝ) (K : ℝ≥0) (ε : ℝ) : 0 < boxCoverMeshCount B K ε := by
  unfold boxCoverMeshCount
  omega

theorem boxCoverMeshCount_error {B ε : ℝ} (K : ℝ≥0) (hε : 0 < ε) :
    K * (2 * B / boxCoverMeshCount B K ε) ≤ ε := by
  have hN : (0 : ℝ) < boxCoverMeshCount B K ε := by exact_mod_cast boxCoverMeshCount_pos B K ε
  have hceil : 2 * B * K / ε ≤ (boxCoverMeshCount B K ε : ℝ) := by
    exact (Nat.le_ceil _).trans (by unfold boxCoverMeshCount; push_cast; linarith)
  have hm := (div_le_iff₀ hε).mp hceil
  rw [← mul_div_assoc, div_le_iff₀ hN]
  nlinarith

theorem exists_finite_metric_cover_of_box (f : (ι → ℝ) → X) {K : ℝ≥0} {B ε : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (hLip : LipschitzOnWith K f {v | ∀ i, |v i| ≤ B})
    (hcover : ∀ x, ∃ v, (∀ i, |v i| ≤ B) ∧ f v = x) :
    ∃ c : (ι → Fin (boxCoverMeshCount B K ε + 1)) → X,
      ∀ x, ∃ i, dist x (c i) ≤ ε := by
  refine ⟨fun i => f (uniformBoxGrid B (boxCoverMeshCount B K ε) i), ?_⟩
  intro x
  obtain ⟨i, hi⟩ := metric_cover_of_box_grid f hB hLip hcover _ (boxCoverMeshCount_pos B K ε) x
  exact ⟨i, hi.trans (boxCoverMeshCount_error K hε)⟩

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X]

noncomputable def metricTent (c : X) (r : ℝ) (x : X) : ℝ := max 0 (2 * r - dist x c)

theorem metricTent_nonneg (c : X) (r : ℝ) (x : X) : 0 ≤ metricTent c r x := le_max_left _ _

theorem metricTent_le (c : X) {r : ℝ} (hr : 0 ≤ r) (x : X) : metricTent c r x ≤ 2 * r :=
  max_le (by linarith) (by linarith [dist_nonneg (x := x) (y := c)])

theorem metricTent_zero_of_far (c x : X) {r : ℝ} (hx : 2 * r ≤ dist x c) : metricTent c r x = 0 := by
  exact max_eq_left (by linarith)

theorem abs_metricTent_sub_le (c : X) (r : ℝ) (x y : X) :
    |metricTent c r x - metricTent c r y| ≤ dist x y := by
  calc
    _ = |max (2 * r - dist x c) 0 - max (2 * r - dist y c) 0| := by
      simp only [metricTent, max_comm]
    _ ≤ |(2 * r - dist x c) - (2 * r - dist y c)| := abs_max_sub_max_le_abs _ _ _
    _ = |dist x c - dist y c| := by
      rw [show (2 * r - dist x c) - (2 * r - dist y c) = -(dist x c - dist y c) by ring, abs_neg]
    _ ≤ dist x y := abs_dist_sub_le x y c

theorem lipschitz_metricTent (c : X) (r : ℝ) : LipschitzWith 1 (metricTent c r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_metricTent_sub_le c r x y

variable {ι : Type*} [Fintype ι]

noncomputable def metricTentSum (c : ι → X) (r : ℝ) (x : X) : ℝ := ∑ i, metricTent (c i) r x

theorem metricTentSum_ge (c : ι → X) {r : ℝ} (hcover : ∀ x, ∃ i, dist x (c i) ≤ r) (x : X) :
    r ≤ metricTentSum c r x := by
  obtain ⟨i, hi⟩ := hcover x
  calc
    r ≤ metricTent (c i) r x := (by linarith : r ≤ 2 * r - dist x (c i)).trans (le_max_right _ _)
    _ ≤ metricTentSum c r x := Finset.single_le_sum (fun j _ => metricTent_nonneg (c j) r x) (Finset.mem_univ i)

theorem abs_metricTentSum_sub_le (c : ι → X) (r : ℝ) (x y : X) :
    |metricTentSum c r x - metricTentSum c r y| ≤ Fintype.card ι * dist x y := by
  unfold metricTentSum
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |metricTent (c i) r x - metricTent (c i) r y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, dist x y := Finset.sum_le_sum fun i _ => abs_metricTent_sub_le (c i) r x y
    _ = _ := by simp

noncomputable def metricTentPartition (c : ι → X) (r : ℝ) (i : ι) (x : X) : ℝ :=
  metricTent (c i) r x / metricTentSum c r x

theorem metricTentPartition_nonneg (c : ι → X) (r : ℝ) (i : ι) (x : X) :
    0 ≤ metricTentPartition c r i x :=
  div_nonneg (metricTent_nonneg _ _ _) (Finset.sum_nonneg fun j _ => metricTent_nonneg (c j) r x)

theorem sum_metricTentPartition (c : ι → X) {r : ℝ} (hr : 0 < r)
    (hcover : ∀ x, ∃ i, dist x (c i) ≤ r) (x : X) : ∑ i, metricTentPartition c r i x = 1 := by
  simp only [metricTentPartition, ← Finset.sum_div]
  exact div_self (hr.trans_le (metricTentSum_ge c hcover x)).ne'

theorem metricTentPartition_le_one (c : ι → X) {r : ℝ} (hr : 0 < r)
    (hcover : ∀ x, ∃ i, dist x (c i) ≤ r) (i : ι) (x : X) : metricTentPartition c r i x ≤ 1 := by
  rw [← sum_metricTentPartition c hr hcover x]
  exact Finset.single_le_sum (fun j _ => metricTentPartition_nonneg c r j x) (Finset.mem_univ i)

theorem metricTentPartition_zero_of_far (c : ι → X) (r : ℝ) (i : ι) (x : X)
    (hx : 2 * r ≤ dist x (c i)) : metricTentPartition c r i x = 0 := by
  simp only [metricTentPartition, metricTent_zero_of_far (c i) x hx, zero_div]

theorem abs_metricTentPartition_sub_le (c : ι → X) {r : ℝ} (hr : 0 < r)
    (hcover : ∀ x, ∃ i, dist x (c i) ≤ r) (i : ι) (x y : X) :
    |metricTentPartition c r i x - metricTentPartition c r i y| ≤
      ((2 * Fintype.card ι + 1) / r) * dist x y := by
  have h := abs_div_sub_div_bound hr (metricTentSum_ge c hcover x) (metricTentSum_ge c hcover y)
    dist_nonneg (by positivity : 0 ≤ 2 * r) (by positivity : 0 ≤ (Fintype.card ι : ℝ) * dist x y)
    (abs_metricTent_sub_le (c i) r x y)
    (by simpa only [abs_of_nonneg (metricTent_nonneg _ _ _)] using metricTent_le (c i) hr.le y)
    (abs_metricTentSum_sub_le c r x y)
  apply h.trans_eq
  field_simp
  ring

theorem lipschitz_metricTentPartition (c : ι → X) {r : ℝ≥0} (hr : 0 < r)
    (hcover : ∀ x, ∃ i, dist x (c i) ≤ r) (i : ι) :
    LipschitzWith ((2 * Fintype.card ι + 1) / r) (metricTentPartition c r i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one,
    NNReal.coe_ofNat] using abs_metricTentPartition_sub_le c (show (0 : ℝ) < r from hr) hcover i x y

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem boxCoverMeshCount_add_one_le_exp {B ε p : ℝ} (K : ℝ≥0)
    (hB0 : 0 ≤ B) (hε : 0 < ε) (hp : 0 ≤ p)
    (hB : B ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp p) (hεinv : 1 / ε ≤ Real.exp p) :
    ((boxCoverMeshCount B K ε + 1 : ℕ) : ℝ) ≤ Real.exp (3 * p + 4) := by
  have hprod : 2 * B * K / ε ≤ 2 * Real.exp (3 * p) := by
    calc
      _ = 2 * (B * K * (1 / ε)) := by ring
      _ ≤ 2 * (Real.exp p * Real.exp p * Real.exp p) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * B * K / ε)).le
  have hone : 1 ≤ Real.exp (3 * p) := Real.one_le_exp (by linarith)
  have hfive : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  calc
    _ ≤ 5 * Real.exp (3 * p) := by
      unfold boxCoverMeshCount
      push_cast
      linarith
    _ ≤ Real.exp 4 * Real.exp (3 * p) := mul_le_mul_of_nonneg_right hfive (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem boxCoverCount_le_exp (C d : ℕ) (hC : 2 ≤ C) (K : ℝ≥0) {B ε p : ℝ}
    (hB0 : 0 ≤ B) (hε : 0 < ε) (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p)
    (hB : B ≤ Real.exp ((p + C) ^ C)) (hK : (K : ℝ) ≤ Real.exp ((p + C) ^ C))
    (hεinv : 1 / ε ≤ Real.exp ((p + C) ^ C)) :
    (((boxCoverMeshCount B K ε + 1) ^ d : ℕ) : ℝ) ≤
      Real.exp ((p + (C + 5)) ^ (C + 5)) := by
  let t : ℝ := p + (C + 5 : ℕ)
  have ht : 5 ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) C]
  have ht1 : 1 ≤ t := by linarith
  have hpt : p ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) C]
  have hq : (p + C) ^ C ≤ t ^ C :=
    pow_le_pow_left₀ (by positivity) (by dsimp [t]; push_cast; linarith) C
  have hfactor : 3 * (p + C) ^ C + 4 ≤ t ^ (C + 2) := by
    have hpow : 1 ≤ t ^ C := one_le_pow₀ ht1
    have hsquare : 7 ≤ t ^ 2 := by nlinarith
    calc
      _ ≤ 7 * t ^ C := by linarith
      _ ≤ t ^ 2 * t ^ C := mul_le_mul_of_nonneg_right hsquare (by positivity)
      _ = _ := by rw [pow_add]; ring
  have hmesh := boxCoverMeshCount_add_one_le_exp K hB0 hε (by positivity) hB hK hεinv
  rw [Nat.cast_pow]
  calc
    _ ≤ (Real.exp (3 * (p + C) ^ C + 4)) ^ d := pow_le_pow_left₀ (by positivity) hmesh d
    _ = Real.exp ((d : ℝ) * (3 * (p + C) ^ C + 4)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (t * t ^ (C + 2)) := Real.exp_le_exp.mpr
      (mul_le_mul (hd.trans hpt) hfactor (by positivity) (by linarith))
    _ = Real.exp (t ^ (C + 3)) := by rw [show C + 3 = (C + 2) + 1 by omega, pow_succ' t (C + 2)]
    _ ≤ Real.exp (t ^ (C + 5)) := Real.exp_le_exp.mpr (pow_le_pow_right₀ ht1 (by omega))
    _ = _ := by simp [t]

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_metric_partition_of_box {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    (f : (ι → ℝ) → X) {K : ℝ≥0} {B : ℝ} (hB : 0 < B)
    (hLip : LipschitzOnWith K f {v | ∀ i, |v i| ≤ B})
    (hcover : ∀ x, ∃ v, (∀ i, |v i| ≤ B) ∧ f v = x) (r : ℝ≥0) (hr : 0 < r) :
    let n := (boxCoverMeshCount B K r + 1) ^ Fintype.card ι
    ∃ c : Fin n → X, ∃ ψ : Fin n → X → ℝ,
      (∀ i x, 0 ≤ ψ i x ∧ ψ i x ≤ 1) ∧
      (∀ x, ∑ i, ψ i x = 1) ∧
      (∀ i x, 2 * (r : ℝ) ≤ dist x (c i) → ψ i x = 0) ∧
      (∀ i, LipschitzWith ((2 * n + 1 : ℝ≥0) / r) (ψ i)) := by
  classical
  let N := boxCoverMeshCount B K r
  let n := (N + 1) ^ Fintype.card ι
  let I := ι → Fin (N + 1)
  have hcard : Fintype.card I = n := by simp [I, n]
  let e : I ≃ Fin n := Fintype.equivFinOfCardEq hcard
  obtain ⟨c, hc⟩ := exists_finite_metric_cover_of_box f hB (show (0 : ℝ) < r from hr) hLip hcover
  let centers : Fin n → X := fun i => c (e.symm i)
  have hcenters (x : X) : ∃ i, dist x (centers i) ≤ r := by
    obtain ⟨i, hi⟩ := hc x
    refine ⟨e i, ?_⟩
    simpa only [centers, Equiv.symm_apply_apply] using hi
  refine ⟨centers, metricTentPartition centers r, ?_, ?_, ?_, ?_⟩
  · intro i x
    exact ⟨metricTentPartition_nonneg centers r i x, metricTentPartition_le_one centers hr hcenters i x⟩
  · exact sum_metricTentPartition centers hr hcenters
  · exact metricTentPartition_zero_of_far centers r
  · intro i
    simpa only [Fintype.card_fin] using lipschitz_metricTentPartition centers hr hcenters i

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem shifted_power_self_mono {p : ℝ} (hp : 0 ≤ p) {C D : ℕ} (hC : 1 ≤ C) (hCD : C ≤ D) :
    (p + C) ^ C ≤ (p + D) ^ D := by
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast hC.trans hCD
  apply (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr hCD)) C).trans
  exact pow_le_pow_right₀ (by linarith) hCD

theorem metricPartition_constant_le_exp (n : ℕ) (r : ℝ≥0) {p : ℝ}
    (hp : 0 ≤ p) (hn : (n : ℝ) ≤ Real.exp p) (hr : 1 / (r : ℝ) ≤ Real.exp p) :
    (((2 * n + 1 : ℝ≥0) / r : ℝ≥0) : ℝ) ≤ Real.exp (2 * p + 2) := by
  have hnum : 2 * (n : ℝ) + 1 ≤ 3 * Real.exp p := by
    linarith [Real.one_le_exp_iff.mpr hp]
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  change (2 * (n : ℝ) + 1) / r ≤ _
  calc
    _ = (2 * (n : ℝ) + 1) * (1 / r) := by ring
    _ ≤ (3 * Real.exp p) * Real.exp p :=
      mul_le_mul hnum hr (by positivity) (by positivity)
    _ = 3 * Real.exp (2 * p) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp 2 * Real.exp (2 * p) := mul_le_mul_of_nonneg_right hthree (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem metricPartition_constant_power_budget (C n : ℕ) (hC : 2 ≤ C) (r : ℝ≥0) {p : ℝ}
    (hp : 0 ≤ p) (hn : (n : ℝ) ≤ Real.exp ((p + C) ^ C))
    (hr : 1 / (r : ℝ) ≤ Real.exp ((p + C) ^ C)) :
    (((2 * n + 1 : ℝ≥0) / r : ℝ≥0) : ℝ) ≤ Real.exp ((p + (C + 3)) ^ (C + 3)) := by
  apply (metricPartition_constant_le_exp n r (by positivity) hn hr).trans
  apply Real.exp_le_exp.mpr
  let t : ℝ := p + (C + 3 : ℕ)
  have ht : 5 ≤ t := by
    have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
    dsimp [t]
    push_cast
    linarith
  have hpow : 1 ≤ t ^ C := one_le_pow₀ (by linarith)
  have hq : (p + C) ^ C ≤ t ^ C :=
    pow_le_pow_left₀ (by positivity) (by dsimp [t]; push_cast; linarith) C
  calc
    _ ≤ 4 * t ^ C := by linarith
    _ ≤ t * t ^ C := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = t ^ (C + 1) := (pow_succ' t C).symm
    _ ≤ t ^ (C + 3) := pow_le_pow_right₀ (by linarith) (by omega)
    _ = _ := by simp [t]

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_metric_partition_exp_bound {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    (f : (ι → ℝ) → X) {K : ℝ≥0} {B p : ℝ} (hB : 0 < B)
    (hLip : LipschitzOnWith K f {v | ∀ i, |v i| ≤ B})
    (hcover : ∀ x, ∃ v, (∀ i, |v i| ≤ B) ∧ f v = x)
    (r : ℝ≥0) (hr : 0 < r) (C : ℕ) (hC : 2 ≤ C)
    (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hBp : B ≤ Real.exp ((p + C) ^ C)) (hKp : (K : ℝ) ≤ Real.exp ((p + C) ^ C))
    (hrp : 1 / (r : ℝ) ≤ Real.exp ((p + C) ^ C)) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + (C + 8)) ^ (C + 8)) ∧
      ∃ L : ℝ≥0, (L : ℝ) ≤ Real.exp ((p + (C + 8)) ^ (C + 8)) ∧
      ∃ c : Fin n → X, ∃ ψ : Fin n → X → ℝ,
        (∀ i x, 0 ≤ ψ i x ∧ ψ i x ≤ 1) ∧
        (∀ x, ∑ i, ψ i x = 1) ∧
        (∀ i x, 2 * (r : ℝ) ≤ dist x (c i) → ψ i x = 0) ∧
        (∀ i, LipschitzWith L (ψ i)) := by
  let n := (boxCoverMeshCount B K r + 1) ^ Fintype.card ι
  obtain ⟨c, ψ, hψ, hsum, hsupport, hψLip⟩ := exists_metric_partition_of_box f hB hLip hcover r hr
  have hn : (n : ℝ) ≤ Real.exp ((p + (C + 5)) ^ (C + 5)) :=
    boxCoverCount_le_exp C (Fintype.card ι) hC K hB.le hr hp hd hBp hKp hrp
  have hC5 := shifted_power_self_mono (C := C) (D := C + 5) hp (by omega) (by omega)
  have hrp' : 1 / (r : ℝ) ≤ Real.exp ((p + (C + 5)) ^ (C + 5)) :=
    hrp.trans (Real.exp_le_exp.mpr (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hC5))
  have hL := metricPartition_constant_power_budget (C + 5) n (by omega) r hp
    (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hn)
    (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hrp')
  refine ⟨n, by dsimp [n]; positivity, ?_, (2 * n + 1 : ℝ≥0) / r, ?_, c, ψ,
    hψ, hsum, hsupport, hψLip⟩
  · apply hn.trans
    apply Real.exp_le_exp.mpr
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      shifted_power_self_mono (C := C + 5) (D := C + 8) hp (by omega) (by omega)
  · simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.add_assoc, Nat.reduceAdd,
      add_assoc, show (5 : ℝ) + 3 = 8 by norm_num] using hL

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CircleActionFourierMetric
noncomputable section
namespace OAI

section

namespace Erdos3.CircleFourier

open MeasureTheory
open scoped NNReal

variable {X : Type*} [AddAction Circle X]

noncomputable def circleFourierComponent (n : ℤ) (f : X → ℂ) (x : X) : ℂ :=
  ∫ t : Circle, character ((-n) • t) * f (t +ᵥ x) ∂circleHaar

theorem circleFourierComponent_vadd (n : ℤ) (f : X → ℂ) (a : Circle) (x : X) :
    circleFourierComponent n f (a +ᵥ x) = character (n • a) * circleFourierComponent n f x := by
  unfold circleFourierComponent
  calc
    _ = ∫ t : Circle, character (n • a) *
        (character ((-n) • (t + a)) * f ((t + a) +ᵥ x)) ∂circleHaar := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [← add_vadd]
      have hchar : character ((-n) • t) = character (n • a) * character ((-n) • (t + a)) := by
        rw [← character_add]
        congr 1
        simp only [smul_add, neg_smul]
        abel
      rw [hchar, mul_assoc]
    _ = character (n • a) * ∫ t : Circle,
        character ((-n) • (t + a)) * f ((t + a) +ᵥ x) ∂circleHaar := integral_const_mul _ _
    _ = _ := by rw [integral_add_right_eq_self
      (fun t : Circle => character ((-n) • t) * f (t +ᵥ x)) a]

theorem norm_circleFourierComponent_le (n : ℤ) (f : X → ℂ) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (x : X) : ‖circleFourierComponent n f x‖ ≤ B := by
  apply (norm_integral_le_integral_norm _).trans
  have h := integral_mono_of_nonneg
    (ae_of_all circleHaar (fun t : Circle => norm_nonneg (character ((-n) • t) * f (t +ᵥ x))))
    (integrable_const B) (ae_of_all circleHaar (fun t : Circle => by
      simpa only [norm_mul, norm_character, one_mul] using hB (t +ᵥ x)))
  simpa using h

variable [TopologicalSpace X] [ContinuousVAdd Circle X]

theorem integrable_circleFourierComponent (n : ℤ) {f : X → ℂ} (hf : Continuous f) (x : X) :
    Integrable (fun t : Circle => character ((-n) • t) * f (t +ᵥ x)) circleHaar := by
  exact circle_integrable_of_continuous
    ((fourier (-n)).continuous.mul (hf.comp (continuous_id.vadd continuous_const)))

omit [TopologicalSpace X] [ContinuousVAdd Circle X] in
theorem circleFourierComponent_inherits_character (n : ℤ) {f : X → ℂ}
    (a : Circle) (z : ℂ) (ha : ∀ x, f (a +ᵥ x) = z * f x) (x : X) :
    circleFourierComponent n f (a +ᵥ x) = z * circleFourierComponent n f x := by
  unfold circleFourierComponent
  calc
    _ = ∫ t : Circle, z * (character ((-n) • t) * f (t +ᵥ x)) ∂circleHaar := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [← add_vadd, add_comm t a, add_vadd, ha]
      ring
    _ = _ := integral_const_mul _ _

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open MeasureTheory
open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X] [AddAction Circle X] [ContinuousVAdd Circle X]

theorem lipschitz_circleFourierComponent (n : ℤ) {f : X → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hact : ∀ t : Circle, Isometry (fun x : X => t +ᵥ x)) :
    LipschitzWith L (circleFourierComponent n f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  unfold circleFourierComponent
  rw [← integral_sub (integrable_circleFourierComponent n hf.continuous x)
    (integrable_circleFourierComponent n hf.continuous y)]
  apply (norm_integral_le_integral_norm _).trans
  have hpoint (t : Circle) :
      ‖character ((-n) • t) * f (t +ᵥ x) - character ((-n) • t) * f (t +ᵥ y)‖ ≤
        (L : ℝ) * dist x y := by
    rw [← mul_sub, norm_mul, norm_character, one_mul, ← dist_eq_norm]
    exact (hf.dist_le_mul _ _).trans_eq (by rw [(hact t).dist_eq])
  have h := integral_mono_of_nonneg
    (ae_of_all circleHaar (fun t : Circle => norm_nonneg
      (character ((-n) • t) * f (t +ᵥ x) - character ((-n) • t) * f (t +ᵥ y))))
    (integrable_const ((L : ℝ) * dist x y)) (ae_of_all circleHaar hpoint)
  simpa using h

end Erdos3.CircleFourier

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PeriodicIsometricAction
noncomputable section
namespace OAI

section

namespace Erdos3.CircleFourier

open MeasureTheory
open scoped BigOperators NNReal

theorem ofReal_fejerPolynomial_eq (N : ℕ) (t : Circle) :
    (fejerPolynomial N t : ℂ) =
      ∑ h ∈ fejerFrequencies N, (fejerCoefficient N h : ℂ) * character (h • t) := by
  rw [fejerPolynomial_eq, complex_fejerPolynomial_eq]

theorem fejerAverage_eq_sum (N : ℕ) {f : Circle → ℂ} (hf : Continuous f) :
    fejerAverage N f = ∑ h ∈ fejerFrequencies N,
      (fejerCoefficient N h : ℂ) * ∫ t : Circle, character (h • t) * f t ∂circleHaar := by
  classical
  unfold fejerAverage
  simp_rw [Complex.real_smul, ofReal_fejerPolynomial_eq, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro h _
    exact circle_integrable_of_continuous
      (continuous_const.mul ((fourier h).continuous.mul hf))

variable {X : Type*} [TopologicalSpace X] [AddAction Circle X] [ContinuousVAdd Circle X]

noncomputable def circleFejerSum (N : ℕ) (f : X → ℂ) (x : X) : ℂ :=
  ∑ h ∈ fejerFrequencies N, (fejerCoefficient N h : ℂ) * circleFourierComponent (-h) f x

theorem circleFejerSum_eq_average (N : ℕ) {f : X → ℂ} (hf : Continuous f) (x : X) :
    circleFejerSum N f x = fejerAverage N (fun t : Circle => f (t +ᵥ x)) := by
  have hc : Continuous (fun t : Circle => f (t +ᵥ x)) :=
    hf.comp (continuous_id.vadd continuous_const)
  rw [fejerAverage_eq_sum N hc]
  simp only [circleFejerSum, circleFourierComponent, neg_neg]

theorem circleFejerSum_approximation {N : ℕ} (hN : 0 < N) {f : X → ℂ} (hf : Continuous f)
    {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η)
    (horbit : ∀ (t : Circle) x, ‖f (t +ᵥ x) - f x‖ ≤ L * ‖t‖) (x : X) :
    ‖circleFejerSum N f x - f x‖ ≤ L * (η + 1 / (8 * N * η ^ 2)) := by
  rw [circleFejerSum_eq_average N hf]
  have hc : Continuous (fun t : Circle => f (t +ᵥ x)) :=
    hf.comp (continuous_id.vadd continuous_const)
  have h := norm_fejerAverage_sub_le_explicit hN hc hL hη
    (fun t : Circle => by simpa only [zero_vadd] using horbit t x)
  simpa only [zero_vadd] using h

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

theorem fejer_error_le_of_cutoff {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    {N : ℕ} (hN : 0 < N) (hcut : (L + 1) ^ 3 / δ ^ 3 ≤ (N : ℝ)) :
    L * (δ / (2 * (L + 1)) + 1 / (8 * N * (δ / (2 * (L + 1))) ^ 2)) ≤ δ := by
  have hS : 0 < L + 1 := by linarith
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpow : (L + 1) ^ 3 ≤ (N : ℝ) * δ ^ 3 :=
    (div_le_iff₀ (pow_pos hδ 3)).mp hcut
  have hfirst : L * δ / (2 * (L + 1)) ≤ δ / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hsecond : L * (L + 1) ^ 2 / (2 * N * δ ^ 2) ≤ δ / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      L * (L + 1) ^ 2 ≤ (L + 1) ^ 3 := by nlinarith [sq_nonneg (L + 1)]
      _ ≤ (N : ℝ) * δ ^ 3 := hpow
      _ = δ / 2 * (2 * N * δ ^ 2) := by ring
  have heq : L * (δ / (2 * (L + 1)) + 1 / (8 * N * (δ / (2 * (L + 1))) ^ 2)) =
      L * δ / (2 * (L + 1)) + L * (L + 1) ^ 2 / (2 * N * δ ^ 2) := by
    field_simp [ne_of_gt hS, ne_of_gt hδ, ne_of_gt hNr]
    ring
  rw [heq]
  linarith

theorem exists_fejer_cutoff {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ (L + 1) ^ 3 / δ ^ 3 ≤ (N : ℝ) ∧
      (N : ℝ) ≤ (L + 1) ^ 3 / δ ^ 3 + 2 := by
  let R := (L + 1) ^ 3 / δ ^ 3
  refine ⟨⌈R⌉₊ + 1, by omega, ?_, ?_⟩
  · have h := Nat.le_ceil R
    push_cast
    linarith
  · have h := Nat.ceil_lt_add_one (show 0 ≤ R by dsimp [R]; positivity)
    push_cast
    linarith

theorem fejer_cutoff_bound {L δ p : ℝ} (hp : 0 ≤ p) (hL : 0 ≤ L)
    (hδ : 0 < δ) (hLp : L ≤ Real.exp p) (hδp : δ⁻¹ ≤ Real.exp p) :
    (L + 1) ^ 3 / δ ^ 3 + 2 ≤ Real.exp ((p + 2) ^ 4) := by
  have hexp : 1 ≤ Real.exp p := Real.one_le_exp hp
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hS : L + 1 ≤ Real.exp (p + 1) := by
    rw [Real.exp_add]
    nlinarith
  have hR : (L + 1) ^ 3 / δ ^ 3 ≤ Real.exp (6 * p + 3) := by
    calc
      _ = (L + 1) ^ 3 * (δ⁻¹) ^ 3 := by rw [div_eq_mul_inv, inv_pow]
      _ ≤ (Real.exp (p + 1)) ^ 3 * (Real.exp p) ^ 3 := by gcongr
      _ = Real.exp (6 * p + 3) := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hbase : 1 ≤ Real.exp (6 * p + 3) := Real.one_le_exp (by linarith)
  calc
    _ ≤ Real.exp (6 * p + 3) * Real.exp 2 := by nlinarith
    _ = Real.exp (6 * p + 5) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((p + 2) ^ 4) := by
      apply Real.exp_le_exp.mpr
      have hsq : 4 ≤ (p + 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg p, mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg (p + 2))]

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

variable {X : Type*} [AddAction Circle X]

noncomputable def fejerComponent (N : ℕ) (h : ℤ) (f : X → ℂ) (x : X) : ℂ :=
  (fejerCoefficient N h : ℂ) * circleFourierComponent (-h) f x

theorem fejerComponent_vadd (N : ℕ) (h : ℤ) (f : X → ℂ) (a : Circle) (x : X) :
    fejerComponent N h f (a +ᵥ x) = character ((-h) • a) * fejerComponent N h f x := by
  unfold fejerComponent
  rw [circleFourierComponent_vadd]
  ring

theorem fejerComponent_inherits_character (N : ℕ) (h : ℤ) {f : X → ℂ}
    (a : Circle) (z : ℂ) (ha : ∀ x, f (a +ᵥ x) = z * f x) (x : X) :
    fejerComponent N h f (a +ᵥ x) = z * fejerComponent N h f x := by
  unfold fejerComponent
  rw [circleFourierComponent_inherits_character (-h) a z ha]
  ring

theorem norm_fejerComponent_le {N : ℕ} (hN : 0 < N) (h : ℤ) {f : X → ℂ} {B : ℝ≥0}
    (hf : ∀ x, ‖f x‖ ≤ B) (x : X) : ‖fejerComponent N h f x‖ ≤ B := by
  unfold fejerComponent
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fejerCoefficient_nonneg N h)]
  exact (mul_le_mul (fejerCoefficient_le_one hN h) (norm_circleFourierComponent_le (-h) f hf x)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

variable [PseudoMetricSpace X] [ContinuousVAdd Circle X]

theorem lipschitz_fejerComponent {N : ℕ} (hN : 0 < N) (h : ℤ) {f : X → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hact : ∀ t : Circle, Isometry (fun x : X => t +ᵥ x)) :
    LipschitzWith L (fejerComponent N h f) := by
  have hc := lipschitz_circleFourierComponent (-h) hf hact
  apply LipschitzWith.of_dist_le_mul
  intro x y
  unfold fejerComponent
  rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (fejerCoefficient_nonneg N h), ← dist_eq_norm]
  exact (mul_le_mul (fejerCoefficient_le_one hN h) (hc.dist_le_mul x y)
    dist_nonneg zero_le_one).trans_eq (one_mul _)

theorem exists_controlled_circle_decomposition
    (hact : ∀ t : Circle, Isometry (fun x : X => t +ᵥ x))
    (f : X → ℂ) (L B O : ℝ≥0) (hf : LipschitzWith L f) (hb : ∀ x, ‖f x‖ ≤ B)
    (horbit : ∀ (t : Circle) x, ‖f (t +ᵥ x) - f x‖ ≤ O * ‖t‖)
    (δ p : ℝ) (hδ : 0 < δ) (hp : 0 ≤ p) (hO : (O : ℝ) ≤ Real.exp p)
    (hδp : δ⁻¹ ≤ Real.exp p) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 2) ^ 4) ∧
      ((fejerFrequencies N).card : ℝ) ≤ Real.exp (2 * (p + 2) ^ 4) ∧
      (∀ h ∈ fejerFrequencies N, (|h| : ℝ) ≤ Real.exp ((p + 2) ^ 4)) ∧
      (∀ h, LipschitzWith L (fejerComponent N h f) ∧
        (∀ x, ‖fejerComponent N h f x‖ ≤ B) ∧
        ∀ (a : Circle) x, fejerComponent N h f (a +ᵥ x) =
          character ((-h) • a) * fejerComponent N h f x) ∧
      ∀ x, ‖(∑ h ∈ fejerFrequencies N, fejerComponent N h f x) - f x‖ ≤ δ := by
  obtain ⟨N, hN, hcut, hNb⟩ := exists_fejer_cutoff O.coe_nonneg hδ
  have hNe : (N : ℝ) ≤ Real.exp ((p + 2) ^ 4) :=
    hNb.trans (fejer_cutoff_bound hp O.coe_nonneg hδ hO hδp)
  refine ⟨N, hN, hNe, ?_, ?_, ?_, ?_⟩
  · apply (Nat.cast_le.mpr (card_fejerFrequencies_le N)).trans
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg N) hNe 2).trans_eq
    rw [← Real.exp_nat_mul]
    norm_num
  · intro h hh
    have hhN : (|h| : ℝ) < N := by exact_mod_cast abs_lt_of_mem_fejerFrequencies hh
    exact hhN.le.trans hNe
  · intro h
    exact ⟨lipschitz_fejerComponent hN h hf hact, norm_fejerComponent_le hN h hb,
      fejerComponent_vadd N h f⟩
  · intro x
    have hη : 0 < δ / (2 * ((O : ℝ) + 1)) := by positivity
    exact (circleFejerSum_approximation hN hf.continuous O.coe_nonneg hη horbit x).trans
      (fejer_error_le_of_cutoff O.coe_nonneg hδ hN hcut)

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open MeasureTheory
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_fejerAverage_le {N : ℕ} (hN : 0 < N) (f : Circle → E) {B : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ B) : ‖fejerAverage N f‖ ≤ B := by
  apply (norm_integral_le_integral_norm _).trans
  have hi : Integrable (fun t : Circle => fejerPolynomial N t * B) circleHaar :=
    circle_integrable_of_continuous ((continuous_fejerPolynomial N).mul continuous_const)
  have h := integral_mono_of_nonneg
    (ae_of_all circleHaar (fun t : Circle => norm_nonneg (fejerPolynomial N t • f t))) hi
    (ae_of_all circleHaar (fun t : Circle => by
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (fejerPolynomial_nonneg N t)]
      exact mul_le_mul_of_nonneg_left (hf t) (fejerPolynomial_nonneg N t)))
  simpa only [integral_mul_const, integral_fejerPolynomial hN, one_mul] using h

theorem fejerAverage_sub (N : ℕ) {f g : Circle → E} (hf : Continuous f) (hg : Continuous g) :
    fejerAverage N (fun t => f t - g t) = fejerAverage N f - fejerAverage N g := by
  unfold fejerAverage
  simp only [smul_sub]
  have hi : Integrable (fun t : Circle => fejerPolynomial N t • f t) circleHaar :=
    circle_integrable_of_continuous ((continuous_fejerPolynomial N).smul hf)
  have hj : Integrable (fun t : Circle => fejerPolynomial N t • g t) circleHaar :=
    circle_integrable_of_continuous ((continuous_fejerPolynomial N).smul hg)
  exact integral_sub hi hj

theorem norm_fejerAverage_sub_average_le {N : ℕ} (hN : 0 < N) {f g : Circle → E}
    (hf : Continuous f) (hg : Continuous g) {B : ℝ} (hfg : ∀ t, ‖f t - g t‖ ≤ B) :
    ‖fejerAverage N f - fejerAverage N g‖ ≤ B := by
  rw [← fejerAverage_sub N hf hg]
  exact norm_fejerAverage_le hN _ hfg

variable {X : Type*} [PseudoMetricSpace X] [AddAction Circle X] [ContinuousVAdd Circle X]

theorem norm_circleFejerSum_le {N : ℕ} (hN : 0 < N) {f : X → ℂ} (hf : Continuous f)
    {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) (x : X) : ‖circleFejerSum N f x‖ ≤ B := by
  rw [circleFejerSum_eq_average N hf]
  exact norm_fejerAverage_le hN _ (fun t => hb (t +ᵥ x))

theorem norm_circleFejerSum_sub_le {N : ℕ} (hN : 0 < N) {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) {B : ℝ} (hfg : ∀ x, ‖f x - g x‖ ≤ B) (x : X) :
    ‖circleFejerSum N f x - circleFejerSum N g x‖ ≤ B := by
  rw [circleFejerSum_eq_average N hf, circleFejerSum_eq_average N hg]
  have hfx : Continuous (fun t : Circle => f (t +ᵥ x)) := hf.comp (continuous_id.vadd continuous_const)
  have hgx : Continuous (fun t : Circle => g (t +ᵥ x)) := hg.comp (continuous_id.vadd continuous_const)
  exact norm_fejerAverage_sub_average_le hN hfx hgx (fun t => hfg (t +ᵥ x))

theorem lipschitz_circleFejerSum {N : ℕ} (hN : 0 < N) {f : X → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hact : ∀ t : Circle, Isometry (fun x : X => t +ᵥ x)) :
    LipschitzWith L (circleFejerSum N f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, circleFejerSum_eq_average N hf.continuous, circleFejerSum_eq_average N hf.continuous]
  have hx : Continuous (fun t : Circle => f (t +ᵥ x)) :=
    hf.continuous.comp (continuous_id.vadd continuous_const)
  have hy : Continuous (fun t : Circle => f (t +ᵥ y)) :=
    hf.continuous.comp (continuous_id.vadd continuous_const)
  apply norm_fejerAverage_sub_average_le hN hx hy
  intro t
  rw [← dist_eq_norm]
  exact (hf.dist_le_mul _ _).trans_eq (by rw [(hact t).dist_eq])

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open MeasureTheory
open scoped NNReal BigOperators

structure IsometricCircleAction (X : Type*) [PseudoMetricSpace X] where
  act : Circle → X → X
  zero_act : ∀ x, act 0 x = x
  add_act : ∀ t u x, act (t + u) x = act t (act u x)
  continuous_act : Continuous (fun p : Circle × X => act p.1 p.2)
  isometry_act : ∀ t, Isometry (act t)

namespace IsometricCircleAction

variable {X : Type*} [PseudoMetricSpace X]

@[instance_reducible] def toAddAction (A : IsometricCircleAction X) : AddAction Circle X where
  vadd := A.act
  zero_vadd := A.zero_act
  add_vadd := A.add_act

theorem toContinuousVAdd (A : IsometricCircleAction X) :
    letI := A.toAddAction
    ContinuousVAdd Circle X := by
  let := A.toAddAction
  exact ⟨A.continuous_act⟩

noncomputable def component (A : IsometricCircleAction X) (N : ℕ) (h : ℤ) (f : X → ℂ) : X → ℂ :=
  let := A.toAddAction
  fejerComponent N h f

noncomputable def smooth (A : IsometricCircleAction X) (N : ℕ) (f : X → ℂ) : X → ℂ :=
  let := A.toAddAction
  circleFejerSum N f

theorem smooth_eq_sum (A : IsometricCircleAction X) (N : ℕ) (f : X → ℂ) (x : X) :
    A.smooth N f x = ∑ h ∈ fejerFrequencies N, A.component N h f x := rfl

theorem component_character (A : IsometricCircleAction X) (N : ℕ) (h : ℤ) (f : X → ℂ)
    (t : Circle) (x : X) :
    A.component N h f (A.act t x) = character ((-h) • t) * A.component N h f x := by
  let := A.toAddAction
  exact fejerComponent_vadd N h f t x

theorem component_lipschitz (A : IsometricCircleAction X) {N : ℕ} (hN : 0 < N)
    (h : ℤ) {f : X → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith L (A.component N h f) := by
  let := A.toAddAction
  let := A.toContinuousVAdd
  exact lipschitz_fejerComponent hN h hf A.isometry_act

theorem component_norm_le (A : IsometricCircleAction X) {N : ℕ} (hN : 0 < N)
    (h : ℤ) {f : X → ℂ} {B : ℝ≥0} (hf : ∀ x, ‖f x‖ ≤ B) (x : X) :
    ‖A.component N h f x‖ ≤ B := by
  let := A.toAddAction
  exact norm_fejerComponent_le hN h hf x

theorem smooth_lipschitz (A : IsometricCircleAction X) {N : ℕ} (hN : 0 < N)
    {f : X → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f) : LipschitzWith L (A.smooth N f) := by
  let := A.toAddAction
  let := A.toContinuousVAdd
  exact lipschitz_circleFejerSum hN hf A.isometry_act

theorem smooth_norm_le (A : IsometricCircleAction X) {N : ℕ} (hN : 0 < N)
    {f : X → ℂ} (hf : Continuous f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) (x : X) :
    ‖A.smooth N f x‖ ≤ B := by
  let := A.toAddAction
  let := A.toContinuousVAdd
  exact norm_circleFejerSum_le hN hf hb x

theorem smooth_error (A : IsometricCircleAction X) {N : ℕ} (hN : 0 < N)
    {f : X → ℂ} (hf : Continuous f) {O η : ℝ} (hO : 0 ≤ O) (hη : 0 < η)
    (ho : ∀ t x, ‖f (A.act t x) - f x‖ ≤ O * ‖t‖) (x : X) :
    ‖A.smooth N f x - f x‖ ≤ O * (η + 1 / (8 * N * η ^ 2)) := by
  let := A.toAddAction
  let := A.toContinuousVAdd
  exact circleFejerSum_approximation hN hf hO hη ho x

end IsometricCircleAction
end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open Function
open scoped NNReal

variable {X : Type*}

theorem realFlow_periodic (flow : ℝ → X → X)
    (hadd : ∀ r t x, flow (r + t) x = flow r (flow t x))
    (hperiod : ∀ x, flow 1 x = x) (x : X) : Periodic (fun r => flow r x) 1 := by
  intro r
  change flow (r + 1) x = flow r x
  rw [hadd, hperiod]

noncomputable def periodicFlowAct (flow : ℝ → X → X)
    (hper : ∀ x, Periodic (fun r => flow r x) 1) (t : Circle) (x : X) : X :=
  (hper x).lift t

theorem periodicFlowAct_coe (flow : ℝ → X → X)
    (hper : ∀ x, Periodic (fun r => flow r x) 1) (r : ℝ) (x : X) :
    periodicFlowAct flow hper (r : Circle) x = flow r x := (hper x).lift_coe r

theorem periodicFlowAct_zero (flow : ℝ → X → X)
    (hper : ∀ x, Periodic (fun r => flow r x) 1) (hzero : ∀ x, flow 0 x = x) (x : X) :
    periodicFlowAct flow hper 0 x = x := by
  change periodicFlowAct flow hper ((0 : ℝ) : Circle) x = x
  rw [periodicFlowAct_coe, hzero]

theorem periodicFlowAct_add (flow : ℝ → X → X)
    (hper : ∀ x, Periodic (fun r => flow r x) 1)
    (hadd : ∀ r t x, flow (r + t) x = flow r (flow t x)) (t u : Circle) (x : X) :
    periodicFlowAct flow hper (t + u) x = periodicFlowAct flow hper t (periodicFlowAct flow hper u x) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [← QuotientAddGroup.mk_add]
  simp only [periodicFlowAct_coe, hadd]

variable [PseudoMetricSpace X]

theorem periodicFlowAct_isometry (flow : ℝ → X → X)
    (hper : ∀ x, Periodic (fun r => flow r x) 1) (hiso : ∀ r, Isometry (flow r)) (t : Circle) :
    Isometry (periodicFlowAct flow hper t) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  have heq : periodicFlowAct flow hper (r : Circle) = flow r := funext (periodicFlowAct_coe flow hper r)
  rw [heq]
  exact hiso r

theorem periodicFlowAct_displacement (flow : ℝ → X → X)
    (hper : ∀ x, Periodic (fun r => flow r x) 1) (D : ℝ≥0)
    (hbound : ∀ r x, dist (flow r x) x ≤ D * |r|) (t : Circle) (x : X) :
    dist (periodicFlowAct flow hper t x) x ≤ D * ‖t‖ := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  have heq : periodicFlowAct flow hper (r : Circle) x = flow (r - round r) x := by
    rw [show (r : Circle) = ((r - round r : ℝ) : Circle) by simp [sub_eq_add_neg]]
    exact periodicFlowAct_coe flow hper _ x
  rw [heq, UnitAddCircle.norm_eq]
  exact hbound _ x

theorem circleAct_joint_lipschitz (act : Circle → X → X)
    (_hzero : ∀ x, act 0 x = x) (hadd : ∀ t u x, act (t + u) x = act t (act u x))
    (hiso : ∀ t, Isometry (act t)) (D : ℝ≥0)
    (hbound : ∀ t x, dist (act t x) x ≤ D * ‖t‖) :
    LipschitzWith (D + 1) (fun p : Circle × X => act p.1 p.2) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨t, x⟩ ⟨u, y⟩
  have htime : dist (act t y) (act u y) ≤ D * dist t u := by
    calc
      dist (act t y) (act u y) = dist (act u (act (t - u) y)) (act u y) := by
        rw [← hadd, show u + (t - u) = t by abel]
      _ = dist (act (t - u) y) y := (hiso u).dist_eq _ _
      _ ≤ D * ‖t - u‖ := hbound (t - u) y
      _ = D * dist t u := by rw [dist_eq_norm]
  calc
    dist (act t x) (act u y) ≤ dist (act t x) (act t y) + dist (act t y) (act u y) := dist_triangle _ _ _
    _ ≤ dist x y + D * dist t u := by rw [(hiso t).dist_eq]; exact add_le_add le_rfl htime
    _ ≤ dist (t, x) (u, y) + D * dist (t, x) (u, y) := by
      gcongr
      · exact le_max_right _ _
      · exact le_max_left _ _
    _ = (D + 1 : ℝ≥0) * dist (t, x) (u, y) := by push_cast; ring

noncomputable def isometricCircleActionOfFlow (flow : ℝ → X → X)
    (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ r t x, flow (r + t) x = flow r (flow t x))
    (hperiod : ∀ x, flow 1 x = x) (hiso : ∀ r, Isometry (flow r)) (D : ℝ≥0)
    (hbound : ∀ r x, dist (flow r x) x ≤ D * |r|) : IsometricCircleAction X where
  act := periodicFlowAct flow (realFlow_periodic flow hadd hperiod)
  zero_act := periodicFlowAct_zero flow _ hzero
  add_act := periodicFlowAct_add flow _ hadd
  continuous_act := (circleAct_joint_lipschitz _ (periodicFlowAct_zero flow _ hzero)
    (periodicFlowAct_add flow _ hadd) (periodicFlowAct_isometry flow _ hiso) D
    (periodicFlowAct_displacement flow _ D hbound)).continuous
  isometry_act := periodicFlowAct_isometry flow _ hiso

end Erdos3.CircleFourier

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FrozenCosetVariation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal ENNReal

variable {G : Type*} [Group G] [PseudoEMetricSpace G]

theorem rightCosetEDist_left_mul_le (Γ : Subgroup G) (a : G) {C : ℝ≥0}
    (hLip : LipschitzWith C (fun x => a * x)) (x y : G) :
    rightCosetEDist Γ (a * x) (a * y) ≤ C * rightCosetEDist Γ x y := by
  unfold rightCosetEDist
  rw [ENNReal.mul_iInf (by simp)]
  apply le_iInf
  intro γ
  apply (iInf_le (fun δ : Γ => edist (a * x) (a * y * δ)) γ).trans
  simpa only [mul_assoc] using hLip x (y * γ)

variable [IsIsometricSMul Gᵐᵒᵖ G]

theorem quotientRightEDist_left_smul_le (Γ : Subgroup G) (a : G) {C : ℝ≥0}
    (hLip : LipschitzWith C (fun x => a * x)) (x y : G ⧸ Γ) :
    quotientRightEDist Γ (a • x) (a • y) ≤ C * quotientRightEDist Γ x y :=
  Quotient.inductionOn₂ x y (rightCosetEDist_left_mul_le Γ a hLip)

theorem quotientRightEDist_orbit_le (Γ : Subgroup G) (x : G ⧸ Γ) (a b : G) :
    quotientRightEDist Γ (a • x) (b • x) ≤ edist a b := by
  induction x using Quotient.inductionOn with
  | h x =>
    exact (quotientRightEDist_mk_le Γ (a * x) (b * x)).trans_eq (edist_mul_right a b x)

end Erdos3

namespace Erdos3

open scoped NNReal

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G] [IsTopologicalGroup G]

theorem lipschitz_quotient_left_smul (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G))
    (a : G) {C : ℝ≥0} (hLip : LipschitzWith C (fun x => a * x)) :
    letI := rightCosetMetricSpace Γ hΓ
    LipschitzWith C (fun x : G ⧸ Γ => a • x) := by
  let := rightCosetMetricSpace Γ hΓ
  intro x y
  exact quotientRightEDist_left_smul_le Γ a hLip x y

theorem lipschitz_quotient_orbit (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G)) (x : G ⧸ Γ) :
    letI := rightCosetMetricSpace Γ hΓ
    LipschitzWith 1 (fun a : G => a • x) := by
  let := rightCosetMetricSpace Γ hΓ
  intro a b
  change quotientRightEDist Γ (a • x) (b • x) ≤ 1 * edist a b
  simpa only [one_mul] using quotientRightEDist_orbit_le Γ x a b

end Erdos3

end

section

namespace Erdos3

open scoped NNReal ENNReal

variable {G X : Type*} [Group G] [MetricSpace G]
  [IsIsometricSMul Gᵐᵒᵖ G] [IsTopologicalGroup G] [PseudoEMetricSpace X]

theorem rightCosetMetricSpace_lipschitz_lift (Γ : Subgroup G)
    (hΓ : IsClosed (Γ : Set G)) (f : G ⧸ Γ → X) {C : ℝ≥0}
    (hf : LipschitzWith C (fun x : G => f (QuotientGroup.mk x))) :
    letI := rightCosetMetricSpace Γ hΓ
    LipschitzWith C f := by
  let := rightCosetMetricSpace Γ hΓ
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      rw [rightCosetMetricSpace_edist_mk, ENNReal.mul_iInf (by simp)]
      apply le_iInf
      intro γ
      simpa only [quotient_mk_mul_mem] using hf x (y * γ)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {G : Type*} [Group G]

theorem central_smul_eq_self_of_mem (Γ : Subgroup G) {g : G}
    (hg : g ∈ Γ) (hc : ∀ a : G, Commute g a) (x : G ⧸ Γ) : g • x = x := by
  induction x using Quotient.inductionOn with
  | h a =>
    change (QuotientGroup.mk (g * a) : G ⧸ Γ) = QuotientGroup.mk a
    rw [(hc a).eq]
    apply QuotientGroup.eq.mpr
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one] using Γ.inv_mem hg

variable [MetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G] [IsTopologicalGroup G]

theorem isometry_quotient_central_smul (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G))
    (g : G) (hc : ∀ a : G, Commute g a) :
    letI := rightCosetMetricSpace Γ hΓ
    Isometry (fun x : G ⧸ Γ => g • x) := by
  let := rightCosetMetricSpace Γ hΓ
  have hgroup : LipschitzWith 1 (fun a : G => g * a) := by
    have heq : (fun a : G => g * a) = (fun a : G => a * g) := funext (fun a => (hc a).eq)
    rw [heq]
    exact (isometry_mul_right g).lipschitzWith
  have hinv : LipschitzWith 1 (fun a : G => g⁻¹ * a) := by
    have heq : (fun a : G => g⁻¹ * a) = (fun a : G => a * g⁻¹) :=
      funext (fun a => (hc a).inv_left.eq)
    rw [heq]
    exact (isometry_mul_right g⁻¹).lipschitzWith
  have hforward := lipschitz_quotient_left_smul Γ hΓ g hgroup
  have hback := lipschitz_quotient_left_smul Γ hΓ g⁻¹ hinv
  apply Isometry.of_dist_eq
  intro x y
  apply le_antisymm
  · simpa only [NNReal.coe_one, one_mul] using hforward.dist_le_mul x y
  · simpa only [inv_smul_smul, NNReal.coe_one, one_mul] using hback.dist_le_mul (g • x) (g • y)

end Erdos3

end

section

namespace Erdos3

variable {G H : Type*} [Group G] [Group H]

def frozenCosetMap (Γ : Subgroup G) (Λ : Subgroup H) (φ : G →* H) (a r : H)
    (h : ∀ γ ∈ Γ, r⁻¹ * φ γ * r ∈ Λ) : (G ⧸ Γ) → (H ⧸ Λ) :=
  Quotient.map (fun x => a * φ x * r) (fun {x y} hxy => by
    apply QuotientGroup.leftRel_apply.mpr
    have heq : (a * φ x * r)⁻¹ * (a * φ y * r) = r⁻¹ * φ (x⁻¹ * y) * r := by
      rw [map_mul, map_inv]
      group
    rw [heq]
    exact h (x⁻¹ * y) (QuotientGroup.leftRel_apply.mp hxy))

@[simp] theorem frozenCosetMap_mk (Γ : Subgroup G) (Λ : Subgroup H) (φ : G →* H) (a r : H)
    (h : ∀ γ ∈ Γ, r⁻¹ * φ γ * r ∈ Λ) (x : G) :
    frozenCosetMap Γ Λ φ a r h (QuotientGroup.mk x) = QuotientGroup.mk (a * φ x * r) := rfl

open scoped NNReal

variable [MetricSpace G] [MetricSpace H]
  [IsIsometricSMul Gᵐᵒᵖ G] [IsIsometricSMul Hᵐᵒᵖ H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]

theorem lipschitz_frozenCosetMap (Γ : Subgroup G) (Λ : Subgroup H)
    (hΓ : IsClosed (Γ : Set G)) (hΛ : IsClosed (Λ : Set H))
    (φ : G →* H) (a r : H) (h : ∀ γ ∈ Γ, r⁻¹ * φ γ * r ∈ Λ)
    {A C : ℝ≥0} (hφ : LipschitzWith C φ) (ha : LipschitzWith A (fun x => a * x)) :
    letI := rightCosetMetricSpace Γ hΓ
    letI := rightCosetMetricSpace Λ hΛ
    LipschitzWith (A * C) (frozenCosetMap Γ Λ φ a r h) := by
  let := rightCosetMetricSpace Γ hΓ
  let := rightCosetMetricSpace Λ hΛ
  apply rightCosetMetricSpace_lipschitz_lift Γ hΓ
  have hf : LipschitzWith (A * C) (fun x : G => a * φ x * r) := by
    simpa only [one_mul, Function.comp_def] using
      (isometry_mul_right r).lipschitzWith.comp (ha.comp hφ)
  simpa only [one_mul, Function.comp_def, frozenCosetMap_mk] using
    (rightCosetMetricSpace_lipschitz_mk Λ hΛ).comp hf

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {G H : Type*} [Group G] [Group H] [MetricSpace G] [MetricSpace H]
  [IsIsometricSMul Gᵐᵒᵖ G] [IsIsometricSMul Hᵐᵒᵖ H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]
  (Γ : Subgroup G) (Λ : Subgroup H)
  (hΓ : IsClosed (Γ : Set G)) (hΛ : IsClosed (Λ : Set H))
  (φ : G →* H) (r : H) (h : ∀ γ ∈ Γ, r⁻¹ * φ γ * r ∈ Λ)

omit [MetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G] [IsTopologicalGroup G] in
theorem frozenCosetMap_dist_left (a b : H) (x : G ⧸ Γ) :
    letI := rightCosetMetricSpace Λ hΛ
    dist (frozenCosetMap Γ Λ φ a r h x) (frozenCosetMap Γ Λ φ b r h x) ≤ dist a b := by
  let := rightCosetMetricSpace Λ hΛ
  induction x using Quotient.inductionOn with
  | h x =>
    have hLip := lipschitz_quotient_orbit Λ hΛ (QuotientGroup.mk (φ x * r))
    simpa only [NNReal.coe_one, one_mul, MulAction.Quotient.smul_mk, smul_eq_mul,
      mul_assoc, frozenCosetMap_mk] using hLip.dist_le_mul a b

theorem frozenCosetMap_dist_le (a b : H) {A C : ℝ≥0}
    (hφ : LipschitzWith C φ) (ha : LipschitzWith A (fun x => a * x)) (x y : G ⧸ Γ) :
    letI := rightCosetMetricSpace Γ hΓ
    letI := rightCosetMetricSpace Λ hΛ
    dist (frozenCosetMap Γ Λ φ a r h x) (frozenCosetMap Γ Λ φ b r h y) ≤
      (A * C : ℝ≥0) * dist x y + dist a b := by
  let := rightCosetMetricSpace Γ hΓ
  let := rightCosetMetricSpace Λ hΛ
  exact (dist_triangle _ (frozenCosetMap Γ Λ φ a r h y) _).trans
    (add_le_add ((lipschitz_frozenCosetMap Γ Λ hΓ hΛ φ a r h hφ ha).dist_le_mul x y)
      (frozenCosetMap_dist_left Γ Λ hΛ φ r h a b y))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.TorusCircleActions
noncomputable section
namespace OAI

section

namespace Erdos3.CircleFourier.IsometricCircleAction

open MeasureTheory
open scoped BigOperators

variable {X : Type*} [PseudoMetricSpace X]

def Commutes (A B : IsometricCircleAction X) : Prop :=
  ∀ t u x, A.act t (B.act u x) = B.act u (A.act t x)

theorem Commutes.symm {A B : IsometricCircleAction X} (h : A.Commutes B) : B.Commutes A :=
  fun t u x => (h u t x).symm

theorem component_equivariant (A : IsometricCircleAction X) (N : ℕ) (h : ℤ)
    {f : X → ℂ} (g : X → X) (z : ℂ)
    (hg : ∀ t x, A.act t (g x) = g (A.act t x))
    (hf : ∀ x, f (g x) = z * f x) (x : X) :
    A.component N h f (g x) = z * A.component N h f x := by
  unfold component fejerComponent circleFourierComponent
  change (fejerCoefficient N h : ℂ) *
      (∫ t : Circle, character ((-(-h)) • t) * f (A.act t (g x)) ∂circleHaar) =
    z * ((fejerCoefficient N h : ℂ) *
      (∫ t : Circle, character ((-(-h)) • t) * f (A.act t x) ∂circleHaar))
  have heq : (∫ t : Circle, character ((-(-h)) • t) * f (A.act t (g x)) ∂circleHaar) =
      z * (∫ t : Circle, character ((-(-h)) • t) * f (A.act t x) ∂circleHaar) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [hg, hf]
    ring
  rw [heq]
  ring

theorem component_preserves_character (A B : IsometricCircleAction X) (hAB : A.Commutes B)
    (N : ℕ) (h n : ℤ) {f : X → ℂ}
    (hf : ∀ t x, f (B.act t x) = character (n • t) * f x) (t : Circle) (x : X) :
    A.component N h f (B.act t x) = character (n • t) * A.component N h f x :=
  A.component_equivariant N h (B.act t) (character (n • t)) (fun u x => hAB u t x) (hf t) x

theorem component_sum {ι : Type*} (A : IsometricCircleAction X) (N : ℕ) (h : ℤ)
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) (x : X) :
    A.component N h (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, A.component N h (f i) x := by
  let := A.toAddAction
  let := A.toContinuousVAdd
  unfold component fejerComponent circleFourierComponent
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.mul_sum s _ _
  · intro i hi
    exact integrable_circleFourierComponent (-h) (hf i hi) x

end Erdos3.CircleFourier.IsometricCircleAction

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace X]
  [AddAction (ι → Circle) X] [ContinuousVAdd (ι → Circle) X]

def torusCoordinateAction (hact : ∀ t : ι → Circle, Isometry (fun x : X => t +ᵥ x))
    (i : ι) : IsometricCircleAction X where
  act t x := (Pi.single i t : ι → Circle) +ᵥ x
  zero_act x := by simp
  add_act t u x := by simp only [Pi.single_add, add_vadd]
  continuous_act := by
    have hs : Continuous (fun p : Circle × X => (Pi.single i p.1 : ι → Circle)) := by
      apply continuous_pi
      intro j
      by_cases h : j = i
      · subst j
        simpa only [Pi.single_eq_same] using (continuous_fst : Continuous (fun p : Circle × X => p.1))
      · simpa only [Pi.single_eq_of_ne h] using
          (continuous_const : Continuous (fun _p : Circle × X => (0 : Circle)))
    exact hs.vadd continuous_snd
  isometry_act t := hact (Pi.single i t)

omit [Fintype ι] in
theorem torusCoordinateAction_commutes
    (hact : ∀ t : ι → Circle, Isometry (fun x : X => t +ᵥ x)) (i j : ι) :
    (torusCoordinateAction hact i).Commutes (torusCoordinateAction hact j) := by
  intro t u x
  change (Pi.single i t : ι → Circle) +ᵥ ((Pi.single j u : ι → Circle) +ᵥ x) =
    (Pi.single j u : ι → Circle) +ᵥ ((Pi.single i t : ι → Circle) +ᵥ x)
  rw [← add_vadd, ← add_vadd, add_comm]

omit [PseudoMetricSpace X] [ContinuousVAdd (ι → Circle) X] in

theorem torus_character_of_coordinate_characters (f : X → ℂ) (n : ι → ℤ)
    (hf : ∀ (i : ι) (t : Circle) x,
      f ((Pi.single i t : ι → Circle) +ᵥ x) = character (n i • t) * f x)
    (t : ι → Circle) (x : X) :
    f (t +ᵥ x) = (∏ i, character (n i • t i)) * f x := by
  have hs (s : Finset ι) : ∀ x, f ((∑ i ∈ s, Pi.single i (t i) : ι → Circle) +ᵥ x) =
      (∏ i ∈ s, character (n i • t i)) * f x := by
    induction s using Finset.induction_on with
    | empty => intro x; simp
    | @insert i s hi ih =>
      intro x
      rw [Finset.sum_insert hi, add_vadd, hf, ih, Finset.prod_insert hi, mul_assoc]
  simpa only [Finset.univ_sum_single] using hs Finset.univ x

end Erdos3.CircleFourier

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NormalizedSpatialAmplitudeShift
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem rectangularLatticePoint_add_displacement {I : Type*} [Fintype I]
    (a S : I → ℝ) (x v : I → ℤ) :
    rectangularLatticePoint a S (x + v) - rectangularLatticePoint a S x =
      rectangularLatticePoint 0 S v := by
  funext i
  simp only [rectangularLatticePoint, Pi.sub_apply, Pi.add_apply, Pi.zero_apply,
    Int.cast_add]
  ring

theorem normalizedSpatialAmplitude_shift_le {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] (F : (I → ℝ) → E) {L : ℝ≥0}
    (hF : LipschitzWith L F) (a S : I → ℝ) (x v : I → ℤ) :
    ‖F (rectangularLatticePoint a S (x + v)) - F (rectangularLatticePoint a S x)‖ ≤
      L * ‖rectangularLatticePoint 0 S v‖ := by
  have h := hF.norm_sub_le (rectangularLatticePoint a S (x + v))
    (rectangularLatticePoint a S x)
  rwa [rectangularLatticePoint_add_displacement] at h

theorem normalizedSpatialAmplitude_shift_le_of_norm_le {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] (F : (I → ℝ) → E) {L : ℝ≥0}
    (hF : LipschitzWith L F) (a S : I → ℝ) (x v : I → ℤ)
    {r : ℝ} (hv : ‖rectangularLatticePoint 0 S v‖ ≤ r) :
    ‖F (rectangularLatticePoint a S (x + v)) - F (rectangularLatticePoint a S x)‖ ≤
      L * r :=
  (normalizedSpatialAmplitude_shift_le F hF a S x v).trans
    (mul_le_mul_of_nonneg_left hv L.coe_nonneg)

theorem normalizedSpatialRealAmplitude_cast_shift_le {I : Type*} [Fintype I]
    (F : (I → ℝ) → ℝ) {L : ℝ≥0} (hF : LipschitzWith L F)
    (a S : I → ℝ) (x v : I → ℤ) {r : ℝ}
    (hv : ‖rectangularLatticePoint 0 S v‖ ≤ r) :
    ‖(F (rectangularLatticePoint a S (x + v)) : ℂ) -
        (F (rectangularLatticePoint a S x) : ℂ)‖ ≤ L * r := by
  rw [← Complex.ofReal_sub, Complex.norm_real]
  exact normalizedSpatialAmplitude_shift_le_of_norm_le F hF a S x v hv

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LowWeightFibers
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

noncomputable def reweight {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (htotal : p.mean w = 1) : FiniteProbabilityWeights X where
  weight x := p.weight x * w x
  nonneg x := mul_nonneg (p.nonneg x) (hw x)
  total := htotal

theorem reweight_complexMean {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (htotal : p.mean w = 1) (F : X → ℂ) :
    (p.reweight w hw htotal).complexMean F = p.complexMean (fun x => (w x : ℂ) * F x) := by
  simp only [complexMean, reweight, Complex.ofReal_mul, mul_assoc]

theorem pi_reweight_complexMean {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] (p : ∀ j, FiniteProbabilityWeights (X j))
    (w : ∀ j, X j → ℝ) (hw : ∀ j x, 0 ≤ w j x) (htotal : ∀ j, (p j).mean (w j) = 1)
    (F : (∀ j, X j) → ℂ) :
    (pi (fun j => (p j).reweight (w j) (hw j) (htotal j))).complexMean F =
      (pi p).complexMean (fun x => ((∏ j, w j (x j) : ℝ) : ℂ) * F x) := by
  change (∑ x, ((∏ j, (p j).weight (x j) * w j (x j) : ℝ) : ℂ) * F x) =
    ∑ x, ((∏ j, (p j).weight (x j) : ℝ) : ℂ) * (((∏ j, w j (x j) : ℝ) : ℂ) * F x)
  simp only [Finset.prod_mul_distrib, Complex.ofReal_mul, mul_assoc]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped NNReal BigOperators

theorem finite_mean_div_self {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
    (f : X → ℝ) (hf : p.mean f ≠ 0) : p.mean (fun x => f x / p.mean f) = 1 := by
  unfold FiniteProbabilityWeights.mean
  simp only [← mul_div_assoc, ← Finset.sum_div]
  exact div_self hf

theorem normalized_weight_range {E : Type*} (w : E → ℝ) {B Z : ℝ}
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B) (hZ : 1 / 2 ≤ Z) (x : E) :
    0 ≤ w x / Z ∧ w x / Z ≤ 2 * B := by
  have hZ0 : 0 < Z := by linarith
  have hB : 0 ≤ B := (hw x).1.trans (hw x).2
  refine ⟨div_nonneg (hw x).1 hZ0.le, (div_le_iff₀ hZ0).mpr ?_⟩
  nlinarith [(hw x).2]

theorem normalized_weight_lipschitz {E : Type*} [PseudoMetricSpace E]
    (w : E → ℝ) {K : ℝ≥0} (hw : LipschitzWith K w) {Z : ℝ} (hZ : 1 / 2 ≤ Z) :
    LipschitzWith (2 * K) (fun x => w x / Z) := by
  have hZ0 : 0 < Z := by linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hZ0]
  have hxy := hw.dist_le_mul x y
  rw [Real.dist_eq] at hxy
  apply (div_le_iff₀ hZ0).mpr
  have hnonneg : 0 ≤ (K : ℝ) * dist x y := mul_nonneg K.coe_nonneg dist_nonneg
  simp only [NNReal.coe_mul, NNReal.coe_ofNat]
  nlinarith

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

noncomputable def lowWeightFibers {X R : Type*} [Fintype X] [Fintype R]
    (p : FiniteProbabilityWeights X) (F : X → R) (w : X → ℝ) (η : ℝ) : Finset R :=
  Finset.univ.filter (fun r => p.fiberMean F r w < η * (p.fiberLaw F).weight r)

theorem lowWeightFibers_weighted_mass {X R : Type*} [Fintype X] [Fintype R]
    (p : FiniteProbabilityWeights X) (F : X → R) (w : X → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    (∑ r ∈ p.lowWeightFibers F w η, p.fiberMean F r w) ≤ η := by
  calc
    _ ≤ ∑ r ∈ p.lowWeightFibers F w η, η * (p.fiberLaw F).weight r :=
      Finset.sum_le_sum (fun r hr => (Finset.mem_filter.mp hr).2.le)
    _ = η * (p.fiberLaw F).mass (p.lowWeightFibers F w η) := by rw [mass, Finset.mul_sum]
    _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((p.fiberLaw F).mass_le_one _) hη
    _ = η := mul_one _

theorem retained_fiber_weight_mean_ge {X R : Type*} [Fintype X] [Fintype R]
    (p : FiniteProbabilityWeights X) (F : X → R) (w : X → ℝ) (η : ℝ) (r : R)
    (hr : r ∉ p.lowWeightFibers F w η) (hbase : 0 < (p.fiberLaw F).weight r) :
    η ≤ p.fiberMean F r w / (p.fiberLaw F).weight r := by
  apply (le_div_iff₀ hbase).mpr
  apply le_of_not_gt
  intro h
  exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)

theorem reweight_fiberLaw_weight {X R : Type*} [Fintype X] [Fintype R]
    (p : FiniteProbabilityWeights X) (F : X → R) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmean : p.mean w = 1) (r : R) :
    ((p.reweight w hw hmean).fiberLaw F).weight r = p.fiberMean F r w := by
  unfold fiberLaw fiberMean mean reweight
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : F x = r <;> simp [hx]

theorem fiberLaw_mass_preimage {X R : Type*} [Fintype X] [Fintype R]
    (p : FiniteProbabilityWeights X) (F : X → R) (G : Finset R) :
    (p.fiberLaw F).mass G = p.mass (Finset.univ.filter (fun x => F x ∈ G)) := by
  unfold mass fiberLaw fiberMean mean
  simp only [Finset.sum_filter, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [eq_comm]

theorem reweight_lowWeightFibers_mass {X R : Type*} [Fintype X] [Fintype R]
    (p : FiniteProbabilityWeights X) (F : X → R) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmean : p.mean w = 1) {η : ℝ} (hη : 0 ≤ η) :
    (p.reweight w hw hmean).mass
      (Finset.univ.filter (fun x => F x ∈ p.lowWeightFibers F w η)) ≤ η := by
  rw [← fiberLaw_mass_preimage]
  unfold mass
  simp only [reweight_fiberLaw_weight]
  exact p.lowWeightFibers_weighted_mass F w hη

theorem norm_complexMean_remove_set_le_mass {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (G : Finset X) (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖p.complexMean f - p.complexMean (fun x => if x ∈ G then 0 else f x)‖ ≤ p.mass G := by
  rw [← p.mean_indicator G]
  apply p.norm_complexMean_sub_le
  intro x _
  by_cases hx : x ∈ G
  · simpa only [hx, ite_true, sub_zero] using hf x
  · simp only [hx, ite_false, sub_self, norm_zero, le_refl]

theorem reweight_remove_lowWeightFibers_error {X R : Type*} [Fintype X] [Fintype R]
    (p : FiniteProbabilityWeights X) (F : X → R) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmean : p.mean w = 1) {η : ℝ} (hη : 0 ≤ η)
    (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(p.reweight w hw hmean).complexMean f -
      (p.reweight w hw hmean).complexMean
        (fun x => if x ∈ Finset.univ.filter (fun y => F y ∈ p.lowWeightFibers F w η) then 0 else f x)‖ ≤ η :=
  ((p.reweight w hw hmean).norm_complexMean_remove_set_le_mass _ f hf).trans
    (p.reweight_lowWeightFibers_mass F w hw hmean hη)

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.FiniteProductBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem sigma_card_le_budget {α : Type*} [Fintype α] {κ : α → Type*}
    [∀ a, Fintype (κ a)] {p : ℝ} (hp : 0 ≤ p)
    (hα : (Fintype.card α : ℝ) ≤ p) (hκ : ∀ a, (Fintype.card (κ a) : ℝ) ≤ p) :
    (Fintype.card (Σ a, κ a) : ℝ) ≤ p ^ 2 := by
  classical
  calc
    _ = ∑ a, (Fintype.card (κ a) : ℝ) := by rw [Fintype.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _a : α, p := Finset.sum_le_sum (fun a _ => hκ a)
    _ = (Fintype.card α : ℝ) * p := by simp
    _ ≤ p * p := mul_le_mul_of_nonneg_right hα hp
    _ = p ^ 2 := by ring

theorem product_denominator_le_budget {α : Type*} [Fintype α] (m : α → ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hα : (Fintype.card α : ℝ) ≤ p)
    (hm : ∀ a, (m a : ℝ) ≤ Real.exp p) :
    ((∏ a, m a : ℕ) : ℝ) ≤ Real.exp (p ^ 2) := by
  classical
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _a : α, Real.exp p := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun index _ => hm index)
    _ = Real.exp ((Fintype.card α : ℝ) * p) := by rw [Finset.prod_const, Finset.card_univ, Real.exp_nat_mul]
    _ ≤ Real.exp (p ^ 2) := Real.exp_le_exp.mpr (by nlinarith)

theorem exists_finiteProductReconstruction_budget (C : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ p : ℝ, 0 ≤ p → (p ^ 2 + p + 1 + C) ^ C ≤ (p + N) ^ N := by
  let P : Polynomial ℕ := (Polynomial.X ^ 2 + Polynomial.X + 1 + Polynomial.C C) ^ C
  obtain ⟨N, hN, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨N, hN, ?_⟩
  intro p hp
  simpa [P, Polynomial.eval₂_add, Polynomial.eval₂_pow] using hbound p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ImageReconstructionLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def imageRepresentativeLogBudget (C : ℕ) (p : ℝ) : ℝ :=
  ((p + 2) ^ 4 + C) ^ C + (p + 2) ^ 2

def generalReconstructionLogBudget (C D E F Z : ℕ) (p : ℝ) : ℝ :=
  let q := p + imageRepresentativeLogBudget C p + 1
  p + (p + 2) ^ 18 + (p + 2) ^ 48 + (p + 2) ^ 24 +
    ((p + Z) ^ Z + 1) + (q + D + E) ^ E + (q + F) ^ F + 1

theorem generalReconstructionLogBudget_bounds (C D E F Z : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    let q := p + imageRepresentativeLogBudget C p + 1
    let r := generalReconstructionLogBudget C D E F Z p
    1 ≤ r ∧ p ≤ r ∧ (p + 2) ^ 18 ≤ r ∧ (p + 2) ^ 48 ≤ r ∧ (p + 2) ^ 24 ≤ r ∧
      (p + Z) ^ Z + 1 ≤ r ∧ (q + D + E) ^ E ≤ r ∧ (q + F) ^ F ≤ r := by
  have hq : 0 ≤ p + imageRepresentativeLogBudget C p + 1 := by
    dsimp [imageRepresentativeLogBudget]
    positivity
  have h18 : 0 ≤ (p + 2) ^ 18 := by positivity
  have h48 : 0 ≤ (p + 2) ^ 48 := by positivity
  have h24 : 0 ≤ (p + 2) ^ 24 := by positivity
  have hZ : 0 ≤ (p + Z) ^ Z + 1 := by positivity
  have hE : 0 ≤ (p + imageRepresentativeLogBudget C p + 1 + D + E) ^ E := by positivity
  have hF : 0 ≤ (p + imageRepresentativeLogBudget C p + 1 + F) ^ F := by positivity
  dsimp only [generalReconstructionLogBudget]
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem exists_generalReconstructionLogBudget_bound (C D E F Z : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ p : ℝ, 0 ≤ p →
      40 * generalReconstructionLogBudget C D E F Z p ≤ (p + N) ^ N := by
  let R : Polynomial ℕ := ((Polynomial.X + 2) ^ 4 + Polynomial.C C) ^ C + (Polynomial.X + 2) ^ 2
  let q : Polynomial ℕ := Polynomial.X + R + 1
  let P : Polynomial ℕ := 40 * (Polynomial.X + (Polynomial.X + 2) ^ 18 +
    (Polynomial.X + 2) ^ 48 + (Polynomial.X + 2) ^ 24 +
    ((Polynomial.X + Polynomial.C Z) ^ Z + 1) +
    (q + Polynomial.C D + Polynomial.C E) ^ E + (q + Polynomial.C F) ^ F + 1)
  obtain ⟨N, hN, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨N, hN, ?_⟩
  intro p hp
  have heq : P.eval₂ (Nat.castRingHom ℝ) p = 40 * generalReconstructionLogBudget C D E F Z p := by
    simp [P, q, R, generalReconstructionLogBudget, imageRepresentativeLogBudget,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow]
  rw [← heq]
  exact hbound p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ProductSectionSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [DecidableEq I] {X : I → Type*}

def productCoordinateMix (S : Finset I) (x y : ∀ i, X i) : ∀ i, X i :=
  fun i => if i ∈ S then x i else y i

theorem productCoordinateMix_self (S : Finset I) (x : ∀ i, X i) :
    productCoordinateMix S x x = x := by
  funext i
  simp [productCoordinateMix]

theorem productCoordinateMix_empty (x y : ∀ i, X i) :
    productCoordinateMix ∅ x y = y := by
  funext i
  simp [productCoordinateMix]

theorem productCoordinateMix_univ [Fintype I] (x y : ∀ i, X i) :
    productCoordinateMix Finset.univ x y = x := by
  funext i
  simp [productCoordinateMix]

theorem productCoordinateMix_swap (S : Finset I) (x y : ∀ i, X i) :
    productCoordinateMix S (productCoordinateMix S x y) (productCoordinateMix S y x) = x := by
  funext i
  by_cases hi : i ∈ S <;> simp [productCoordinateMix, hi]

theorem productCoordinateMix_comp (S T : Finset I) (x y z : ∀ i, X i) :
    productCoordinateMix T (productCoordinateMix S x y) z =
      productCoordinateMix (S ∩ T) x (productCoordinateMix T y z) := by
  funext i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [productCoordinateMix, hs, ht]

theorem productCoordinateMix_left (S : Finset I) (x y z : ∀ i, X i) :
    productCoordinateMix S (productCoordinateMix S x y) z = productCoordinateMix S x z := by
  funext i
  by_cases hi : i ∈ S <;> simp [productCoordinateMix, hi]

def productCoordinateSwap (S : Finset I) : ((∀ i, X i) × (∀ i, X i)) ≃
    ((∀ i, X i) × (∀ i, X i)) where
  toFun p := (productCoordinateMix S p.1 p.2, productCoordinateMix S p.2 p.1)
  invFun p := (productCoordinateMix S p.1 p.2, productCoordinateMix S p.2 p.1)
  left_inv p := by simp [productCoordinateMix_swap]
  right_inv p := by simp [productCoordinateMix_swap]

variable [Fintype I] [∀ i, Fintype (X i)]

theorem productCoordinateMix_weight (μ : ∀ i, FiniteProbabilityWeights (X i))
    (S : Finset I) (x y : ∀ i, X i) :
    (FiniteProbabilityWeights.pi μ).weight (productCoordinateMix S x y) *
      (FiniteProbabilityWeights.pi μ).weight (productCoordinateMix S y x) =
        (FiniteProbabilityWeights.pi μ).weight x * (FiniteProbabilityWeights.pi μ).weight y := by
  change (∏ i, (μ i).weight (productCoordinateMix S x y i)) *
      (∏ i, (μ i).weight (productCoordinateMix S y x i)) =
    (∏ i, (μ i).weight (x i)) * (∏ i, (μ i).weight (y i))
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [productCoordinateMix, hi, mul_comm]

end Erdos3

end

section

namespace Erdos3

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)]

theorem productCoordinateMix_weight_ne_zero (μ : ∀ i, FiniteProbabilityWeights (X i))
    (T : Finset I) (z x : ∀ i, X i)
    (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0)
    (hx : (FiniteProbabilityWeights.pi μ).weight x ≠ 0) :
    (FiniteProbabilityWeights.pi μ).weight (productCoordinateMix T z x) ≠ 0 := by
  have h := mul_ne_zero hz hx
  rw [← productCoordinateMix_weight μ T z x] at h
  exact (mul_ne_zero_iff.mp h).1

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteExcessMassCap
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

noncomputable def excessMass {X : Type*} [Fintype X]
    (p q : FiniteProbabilityWeights X) (C : ℝ) : ℝ :=
  ∑ x, max (q.weight x - C * p.weight x) 0

theorem excessMass_nonneg {X : Type*} [Fintype X]
    (p q : FiniteProbabilityWeights X) (C : ℝ) : 0 ≤ p.excessMass q C :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)

theorem mass_le_of_excessMass {X : Type*} [Fintype X]
    (p q : FiniteProbabilityWeights X) (C : ℝ) (G : Finset X) :
    q.mass G ≤ C * p.mass G + p.excessMass q C := by
  have h : q.mass G - C * p.mass G ≤ p.excessMass q C := by
    calc
      _ = ∑ x ∈ G, (q.weight x - C * p.weight x) := by
        simp only [mass, Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ ∑ x ∈ G, max (q.weight x - C * p.weight x) 0 :=
        Finset.sum_le_sum (fun _ _ => le_max_left _ _)
      _ ≤ p.excessMass q C := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
        (fun _ _ _ => le_max_right _ _)
  linarith

theorem excessMass_le_of_mass_le {X : Type*} [Fintype X]
    (p q : FiniteProbabilityWeights X) {C ε : ℝ}
    (h : ∀ G : Finset X, q.mass G ≤ C * p.mass G + ε) : p.excessMass q C ≤ ε := by
  let G := Finset.univ.filter (fun x => 0 < q.weight x - C * p.weight x)
  have he : p.excessMass q C = q.mass G - C * p.mass G := by
    have hsum : (∑ x, max (q.weight x - C * p.weight x) 0) =
        ∑ x ∈ G, (q.weight x - C * p.weight x) := by
      simp only [G, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : 0 < q.weight x - C * p.weight x
      · simp only [hx, ite_true, max_eq_left hx.le]
      · simp only [hx, ite_false, max_eq_right (le_of_not_gt hx)]
    rw [excessMass, hsum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [he]
  linarith [h G]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

theorem excessMass_antitone_cap {X : Type*} [Fintype X]
    (reference law : FiniteProbabilityWeights X) :
    Antitone (reference.excessMass law) := by
  intro C D hCD
  apply Finset.sum_le_sum
  intro x _
  exact max_le_max (sub_le_sub_left
    (mul_le_mul_of_nonneg_right hCD (reference.nonneg x)) _) le_rfl

theorem excessMass_max_one_le {X : Type*} [Fintype X]
    (reference law : FiniteProbabilityWeights X) (C : ℝ) :
    reference.excessMass law (max 1 C) ≤ reference.excessMass law C :=
  reference.excessMass_antitone_cap law (le_max_right _ _)

end Erdos3.FiniteProbabilityWeights

namespace Erdos3

theorem marginalCap_max_one_exp_bound {C p : ℝ} (hp : 0 ≤ p)
    (hC : C ≤ Real.exp p) :
    1 ≤ max 1 C ∧ max 1 C ≤ Real.exp p :=
  ⟨le_max_left _ _, max_le (Real.one_le_exp hp) hC⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AlgebraicMajorUniformExponent
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_algebraicMajor_uniform_exponent (d a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let B := (p + a) ^ a
      (((d + 1) ^ 2 + 3 : ℕ) : ℝ) * (B + 2) ≤ (p + C) ^ C ∧
        2 * (((d + 1) ^ 2 + 1 : ℕ) : ℝ) * B ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C a) ^ a
  let P := Polynomial.C ((d + 1) ^ 2 + 3) * (Q + 2) +
    2 * Polynomial.C ((d + 1) ^ 2 + 1) * Q
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  dsimp only
  have htotal :
      (((d + 1) ^ 2 + 3 : ℕ) : ℝ) * ((p + a) ^ a + 2) +
        2 * (((d + 1) ^ 2 + 1 : ℕ) : ℝ) * (p + a) ^ a ≤ (p + C) ^ C := by
    simpa [P, Q, X, Polynomial.eval₂_pow] using hbound p hp
  constructor
  · exact (le_add_of_nonneg_right (by positivity)).trans htotal
  · exact (le_add_of_nonneg_left (by positivity)).trans htotal

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LinearCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def linearCutoff (a : ℝ) (h : ℝ≥0) (t : ℝ) : ℝ :=
  max 0 (min 1 ((a + (h : ℝ) - t) / h))

theorem linearCutoff_range (a : ℝ) (h : ℝ≥0) (t : ℝ) :
    0 ≤ linearCutoff a h t ∧ linearCutoff a h t ≤ 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem linearCutoff_eq_one (a : ℝ) (h : ℝ≥0) (hh : 0 < h) {t : ℝ} (ht : t ≤ a) :
    linearCutoff a h t = 1 := by
  have hhR : (0 : ℝ) < h := hh
  have hfrac : (1 : ℝ) ≤ (a + (h : ℝ) - t) / h := (le_div_iff₀ hhR).mpr (by linarith)
  simp only [linearCutoff, min_eq_left hfrac, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

theorem linearCutoff_eq_zero (a : ℝ) (h : ℝ≥0) {t : ℝ} (ht : a + (h : ℝ) ≤ t) :
    linearCutoff a h t = 0 := by
  have hfrac : (a + (h : ℝ) - t) / h ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) h.coe_nonneg
  exact max_eq_left ((min_le_right _ _).trans hfrac)

theorem linearCutoff_mono_center {a b : ℝ} (hab : a ≤ b) (h : ℝ≥0) (t : ℝ) :
    linearCutoff a h t ≤ linearCutoff b h t := by
  apply max_le_max le_rfl
  apply min_le_min le_rfl
  exact div_le_div_of_nonneg_right (by linarith) h.coe_nonneg

theorem linearCutoff_lipschitz (a : ℝ) (h : ℝ≥0) (hh : 0 < h) :
    LipschitzWith h⁻¹ (linearCutoff a h) := by
  have hhR : (0 : ℝ) < h := hh
  have haff : LipschitzWith h⁻¹ (fun t : ℝ => (a + (h : ℝ) - t) / h) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, ← sub_div]
    have heq : (a + (h : ℝ) - x) - (a + (h : ℝ) - y) = -(x - y) := by ring
    rw [heq, abs_div, abs_neg, abs_of_pos hhR]
    simp only [NNReal.coe_inv]
    exact le_of_eq (by ring)
  exact (haff.const_min 1).const_max 0

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SpatialOutputChoice
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def spatialOutputScale {N : Type*} [Fintype N]
    (L : ℕ) (ρ ξ : ℝ) (W : N → ℝ) : ℝ := 1+(L : ℝ)*ρ+(∑ n, W n)*ρ/ξ

theorem spatialOutputScale_spec {N : Type*} [Fintype N]
    {L : ℕ} (hL : 0 < L) {ρ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ)
    (W : N → ℝ) (hW : ∀ n, 0 ≤ W n) :
    0 < spatialOutputScale L ρ ξ W ∧ 1 ≤ spatialOutputScale L ρ ξ W ∧
    ρ ≤ spatialOutputScale L ρ ξ W/L ∧
    ∀ n, W n*ρ ≤ ξ*spatialOutputScale L ρ ξ W := by
  have hs : 0 ≤ ∑ n, W n := Finset.sum_nonneg (fun n _ => hW n)
  have h1 : 1 ≤ spatialOutputScale L ρ ξ W := by
    unfold spatialOutputScale
    have ha : 0 ≤ (L : ℝ)*ρ := by positivity
    have hb : 0 ≤ (∑ n, W n)*ρ/ξ := by positivity
    linarith
  have hpart : (L : ℝ)*ρ ≤ spatialOutputScale L ρ ξ W := by
    unfold spatialOutputScale
    have hh : 0 ≤ (∑ n, W n)*ρ/ξ := by positivity
    linarith
  refine ⟨lt_of_lt_of_le zero_lt_one h1, h1, ?_, ?_⟩
  · apply (le_div_iff₀ (by exact_mod_cast hL : (0 : ℝ) < L)).mpr
    nlinarith
  · intro n
    have hsum : W n ≤ ∑ j, W j := Finset.single_le_sum (fun j _ => hW j) (Finset.mem_univ n)
    have hrest : (∑ j, W j)*ρ/ξ ≤ spatialOutputScale L ρ ξ W := by
      unfold spatialOutputScale
      have hh : 0 ≤ (L : ℝ)*ρ := by positivity
      linarith
    have hh := (div_le_iff₀ hξ).mp hrest
    nlinarith [mul_le_mul_of_nonneg_right hsum hρ.le]

theorem spatialOutputScale_log_bound {N : Type*} [Fintype N]
    (L : ℕ) {ρ ξ P : ℝ} (hρ : 0 ≤ ρ) (hξ : 0 < ξ) (hP : 0 ≤ P)
    (W : N → ℝ) (hW0 : ∀ n, 0 ≤ W n) (hW : ∀ n, W n ≤ Real.exp P)
    (hL : (L : ℝ) ≤ Real.exp P) (hρP : ρ ≤ Real.exp P) (hξP : ξ⁻¹ ≤ Real.exp P) :
    spatialOutputScale L ρ ξ W ≤ Real.exp (Fintype.card N+3*P+3) := by
  have hs0 : 0 ≤ ∑ n, W n := Finset.sum_nonneg (fun n _ => hW0 n)
  have hs : (∑ n, W n) ≤ Real.exp (Fintype.card N+P) := by
    calc
      _ ≤ ∑ _n : N, Real.exp P := Finset.sum_le_sum (fun n _ => hW n)
      _ = (Fintype.card N : ℝ)*Real.exp P := by simp
      _ ≤ Real.exp (Fintype.card N : ℝ)*Real.exp P := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (Fintype.card N : ℝ)]
      _ = _ := (Real.exp_add _ _).symm
  have ht : (∑ n, W n)*ρ/ξ ≤ Real.exp (Fintype.card N+3*P) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp (Fintype.card N+P)*Real.exp P*Real.exp P := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hl : (L : ℝ)*ρ ≤ Real.exp (Fintype.card N+3*P) := by
    calc
      _ ≤ Real.exp P*Real.exp P := mul_le_mul hL hρP hρ (Real.exp_pos _).le
      _ = Real.exp (2*P) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card N)])
  have hone : 1 ≤ Real.exp (Fintype.card N+3*P) := Real.one_le_exp_iff.mpr (by positivity)
  have h3 : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  calc
    _ ≤ 3*Real.exp (Fintype.card N+3*P) := by unfold spatialOutputScale; linarith
    _ ≤ Real.exp 3*Real.exp (Fintype.card N+3*P) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_comm]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AmplificationFinalCostGrowth
noncomputable section
namespace OAI

section

open Filter

namespace Erdos3

def amplificationGain (κ H₀ : ℝ) : ℕ → ℝ
  | 0 => H₀
  | j + 1 => κ * amplificationGain κ H₀ j ^ 2

theorem amplificationGain_closed {κ : ℝ} (hκ : κ ≠ 0) (H₀ : ℝ) (j : ℕ) :
    amplificationGain κ H₀ j = κ⁻¹ * (κ * H₀) ^ (2 ^ j) := by
  induction j with
  | zero => simp [amplificationGain, hκ]
  | succ j ih =>
    rw [amplificationGain, ih, show (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 from pow_succ 2 j,
      pow_mul]
    field_simp

theorem amplificationGain_pos {κ H₀ : ℝ} (hκ : 0 < κ) (hH : 0 < H₀) (j : ℕ) :
    0 < amplificationGain κ H₀ j := by
  rw [amplificationGain_closed hκ.ne']
  positivity

theorem amplificationGain_tendsto {κ H₀ : ℝ} (hκ : 0 < κ) (hH : 1 < κ * H₀) :
    Tendsto (amplificationGain κ H₀) atTop atTop := by
  have hpow : Tendsto (fun j : ℕ ↦ (2 : ℕ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h := ((tendsto_pow_atTop_atTop_of_one_lt hH).comp hpow).const_mul_atTop
    (inv_pos.mpr hκ)
  have heq : amplificationGain κ H₀ = fun j ↦ κ⁻¹ * (κ * H₀) ^ (2 ^ j) :=
    funext (amplificationGain_closed hκ.ne' H₀)
  simpa only [heq, Function.comp_apply] using h

theorem exists_amplificationGain_mul_ge_one {κ H₀ a : ℝ}
    (hκ : 0 < κ) (hH : 1 < κ * H₀) (ha : 0 < a) :
    ∃ j : ℕ, 1 ≤ amplificationGain κ H₀ j * a := by
  obtain ⟨j, hj⟩ := ((amplificationGain_tendsto hκ hH).eventually
    (eventually_ge_atTop (1 / a))).exists
  exact ⟨j, (div_le_iff₀ ha).mp hj⟩

def amplificationResource (p : ℝ) (D K : ℕ) : ℕ → ℝ
  | 0 => (2 + p) ^ D
  | j + 1 => (2 + amplificationResource p D K j) ^ K

theorem amplificationResource_ge_two {p : ℝ} {D K : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (j : ℕ) :
    2 ≤ amplificationResource p D K j := by
  induction j with
  | zero =>
    change 2 ≤ (2 + p) ^ D
    have h := pow_le_pow_right₀ (show 1 ≤ 2 + p by linarith) hD
    simp only [pow_one] at h
    linarith
  | succ j ih =>
    change 2 ≤ (2 + amplificationResource p D K j) ^ K
    have h := pow_le_pow_right₀ (show 1 ≤ 2 + amplificationResource p D K j by linarith) hK
    simp only [pow_one] at h
    linarith

theorem amplificationResource_room {x : ℝ} (hx : 0 ≤ x) (E : ℕ) :
    x + (2 + x) ^ E ≤ (2 + x) ^ (E + 1) := by
  have hp : 1 ≤ (2 + x) ^ E := one_le_pow₀ (by linarith)
  rw [pow_succ]
  nlinarith

theorem log_amplificationResource_le {p : ℝ} {D K : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 2 ≤ K) (j : ℕ) :
    Real.log (amplificationResource p D K j) ≤
      (K : ℝ) ^ j * (D * Real.log (2 + p) + 2 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKreal : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hmain : ∀ j : ℕ, Real.log (amplificationResource p D K j) + 2 * Real.log 2 ≤
      (K : ℝ) ^ j * (D * Real.log (2 + p) + 2 * Real.log 2) := by
    intro j
    induction j with
    | zero => simp [amplificationResource, Real.log_pow]
    | succ j ih =>
      have hx := amplificationResource_ge_two hp hD (by omega : 1 ≤ K) j
      have hlog : Real.log (2 + amplificationResource p D K j) ≤
          Real.log (amplificationResource p D K j) + Real.log 2 := by
        calc
          _ ≤ Real.log (amplificationResource p D K j * 2) :=
            Real.log_le_log (by linarith) (by linarith)
          _ = _ := Real.log_mul (by linarith) (by norm_num)
      have hstep : Real.log (amplificationResource p D K (j + 1)) =
          K * Real.log (2 + amplificationResource p D K j) := by
        rw [amplificationResource, Real.log_pow]
      rw [hstep, pow_succ]
      have hlogK := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ K by positivity)
      have hihK := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ K by positivity)
      nlinarith
  exact (by linarith [hmain j])

end Erdos3

end

section

namespace Erdos3

theorem pow_log_exchange {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (t : ℝ) :
    b ^ (t * Real.log p) = p ^ (t * Real.log b) := by
  rw [Real.rpow_def_of_pos hb, Real.rpow_def_of_pos hp]
  congr 1
  ring

theorem pow_floor_log_le {b p t : ℝ} (hb : 1 < b) (hp : 1 ≤ p) (ht : 0 ≤ t) :
    b ^ ⌊t * Real.log p⌋₊ ≤ p ^ (t * Real.log b) := by
  rw [← pow_log_exchange (by linarith : 0 < b) (by linarith : 0 < p) t,
    ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hb.le
  exact Nat.floor_le (mul_nonneg ht (Real.log_nonneg hp))

theorem div_le_pow_floor_log {b p t : ℝ} (hb : 1 < b) (hp : 0 < p) :
    p ^ (t * Real.log b) / b ≤ b ^ ⌊t * Real.log p⌋₊ := by
  have hb0 : 0 < b := by linarith
  apply (div_le_iff₀ hb0).mpr
  calc
    p ^ (t * Real.log b) = b ^ (t * Real.log p) := (pow_log_exchange hb0 hp t).symm
    _ ≤ b ^ ((⌊t * Real.log p⌋₊ : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le hb.le (Nat.lt_floor_add_one _).le
    _ = b ^ ⌊t * Real.log p⌋₊ * b := by
      rw [Real.rpow_add hb0, Real.rpow_one, Real.rpow_natCast]

noncomputable def levelCoefficient (K : ℝ) : ℝ := 1 / (4 * Real.log K)

noncomputable def gainExponent (K : ℝ) : ℝ := levelCoefficient K * Real.log 2

noncomputable def potentialExponent (K : ℝ) : ℝ := 1 - gainExponent K / 2

theorem levelCoefficient_pos {K : ℝ} (hK : 1 < K) : 0 < levelCoefficient K := by
  unfold levelCoefficient
  exact one_div_pos.mpr (mul_pos (by norm_num) (Real.log_pos hK))

theorem levelCoefficient_mul_log {K : ℝ} (hK : 1 < K) :
    levelCoefficient K * Real.log K = 1 / 4 := by
  unfold levelCoefficient
  have hlog : Real.log K ≠ 0 := (Real.log_pos hK).ne'
  field_simp

theorem gainExponent_pos_le_quarter {K : ℝ} (hK : 2 ≤ K) :
    0 < gainExponent K ∧ gainExponent K ≤ 1 / 4 := by
  have hK1 : 1 < K := by linarith
  have ht := levelCoefficient_pos hK1
  constructor
  · exact mul_pos ht (Real.log_pos (by norm_num))
  · have hlog : Real.log 2 ≤ Real.log K := Real.log_le_log (by norm_num) hK
    have h := mul_le_mul_of_nonneg_left hlog ht.le
    rwa [levelCoefficient_mul_log hK1] at h

theorem potentialExponent_bounds {K : ℝ} (hK : 2 ≤ K) :
    1 / 4 < potentialExponent K ∧ potentialExponent K < 1 ∧
      potentialExponent K + gainExponent K - 1 = gainExponent K / 2 := by
  obtain ⟨hν0, hν1⟩ := gainExponent_pos_le_quarter hK
  unfold potentialExponent
  constructor
  · linarith
  constructor
  · linarith
  · ring

theorem resource_base_at_selected_level {K p : ℝ} (hK : 1 < K) (hp : 1 ≤ p) :
    K ^ ⌊levelCoefficient K * Real.log p⌋₊ ≤ p ^ (1 / 4 : ℝ) := by
  have h := pow_floor_log_le hK hp (levelCoefficient_pos hK).le
  rwa [levelCoefficient_mul_log hK] at h

theorem gain_base_at_selected_level {K p : ℝ} (hK : 1 < K) (hp : 1 ≤ p) :
    p ^ gainExponent K / 2 ≤ (2 : ℝ) ^ ⌊levelCoefficient K * Real.log p⌋₊ ∧
      (2 : ℝ) ^ ⌊levelCoefficient K * Real.log p⌋₊ ≤ p ^ gainExponent K := by
  constructor
  · exact div_le_pow_floor_log (by norm_num) (by linarith)
  · exact pow_floor_log_le (by norm_num) hp (levelCoefficient_pos hK).le

end Erdos3

end

section

namespace Erdos3

theorem amplificationResource_add_two_le_succ {p : ℝ} {D K : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (j : ℕ) :
    amplificationResource p D K j + 2 ≤ amplificationResource p D K (j + 1) := by
  have hj := amplificationResource_ge_two hp hD hK j
  have hpow := pow_le_pow_right₀
    (show 1 ≤ 2 + amplificationResource p D K j by linarith) hK
  simpa only [pow_one, amplificationResource, add_comm] using hpow

theorem amplificationResource_strictMono {p : ℝ} {D K : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) :
    StrictMono (amplificationResource p D K) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h := amplificationResource_add_two_le_succ hp hD hK j
  linarith

theorem amplificationResource_monotone {p : ℝ} {D K : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) :
    Monotone (amplificationResource p D K) :=
  (amplificationResource_strictMono hp hD hK).monotone

theorem amplificationResource_zero_le {p : ℝ} {D K : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (j : ℕ) :
    amplificationResource p D K 0 ≤ amplificationResource p D K j :=
  amplificationResource_monotone hp hD hK (Nat.zero_le j)

theorem amplificationResource_parameter_le_zero {p : ℝ} {D K : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) : p ≤ amplificationResource p D K 0 := by
  have hpow := pow_le_pow_right₀ (show 1 ≤ 2 + p by linarith) hD
  simp only [pow_one] at hpow
  change p ≤ (2 + p) ^ D
  linarith

theorem amplificationResource_parameter_le {p : ℝ} {D K : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (j : ℕ) :
    p ≤ amplificationResource p D K j :=
  (amplificationResource_parameter_le_zero hp hD).trans
    (amplificationResource_zero_le hp hD hK j)

theorem amplificationResource_max_threshold_le {p b : ℝ} {D K : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K)
    (hb : b ≤ amplificationResource p D K 0) (j : ℕ) :
    max b 2 ≤ amplificationResource p D K j :=
  max_le (hb.trans (amplificationResource_zero_le hp hD hK j))
    (amplificationResource_ge_two hp hD hK j)

theorem amplificationResource_max_nat_threshold_le {p : ℝ} {D K n₀ : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K)
    (hn₀ : (n₀ : ℝ) ≤ amplificationResource p D K 0) (j : ℕ) :
    max (n₀ : ℝ) 2 ≤ amplificationResource p D K j :=
  amplificationResource_max_threshold_le hp hD hK hn₀ j

end Erdos3

end

section

namespace Erdos3

theorem amplificationFinalCost_one_le {p : ℝ} {D K : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (E j : ℕ) :
    1 ≤ (2 + amplificationResource p D K j) ^ E := by
  apply one_le_pow₀
  have h := amplificationResource_ge_two hp hD hK j
  linarith

theorem amplificationFinalCost_add_two_le {p : ℝ} {D K E : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (hE : 1 ≤ E) (j : ℕ) :
    amplificationResource p D K j + 2 ≤ (2 + amplificationResource p D K j) ^ E := by
  have h := amplificationResource_ge_two hp hD hK j
  have hpow := pow_le_pow_right₀
    (show 1 ≤ 2 + amplificationResource p D K j by linarith) hE
  simpa only [pow_one, add_comm] using hpow

theorem amplificationFinalCost_resource_le {p : ℝ} {D K E : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (hE : 1 ≤ E) (j : ℕ) :
    amplificationResource p D K j ≤ (2 + amplificationResource p D K j) ^ E := by
  have h := amplificationFinalCost_add_two_le hp hD hK hE j
  linarith

theorem amplificationFinalCost_pos {p : ℝ} {D K : ℕ}
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (E j : ℕ) :
    0 < (2 + amplificationResource p D K j) ^ E :=
  zero_lt_one.trans_le (amplificationFinalCost_one_le hp hD hK E j)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CRTConfigurationTorus
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def crtConfigurationEquiv {J : Type*} [Fintype J] (N : J → ℕ)
    (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) :
    (ZMod (∏ j, N j) × ZMod (∏ j, N j)) ≃+ ((t : J × Bool) → ZMod (N t.1)) where
  toFun z t := if t.2 then ZMod.prodEquivPi N hN z.2 t.1 else ZMod.prodEquivPi N hN z.1 t.1
  invFun w := ((ZMod.prodEquivPi N hN).symm (fun j => w (j, false)),
    (ZMod.prodEquivPi N hN).symm (fun j => w (j, true)))
  left_inv z := by
    apply Prod.ext
    · change (ZMod.prodEquivPi N hN).symm (ZMod.prodEquivPi N hN z.1) = z.1
      exact (ZMod.prodEquivPi N hN).symm_apply_apply z.1
    · change (ZMod.prodEquivPi N hN).symm (ZMod.prodEquivPi N hN z.2) = z.2
      exact (ZMod.prodEquivPi N hN).symm_apply_apply z.2
  right_inv w := by
    funext ⟨j, b⟩
    cases b
    · change ZMod.prodEquivPi N hN ((ZMod.prodEquivPi N hN).symm (fun j => w (j, false))) j = _
      exact congrFun ((ZMod.prodEquivPi N hN).apply_symm_apply _) j
    · change ZMod.prodEquivPi N hN ((ZMod.prodEquivPi N hN).symm (fun j => w (j, true))) j = _
      exact congrFun ((ZMod.prodEquivPi N hN).apply_symm_apply _) j
  map_add' z v := by
    funext ⟨j, b⟩
    cases b
    · change ZMod.prodEquivPi N hN (z.1 + v.1) j = _
      exact congrFun (map_add (ZMod.prodEquivPi N hN) z.1 v.1) j
    · change ZMod.prodEquivPi N hN (z.2 + v.2) j = _
      exact congrFun (map_add (ZMod.prodEquivPi N hN) z.2 v.2) j

noncomputable def crtConfigurationTorus {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) :
    (ZMod (∏ j, N j) × ZMod (∏ j, N j)) →+ ((J × Bool) → UnitAddCircle) where
  toFun z t := ZMod.toAddCircle (crtConfigurationEquiv N hN z t)
  map_zero' := by ext t; simp
  map_add' z v := by ext t; simp

theorem crt_configuration_expect {J : Type*} [Fintype J] [DecidableEq J] (N : J → ℕ)
    [∀ j, NeZero (N j)] [NeZero (∏ j, N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))
    (f : ((t : J × Bool) → ZMod (N t.1)) → ℝ) :
    (𝔼 z : ZMod (∏ j, N j) × ZMod (∏ j, N j), f (crtConfigurationEquiv N hN z)) = 𝔼 w, f w :=
  Fintype.expect_equiv (crtConfigurationEquiv N hN).toEquiv _ _ (fun _ => rfl)

noncomputable def crtConfigurationCharacter {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) (frequency : J × Bool → ℤ) :
    AddChar (ZMod (∏ j, N j) × ZMod (∏ j, N j)) ℂ where
  toFun z := ∏ t, CircleFourier.character (frequency t • crtConfigurationTorus N hN z t)
  map_zero_eq_one' := by simp
  map_add_eq_mul' z v := by
    simp only [map_add, Pi.add_apply, smul_add, CircleFourier.character_add, Finset.prod_mul_distrib]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.LowDensityAmplification
noncomputable section
namespace OAI

section

namespace Erdos3

open Filter

def LowDensityThreshold (H a : ℝ) : Prop := 0 < a ∧ H ^ 2 * a ≤ 1

theorem exists_low_density_discount {H₀ : ℝ} (hH : 1 < H₀) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ 1 ≤ κ ^ 2 * H₀ := by
  have hH0 : 0 < H₀ := by linarith
  have hs := Real.sq_sqrt hH0.le
  have hs0 := Real.sqrt_pos.mpr hH0
  have hs1 : 1 < Real.sqrt H₀ := by nlinarith
  refine ⟨(Real.sqrt H₀)⁻¹, inv_pos.mpr hs0, (inv_lt_one₀ hs0).mpr hs1, ?_⟩
  have hid : (Real.sqrt H₀)⁻¹ ^ 2 * H₀ = 1 := by
    calc
      _ = (Real.sqrt H₀)⁻¹ ^ 2 * (Real.sqrt H₀) ^ 2 := by rw [hs]
      _ = 1 := by field_simp
  exact hid.ge

theorem LowDensityThreshold.raw_target_lt_one {H a : ℝ}
    (h : LowDensityThreshold H a) (hH : 1 < H) : H * a < 1 := by
  have hHa : 0 < H * a := mul_pos (by linarith) h.1
  have hstrict := mul_lt_mul_of_pos_right hH hHa
  nlinarith [h.2]

theorem LowDensityThreshold.mul_of_next {κ H a : ℝ}
    (h : LowDensityThreshold (κ * H ^ 2) a) (hH : 1 < H) (hκH : 1 ≤ κ ^ 2 * H) :
    LowDensityThreshold H (H * a) := by
  refine ⟨mul_pos (by linarith) h.1, ?_⟩
  have hscale := mul_le_mul_of_nonneg_right hκH
    (mul_nonneg (pow_nonneg (by linarith : 0 ≤ H) 3) h.1.le)
  have hid : (κ ^ 2 * H) * (H ^ 3 * a) = (κ * H ^ 2) ^ 2 * a := by ring
  rw [hid] at hscale
  have hlast := hscale.trans h.2
  nlinarith

theorem LowDensityThreshold.of_next {κ H a : ℝ}
    (h : LowDensityThreshold (κ * H ^ 2) a) (hH : 1 < H) (hκH : 1 ≤ κ ^ 2 * H) :
    LowDensityThreshold H a ∧ a ≤ H * a := by
  have hmul := h.mul_of_next hH hκH
  have hmono : a ≤ H * a := by nlinarith [h.1]
  exact ⟨⟨h.1, (mul_le_mul_of_nonneg_left hmono (sq_nonneg H)).trans hmul.2⟩, hmono⟩

theorem amplificationGain_low_density_parameters {κ H₀ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hH : 1 < H₀) (hκH : 1 ≤ κ ^ 2 * H₀) (j : ℕ) :
    1 < amplificationGain κ H₀ j ∧ 1 ≤ κ ^ 2 * amplificationGain κ H₀ j := by
  induction j with
  | zero => exact ⟨hH, hκH⟩
  | succ j ih =>
    let H := amplificationGain κ H₀ j
    have hH0 : 0 < H := by dsimp only [H]; linarith [ih.1]
    have hkk : κ ^ 2 < κ := by nlinarith
    have hκH' : 1 < κ * H :=
      ih.2.trans_lt (mul_lt_mul_of_pos_right hkk hH0)
    have hgrow : H < κ * H ^ 2 := by
      have h := mul_lt_mul_of_pos_right hκH' hH0
      nlinarith
    constructor
    · exact ih.1.trans hgrow
    · exact ih.2.trans (mul_le_mul_of_nonneg_left hgrow.le (sq_nonneg κ))

theorem low_density_amplification_calls {κ H₀ a : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hH : 1 < H₀) (hκH : 1 ≤ κ ^ 2 * H₀)
    (j : ℕ) (ha : LowDensityThreshold (amplificationGain κ H₀ (j + 1)) a) :
    let H := amplificationGain κ H₀ j
    LowDensityThreshold H a ∧ LowDensityThreshold H (H * a) ∧
      a ≤ H * a ∧ H * (H * a) < 1 := by
  obtain ⟨hHj, hκHj⟩ := amplificationGain_low_density_parameters hκ hκ1 hH hκH j
  have hfirst := ha.of_next hHj hκHj
  have hsecond := ha.mul_of_next hHj hκHj
  exact ⟨hfirst.1, hsecond, hfirst.2, hsecond.raw_target_lt_one hHj⟩

theorem log_amplificationGain_le {κ H₀ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hH : 0 < H₀) (j : ℕ) :
    Real.log (amplificationGain κ H₀ j) ≤ (2 : ℝ) ^ j * Real.log H₀ := by
  induction j with
  | zero => simp [amplificationGain]
  | succ j ih =>
    have hpos := amplificationGain_pos hκ hH j
    have hlogκ : Real.log κ ≤ 0 := Real.log_nonpos hκ.le hκ1
    rw [amplificationGain, Real.log_mul hκ.ne' (pow_ne_zero _ hpos.ne'),
      Real.log_pow, pow_succ]
    push_cast
    linarith

theorem log_gain_at_selected_level_le {κ H₀ K p : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hH : 1 ≤ H₀) (hK : 1 < K) (hp : 1 ≤ p) :
    Real.log (amplificationGain κ H₀ ⌊levelCoefficient K * Real.log p⌋₊) ≤
      p ^ gainExponent K * Real.log H₀ := by
  exact (log_amplificationGain_le hκ hκ1 (by linarith) _).trans
    (mul_le_mul_of_nonneg_right (gain_base_at_selected_level hK hp).2 (Real.log_nonneg hH))

theorem eventually_low_density_at_selected_level {κ H₀ K : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hH : 1 ≤ H₀) (hK : 2 ≤ K) :
    ∀ᶠ p : ℝ in atTop,
      LowDensityThreshold (amplificationGain κ H₀ ⌊levelCoefficient K * Real.log p⌋₊)
        (Real.exp (-p)) := by
  obtain ⟨hν, hνq⟩ := gainExponent_pos_le_quarter hK
  have hν1 : gainExponent K < 1 := by linarith
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr hν1)).eventually_ge_atTop (2 * Real.log H₀)
  filter_upwards [hpow, eventually_ge_atTop (1 : ℝ)] with p hpow hp
  have hp0 : 0 < p := by linarith
  have hlog := log_gain_at_selected_level_le (K := K) hκ hκ1 hH (by linarith) hp
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hp0.le (gainExponent K))
  have hid : p ^ (1 - gainExponent K) * p ^ gainExponent K = p := by
    rw [← Real.rpow_add hp0, sub_add_cancel, Real.rpow_one]
  rw [hid] at hmul
  let H := amplificationGain κ H₀ ⌊levelCoefficient K * Real.log p⌋₊
  have hH0 : 0 < H := amplificationGain_pos hκ (by linarith) _
  have hlogbound : 2 * Real.log H - p ≤ 0 := by dsimp only [H]; linarith
  refine ⟨Real.exp_pos _, ?_⟩
  change H ^ 2 * Real.exp (-p) ≤ 1
  calc
    H ^ 2 * Real.exp (-p) = Real.exp (2 * Real.log H - p) := by
      rw [Real.exp_sub, show 2 * Real.log H = Real.log H + Real.log H by ring,
        Real.exp_add, Real.exp_log hH0, Real.exp_neg]
      ring
    _ ≤ 1 := Real.exp_le_one_iff.mpr hlogbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FinitePushforwardComplexWeights
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {U T : Type*} [Fintype U] [Fintype T]

noncomputable def finitePushforward (p : FiniteProbabilityWeights U) (f : U → T) :
    FiniteProbabilityWeights T := by
  classical
  refine ⟨fun t => ∑ u, if f u = t then p.weight u else 0, ?_, ?_⟩
  · intro t
    exact Finset.sum_nonneg (fun u _ => by split <;> simp_all only [p.nonneg, le_refl])
  · rw [Finset.sum_comm]
    simpa using p.total

theorem mean_finitePushforward (p : FiniteProbabilityWeights U) (f : U → T) (g : T → ℝ) :
    (p.finitePushforward f).mean g = p.mean (fun u => g (f u)) := by
  classical
  simp only [mean, finitePushforward, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp only [ite_mul, zero_mul]
  simp

theorem uniform_finitePushforward_mean [Nonempty U] (f : U → T) (g : T → ℝ) :
    ((uniform U).finitePushforward f).mean g = 𝔼 u, g (f u) := by
  rw [mean_finitePushforward, uniform_mean]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {U T : Type*} [Fintype U] [Fintype T]

theorem complexMean_finitePushforward (p : FiniteProbabilityWeights U)
    (f : U → T) (g : T → ℂ) :
    (p.finitePushforward f).complexMean g = p.complexMean (fun u => g (f u)) := by
  classical
  simp only [complexMean, finitePushforward, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp only [apply_ite, Complex.ofReal_zero, ite_mul, zero_mul]
  simp

theorem finitePushforward_pos_iff (p : FiniteProbabilityWeights U)
    (f : U → T) (t : T) :
    0 < (p.finitePushforward f).weight t ↔ ∃ u, f u = t ∧ 0 < p.weight u := by
  classical
  change 0 < (∑ u, if f u = t then p.weight u else 0) ↔ _
  rw [Finset.sum_pos_iff_of_nonneg (fun u _ =>
    ite_nonneg (p.nonneg u) (le_refl 0))]
  constructor
  · rintro ⟨u, _, hu⟩
    by_cases he : f u = t
    · exact ⟨u, he, by simpa only [he, ite_true] using hu⟩
    · simp only [he, ite_false, lt_self_iff_false] at hu
  · rintro ⟨u, he, hu⟩
    exact ⟨u, Finset.mem_univ _, by simpa only [he, ite_true] using hu⟩

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealFiniteZeroExtension
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def zeroExtendFinset {X : Type*} (S : Finset X) (f : X → ℂ) (x : X) : ℂ := by
  classical
  exact if x ∈ S then f x else 0

theorem expect_finset_subtype {X : Type*} (S : Finset X) (f : X → ℂ) :
    (𝔼 x : S, f x.val) = 𝔼 x ∈ S, f x := by
  rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Fintype.card_coe,
    Finset.sum_coe_sort]

theorem expect_zeroExtendFinset {X : Type*} (A S : Finset X) (hSA : S ⊆ A) (f : X → ℂ) :
    (𝔼 x ∈ A, zeroExtendFinset S f x) =
      ((S.card : ℂ) / (A.card : ℂ)) * (𝔼 x ∈ S, f x) := by
  classical
  rw [Finset.expect_eq_sum_div_card]
  simp only [zeroExtendFinset, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSA]
  rw [← Finset.card_mul_expect S f]
  ring

theorem norm_expect_zeroExtendFinset {X : Type*} (A S : Finset X) (hSA : S ⊆ A) (f : X → ℂ) :
    ‖𝔼 x ∈ A, zeroExtendFinset S f x‖ =
      ((S.card : ℝ) / (A.card : ℝ)) * ‖𝔼 x ∈ S, f x‖ := by
  rw [expect_zeroExtendFinset A S hSA f, norm_mul, norm_div,
    Complex.norm_natCast, Complex.norm_natCast]

theorem zeroExtendFinset_mul_left {X : Type*} (S : Finset X) (f g : X → ℂ) (x : X) :
    f x * zeroExtendFinset S g x = zeroExtendFinset S (fun x => f x * g x) x := by
  classical
  by_cases hx : x ∈ S <;> simp [zeroExtendFinset, hx]

theorem zeroExtendFinset_mul_star {X : Type*} [DecidableEq X] (S T : Finset X) (f g : X → ℂ) (x : X) :
    zeroExtendFinset S f x * star (zeroExtendFinset T g x) =
      zeroExtendFinset (S ∩ T) (fun x => f x * star (g x)) x := by
  classical
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [zeroExtendFinset, hs, ht]

theorem zeroExtendFinset_norm_le_one {X : Type*} (S : Finset X) (f : X → ℂ)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ 1) (x : X) : ‖zeroExtendFinset S f x‖ ≤ 1 := by
  classical
  by_cases hx : x ∈ S
  · simpa [zeroExtendFinset, hx] using hf x hx
  · simp [zeroExtendFinset, hx]

end Erdos3

end

section

namespace Erdos3

open scoped Classical

noncomputable def realZeroExtendFinset {X : Type*} (S : Finset X) (f : X → ℝ) (x : X) : ℝ :=
  if x ∈ S then f x else 0

theorem realZeroExtendFinset_on {X : Type*} (S : Finset X) (f : X → ℝ)
    {x : X} (hx : x ∈ S) : realZeroExtendFinset S f x = f x := by
  simp only [realZeroExtendFinset, ite_eq_left hx]

theorem realZeroExtendFinset_off {X : Type*} (S : Finset X) (f : X → ℝ)
    {x : X} (hx : x ∉ S) : realZeroExtendFinset S f x = 0 := by
  simp only [realZeroExtendFinset, ite_eq_right hx]

theorem realZeroExtendFinset_unit {X : Type*} (S : Finset X) (f : X → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) (x : X) :
    0 ≤ realZeroExtendFinset S f x ∧ realZeroExtendFinset S f x ≤ 1 := by
  by_cases hx : x ∈ S
  · simpa only [realZeroExtendFinset_on S f hx] using hf x hx
  · simp only [realZeroExtendFinset_off S f hx, le_refl, zero_le_one, and_self]

theorem realZeroExtendFinset_eq_complex_re {X : Type*} (S : Finset X) (f : X → ℂ) :
    realZeroExtendFinset S (fun x => (f x).re) = fun x => (zeroExtendFinset S f x).re := by
  funext x
  by_cases hx : x ∈ S <;> simp [realZeroExtendFinset, zeroExtendFinset, hx]

theorem realZeroExtendFinset_mul {X : Type*} (S : Finset X) (f g : X → ℝ) :
    realZeroExtendFinset S (fun x => f x * g x) =
      fun x => f x * realZeroExtendFinset S g x := by
  funext x
  by_cases hx : x ∈ S <;> simp [realZeroExtendFinset, hx]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.TranslatedPartialPeriodicGridIntegrability
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

variable {C J : Type*} [Fintype C] [Fintype J]

theorem partialPeriodicIntegerGrid_integrable (q : ℕ) [NeZero q]
    (f : (J → ZMod q) → ((C → ℝ) × (J → ℝ)) → ℂ)
    (hf : ∀ r, Continuous (f r))
    (T : J → ℝ) (hT : ∀ j, 0 < T j) (R : ℝ)
    (hsupport : ∀ r x, R < ‖x‖ → f r x = 0) :
    Integrable (fun c : C → ℝ =>
      (∑' k : J → ℤ, f (fun j => (k j : ZMod q))
        (c, fun j => (k j : ℝ) / T j)) / ((∏ j, T j : ℝ) : ℂ)) := by
  have hzero (c : C → ℝ) (k : J → ℤ)
      (hk : k ∉ rectangularWeightIndices 0 T R) :
      f (fun j => (k j : ZMod q)) (c, fun j => (k j : ℝ) / T j) = 0 := by
    have h := rectangularWeight_zero_off_indices
      (fun z => ‖f (fun j => (k j : ZMod q)) (c, z)‖) 0 T hT
      (fun z hz => by
        rw [hsupport _ _ (hz.trans_le (norm_snd_le (c, z))), norm_zero]) k hk
    change ‖f (fun j => (k j : ZMod q))
      (c, fun j => ((k j : ℝ) - 0) / T j)‖ = 0 at h
    simpa only [sub_zero] using norm_eq_zero.mp h
  have hsection (k : J → ℤ) : Integrable (fun c : C → ℝ =>
      f (fun j => (k j : ZMod q)) (c, fun j => (k j : ℝ) / T j)) := by
    apply compactBox_complex_integrable _
      ((hf _).comp (continuous_id.prodMk continuous_const)) R
    intro c hc
    exact hsupport _ _ (hc.trans_le (norm_fst_le (c, fun j => (k j : ℝ) / T j)))
  have heq : (fun c : C → ℝ => ∑' k : J → ℤ,
      f (fun j => (k j : ZMod q)) (c, fun j => (k j : ℝ) / T j)) =
      (fun c => ∑ k ∈ rectangularWeightIndices 0 T R,
        f (fun j => (k j : ZMod q)) (c, fun j => (k j : ℝ) / T j)) := by
    funext c
    exact tsum_eq_sum (hzero c)
  have hsum := integrable_finsetSum (rectangularWeightIndices 0 T R)
    (fun k _ => hsection k)
  rw [← heq] at hsum
  exact hsum.div_const _

theorem partialPeriodicResidueIntegral_integrable (q : ℕ) [NeZero q]
    (f : (J → ZMod q) → ((C → ℝ) × (J → ℝ)) → ℂ)
    (hf : ∀ r, Continuous (f r)) (R : ℝ)
    (hsupport : ∀ r x, R < ‖x‖ → f r x = 0) :
    Integrable (fun c : C → ℝ => 𝔼 r : J → ZMod q, ∫ z, f r (c, z)) := by
  have hfull (r : J → ZMod q) :
      Integrable (f r) ((volume : Measure (C → ℝ)).prod volume) := by
    apply (hf r).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : (C → ℝ) × (J → ℝ)) R)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hn
    exact hx (hsupport r x hn)
  simp only [Finset.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ (fun r _ => (hfull r).integral_prod_left)).div_const _

theorem integral_partialPeriodicGrid_sub_reference (q : ℕ) [NeZero q]
    (f : (J → ZMod q) → ((C → ℝ) × (J → ℝ)) → ℂ)
    (hf : ∀ r, Continuous (f r))
    (T : J → ℝ) (hT : ∀ j, 0 < T j) (R : ℝ)
    (hsupport : ∀ r x, R < ‖x‖ → f r x = 0) :
    (∫ c : C → ℝ,
      (∑' k : J → ℤ, f (fun j => (k j : ZMod q))
        (c, fun j => (k j : ℝ) / T j)) / ((∏ j, T j : ℝ) : ℂ) -
      𝔼 r : J → ZMod q, ∫ z, f r (c, z)) =
    (∫ c : C → ℝ,
      (∑' k : J → ℤ, f (fun j => (k j : ZMod q))
        (c, fun j => (k j : ℝ) / T j)) / ((∏ j, T j : ℝ) : ℂ)) -
      ∫ c : C → ℝ, 𝔼 r : J → ZMod q, ∫ z, f r (c, z) :=
  integral_sub (partialPeriodicIntegerGrid_integrable q f hf T hT R hsupport)
    (partialPeriodicResidueIntegral_integrable q f hf R hsupport)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

variable {C J : Type*} [Fintype C] [Fintype J]

theorem translatedPartialPeriodicIntegerGrid_integrable (q : ℕ) [NeZero q]
    (f : (J → ZMod q) → ((C → ℝ) × (J → ℝ)) → ℂ)
    (hf : ∀ r, Continuous (f r))
    (center T : J → ℝ) (hT : ∀ j, 0 < T j) (R : ℝ)
    (hsupport : ∀ r x, R < ‖x‖ → f r x = 0) :
    Integrable (fun c : C → ℝ =>
      (∑' k : J → ℤ, f (fun j => (k j : ZMod q))
        (c, fun j => ((k j : ℝ) - center j) / T j)) / ((∏ j, T j : ℝ) : ℂ)) := by
  have hzero (c : C → ℝ) (k : J → ℤ)
      (hk : k ∉ rectangularWeightIndices center T R) :
      f (fun j => (k j : ZMod q)) (c, fun j => ((k j : ℝ) - center j) / T j) = 0 := by
    have h := rectangularWeight_zero_off_indices
      (fun z => ‖f (fun j => (k j : ZMod q)) (c, z)‖) center T hT
      (fun z hz => by
        rw [hsupport _ _ (hz.trans_le (norm_snd_le (c, z))), norm_zero]) k hk
    change ‖f (fun j => (k j : ZMod q))
      (c, fun j => ((k j : ℝ) - center j) / T j)‖ = 0 at h
    exact norm_eq_zero.mp h
  have hsection (k : J → ℤ) : Integrable (fun c : C → ℝ =>
      f (fun j => (k j : ZMod q)) (c, fun j => ((k j : ℝ) - center j) / T j)) := by
    apply compactBox_complex_integrable _
      ((hf _).comp (continuous_id.prodMk continuous_const)) R
    intro c hc
    exact hsupport _ _ (hc.trans_le (norm_fst_le (c, fun j => ((k j : ℝ) - center j) / T j)))
  have heq : (fun c : C → ℝ => ∑' k : J → ℤ,
      f (fun j => (k j : ZMod q)) (c, fun j => ((k j : ℝ) - center j) / T j)) =
      (fun c => ∑ k ∈ rectangularWeightIndices center T R,
        f (fun j => (k j : ZMod q)) (c, fun j => ((k j : ℝ) - center j) / T j)) := by
    funext c
    exact tsum_eq_sum (hzero c)
  have hsum := integrable_finsetSum (rectangularWeightIndices center T R)
    (fun k _ => hsection k)
  rw [← heq] at hsum
  exact hsum.div_const _

theorem integral_translatedPartialPeriodicGrid_sub_reference (q : ℕ) [NeZero q]
    (f : (J → ZMod q) → ((C → ℝ) × (J → ℝ)) → ℂ)
    (hf : ∀ r, Continuous (f r))
    (center T : J → ℝ) (hT : ∀ j, 0 < T j) (R : ℝ)
    (hsupport : ∀ r x, R < ‖x‖ → f r x = 0) :
    (∫ c : C → ℝ,
      (∑' k : J → ℤ, f (fun j => (k j : ZMod q))
        (c, fun j => ((k j : ℝ) - center j) / T j)) / ((∏ j, T j : ℝ) : ℂ) -
      𝔼 r : J → ZMod q, ∫ z, f r (c, z)) =
    (∫ c : C → ℝ,
      (∑' k : J → ℤ, f (fun j => (k j : ZMod q))
        (c, fun j => ((k j : ℝ) - center j) / T j)) / ((∏ j, T j : ℝ) : ℂ)) -
      ∫ c : C → ℝ, 𝔼 r : J → ZMod q, ∫ z, f r (c, z) :=
  integral_sub (translatedPartialPeriodicIntegerGrid_integrable q f hf center T hT R hsupport)
    (partialPeriodicResidueIntegral_integrable q f hf R hsupport)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.FrequencyGridIntervals
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def frequencyGridInterval (M : ℕ) (center radius : ℝ) : Finset (Fin M) :=
  Finset.univ.filter (fun k => |(k.val : ℝ) - center| ≤ radius)

theorem frequencyGridInterval_card (M : ℕ) (center : ℝ) {radius : ℝ} (hr : 0 ≤ radius) :
    ((frequencyGridInterval M center radius).card : ℝ) ≤ 2 * radius + 1 := by
  classical
  let A := frequencyGridInterval M center radius
  have hinj : Function.Injective (fun k : Fin M => (k.val : ℤ)) := by
    intro x y h
    exact Fin.ext (Int.ofNat_inj.mp h)
  have hc := card_integer_set_le_diameter_add_one (A.image (fun k => (k.val : ℤ)))
    (by positivity : (0 : ℝ) ≤ 2 * radius) (by
      intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hi' := abs_le.mp (Finset.mem_filter.mp hi).2
      have hj' := abs_le.mp (Finset.mem_filter.mp hj).2
      push_cast
      rw [abs_le]
      constructor <;> linarith)
  simpa only [Finset.card_image_of_injective _ hinj] using hc

theorem scaled_grid_approximation {M : ℕ} (hM : 0 < M) (k : Fin M) (a : ℤ) (d : ℕ)
    {E H : ℝ} (hclose : |(k.val : ℝ) / M - (a : ℝ) / d| ≤ E) (hE : M * E ≤ H) :
    |(k.val : ℝ) - M * ((a : ℝ) / d)| ≤ H := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have he : (k.val : ℝ) - M * ((a : ℝ) / d) =
      (M : ℝ) * ((k.val : ℝ) / M - (a : ℝ) / d) := by field_simp
  rw [he, abs_mul, abs_of_pos hM']
  exact (mul_le_mul_of_nonneg_left hclose hM'.le).trans hE

theorem grid_approximation_numerator_bound {M Q H d : ℕ} (hM : 0 < M)
    (hd : 0 < d) (hdQ : d ≤ Q) (k : Fin M) (a : ℤ)
    (hclose : |(k.val : ℝ) - M * ((a : ℝ) / d)| ≤ H) :
    |a| ≤ (Q : ℤ) * (H + 1) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdQ' : (d : ℝ) ≤ Q := by exact_mod_cast hdQ
  have hk : (k.val : ℝ) < M := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hmH : (H : ℝ) ≤ M * H := le_mul_of_one_le_left hH hM'
  obtain ⟨hl, hu⟩ := abs_le.mp hclose
  have hquot : |(a : ℝ) / d| ≤ H + 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_div, abs_of_pos hd'] at hquot
  have ha := (div_le_iff₀ hd').mp hquot
  have hbound : |(a : ℝ)| ≤ (Q : ℝ) * (H + 1) :=
    ha.trans (by nlinarith)
  exact_mod_cast hbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.IndependentPhaseCoefficients
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators
open CircleFourier

theorem independent_phase_coefficient {B : Type*} [Fintype B] [DecidableEq B]
    {Ω : B → Type*} [∀ b, Fintype (Ω b)] (p : ∀ b, FiniteProbabilityWeights (Ω b))
    (F : ∀ b, Ω b → CircleFourier.Circle) (shift : CircleFourier.Circle) :
    (FiniteProbabilityWeights.pi p).complexMean (fun x => character (shift + ∑ b, F b (x b))) =
      character shift * ∏ b, (p b).complexMean (fun x => character (F b x)) := by
  simp only [character_add, character_fintype_sum]
  rw [FiniteProbabilityWeights.complexMean_mul_left]
  congr 1
  exact FiniteProbabilityWeights.complexMean_pi_product p (fun b x => character (F b x))

theorem norm_independent_phase_coefficient {B : Type*} [Fintype B] [DecidableEq B]
    {Ω : B → Type*} [∀ b, Fintype (Ω b)] (p : ∀ b, FiniteProbabilityWeights (Ω b))
    (F : ∀ b, Ω b → CircleFourier.Circle) (shift : CircleFourier.Circle) :
    ‖(FiniteProbabilityWeights.pi p).complexMean (fun x => character (shift + ∑ b, F b (x b)))‖ =
      ∏ b, ‖(p b).complexMean (fun x => character (F b x))‖ := by
  rw [independent_phase_coefficient, norm_mul, norm_character, one_mul, norm_prod]

theorem norm_product_coefficients_le {B : Type*} [Fintype B] (c : B → ℂ) {ζ : ℝ}
    (h : ∀ b, ‖c b‖ ≤ ζ) : ‖∏ b, c b‖ ≤ ζ ^ Fintype.card B := by
  classical
  rw [norm_prod]
  calc
    _ ≤ ∏ _b : B, ζ :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun index _ => h index)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.RationalGridMajorSet
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def rationalGridMajorSet (M Q H : ℕ) : Finset (Fin M) :=
  (Finset.range (Q + 1)).biUnion fun d =>
    (Finset.Icc (-(Q * (H + 1) : ℤ)) (Q * (H + 1) : ℤ)).biUnion fun a =>
      frequencyGridInterval M ((M : ℝ) * ((a : ℝ) / d)) H

theorem mem_rationalGridMajorSet {M Q H d : ℕ} (hM : 0 < M) (hd : 0 < d) (hdQ : d ≤ Q)
    (k : Fin M) (a : ℤ) (hclose : |(k.val : ℝ) - M * ((a : ℝ) / d)| ≤ H) :
    k ∈ rationalGridMajorSet M Q H := by
  classical
  have ha := grid_approximation_numerator_bound hM hd hdQ k a hclose
  unfold rationalGridMajorSet
  apply Finset.mem_biUnion.mpr
  refine ⟨d, Finset.mem_range.mpr (by omega), Finset.mem_biUnion.mpr ?_⟩
  refine ⟨a, Finset.mem_Icc.mpr (abs_le.mp ha), ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclose⟩

theorem integerSymmetricInterval_card (B : ℕ) :
    (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
  rw [Int.card_Icc]
  omega

theorem rationalGridMajorSet_card (M Q H : ℕ) :
    ((rationalGridMajorSet M Q H).card : ℝ) ≤
      (Q + 1 : ℝ) * (2 * Q * (H + 1) + 1) * (2 * H + 1) := by
  classical
  let A := Finset.Icc (-(Q * (H + 1) : ℤ)) (Q * (H + 1) : ℤ)
  have hA : (A.card : ℝ) = 2 * Q * (H + 1) + 1 := by
    have h := integerSymmetricInterval_card (Q * (H + 1))
    dsimp only [A]
    norm_cast at h ⊢
    simpa only [Nat.mul_assoc] using h
  have hd (d : ℕ) :
      ((A.biUnion fun a => frequencyGridInterval M ((M : ℝ) * ((a : ℝ) / d)) H).card : ℝ) ≤
        (2 * Q * (H + 1) + 1) * (2 * H + 1) := by
    calc
      _ ≤ ∑ a ∈ A, ((frequencyGridInterval M ((M : ℝ) * ((a : ℝ) / d)) H).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ A, (2 * (H : ℝ) + 1) :=
        Finset.sum_le_sum (fun a _ => frequencyGridInterval_card M _ (Nat.cast_nonneg H))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hA]
  unfold rationalGridMajorSet
  calc
    _ ≤ ∑ d ∈ Finset.range (Q + 1),
        ((A.biUnion fun a => frequencyGridInterval M ((M : ℝ) * ((a : ℝ) / d)) H).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ Finset.range (Q + 1), ((2 * (Q : ℝ) * (H + 1) + 1) * (2 * H + 1)) :=
      Finset.sum_le_sum (fun d _ => hd d)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

noncomputable def rationalGridMajorBox (J : Type*) [Fintype J] [DecidableEq J]
    (M Q H : ℕ) : Finset (J → Fin M) :=
  Fintype.piFinset (fun _ => rationalGridMajorSet M Q H)

theorem rationalGridMajorBox_card (J : Type*) [Fintype J] [DecidableEq J] (M Q H : ℕ) :
    ((rationalGridMajorBox J M Q H).card : ℝ) ≤
      ((Q + 1 : ℝ) * (2 * Q * (H + 1) + 1) * (2 * H + 1)) ^ Fintype.card J := by
  classical
  unfold rationalGridMajorBox
  rw [Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (rationalGridMajorSet_card M Q H) _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.PolynomialSpectrumAccuracy
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem product_spectrumTail_levels {B K : Type*} [Fintype B] [Fintype K] [DecidableEq K]
    (c : B → K → ℂ) (S : ℕ → Finset K) (ζ : ℕ → ℝ) (n : ℕ)
    (hζ : ∀ i ≤ n, 0 ≤ ζ i)
    (hsmall : ∀ i ≤ n, ∀ b k, k ∉ S i → ‖c b k‖ ≤ ζ i) :
    spectrumTail (S 0) (fun k => ‖∏ b, c b k‖) ≤
      (∑ i ∈ Finset.range n, (S (i + 1)).card * (ζ i) ^ Fintype.card B) +
        Fintype.card K * (ζ n) ^ Fintype.card B := by
  apply spectrumTail_finite_levels S _ (fun _ => norm_nonneg _) _ n
    (fun i hi => pow_nonneg (hζ i hi) _)
  intro i hi k hk
  exact norm_product_coefficients_le _ (fun b => hsmall i hi b k hk)

theorem product_spectrum_truncation_levels {B K : Type*} [Fintype B] [Fintype K] [DecidableEq K]
    (c : B → K → ℂ) (ψ : K → ℂ) (hψ : ∀ k, ‖ψ k‖ ≤ 1)
    (S : ℕ → Finset K) (ζ : ℕ → ℝ) (n : ℕ)
    (hζ : ∀ i ≤ n, 0 ≤ ζ i)
    (hsmall : ∀ i ≤ n, ∀ b k, k ∉ S i → ‖c b k‖ ≤ ζ i) :
    ‖(∑ k, (∏ b, c b k) * ψ k) - ∑ k ∈ S 0, (∏ b, c b k) * ψ k‖ ≤
      (∑ i ∈ Finset.range n, (S (i + 1)).card * (ζ i) ^ Fintype.card B) +
        Fintype.card K * (ζ n) ^ Fintype.card B :=
  (finite_series_truncation_le (S 0) _ ψ hψ).trans
    (product_spectrumTail_levels c S ζ n hζ hsmall)

theorem product_spectrumTail_geometric {B K : Type*} [Fintype B] [Fintype K] [DecidableEq K]
    (c : B → K → ℂ) (S : ℕ → Finset K) (ζ : ℕ → ℝ) (n : ℕ)
    (hζ : ∀ i ≤ n, 0 ≤ ζ i)
    (hsmall : ∀ i ≤ n, ∀ b k, k ∉ S i → ‖c b k‖ ≤ ζ i)
    {C : ℝ} (hC : 0 ≤ C)
    (hlevel : ∀ i < n, (S (i + 1)).card * (ζ i) ^ Fintype.card B ≤ C * (1 / 2 : ℝ) ^ i) :
    spectrumTail (S 0) (fun k => ‖∏ b, c b k‖) ≤
      2 * C + Fintype.card K * (ζ n) ^ Fintype.card B := by
  apply spectrumTail_finite_geometric S _ (fun _ => norm_nonneg _) _ n
    (fun i hi => pow_nonneg (hζ i hi) _) _ hC hlevel
  intro i hi k hk
  exact norm_product_coefficients_le _ (fun b => hsmall i hi b k hk)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem dyadic_power_ratio {a b : ℕ} (hab : a + 1 ≤ b) (i : ℕ) :
    (2 : ℝ) ^ (a * i) / 2 ^ (b * i) ≤ (1 / 2 : ℝ) ^ i := by
  rw [one_div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  simpa only [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right i hab

theorem dyadic_level_mass_bound {a b i : ℕ} {C ζ count : ℝ}
    (hab : a + 1 ≤ b) (hC : 0 ≤ C) (hζ : 0 ≤ ζ)
    (hcount : count ≤ C * ((2 : ℝ) ^ a) ^ i) :
    count * (ζ / 2 ^ i) ^ b ≤ (C * ζ ^ b) * (1 / 2 : ℝ) ^ i := by
  calc
    _ ≤ (C * ((2 : ℝ) ^ a) ^ i) * (ζ / 2 ^ i) ^ b :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = (C * ζ ^ b) * ((2 : ℝ) ^ (a * i) / 2 ^ (b * i)) := by
      rw [div_pow, ← pow_mul, ← pow_mul]
      rw [Nat.mul_comm i b]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (dyadic_power_ratio hab i) (by positivity)

theorem product_spectrumTail_dyadic {B K : Type*} [Fintype B] [Fintype K] [DecidableEq K]
    (c : B → K → ℂ) (S : ℕ → Finset K) (n a : ℕ) {C ζ : ℝ}
    (hC : 0 ≤ C) (hζ : 0 ≤ ζ) (hab : a + 1 ≤ Fintype.card B)
    (hcount : ∀ i < n, ((S (i + 1)).card : ℝ) ≤ C * ((2 : ℝ) ^ a) ^ i)
    (hsmall : ∀ i ≤ n, ∀ b k, k ∉ S i → ‖c b k‖ ≤ ζ / 2 ^ i) :
    spectrumTail (S 0) (fun k => ‖∏ b, c b k‖) ≤
      2 * (C * ζ ^ Fintype.card B) + Fintype.card K * (ζ / 2 ^ n) ^ Fintype.card B := by
  apply product_spectrumTail_geometric c S (fun i => ζ / 2 ^ i) n
    (fun _ _ => by positivity) hsmall (by positivity)
  intro i hi
  exact dyadic_level_mass_bound hab hC hζ (hcount i hi)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem cutoff_power_mass_bound {N T δ ζ : ℝ} {p b : ℕ}
    (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hδζ : δ ≤ ζ) (hpb : p ≤ b)
    (hcutoff : N * δ ^ p ≤ T) : N * δ ^ b ≤ T * ζ ^ (b - p) := by
  have he : δ ^ b = δ ^ p * δ ^ (b - p) := by
    rw [← pow_add, Nat.add_sub_of_le hpb]
  rw [he, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hcutoff (pow_nonneg hδ _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ hδζ _) hT)

theorem dyadic_polynomial_count_factor (A ζ : ℝ) (a i : ℕ) :
    A * ((2 : ℝ) ^ (i + 1) / ζ) ^ a = (A * (2 / ζ) ^ a) * ((2 : ℝ) ^ a) ^ i := by
  simp only [pow_succ', mul_pow, div_pow, ← pow_mul]
  rw [Nat.mul_comm i a]
  ring

theorem polynomial_bias_mass_factor {A ζ : ℝ} {a b : ℕ}
    (hζ : 0 < ζ) (hab : a ≤ b) :
    (A * (2 / ζ) ^ a) * ζ ^ b = A * 2 ^ a * ζ ^ (b - a) := by
  rw [div_pow, pow_sub₀ ζ hζ.ne' hab]
  ring

theorem product_spectrumTail_polynomial_cutoff {B K : Type*}
    [Fintype B] [Fintype K] [DecidableEq K]
    (c : B → K → ℂ) (S : ℕ → Finset K) (n a p : ℕ) {A T ζ : ℝ}
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hζ : 0 < ζ)
    (hab : a + 1 ≤ Fintype.card B) (hpb : p ≤ Fintype.card B)
    (hcount : ∀ i < n, ((S (i + 1)).card : ℝ) ≤ A * (2 ^ (i + 1) / ζ) ^ a)
    (hsmall : ∀ i ≤ n, ∀ b k, k ∉ S i → ‖c b k‖ ≤ ζ / 2 ^ i)
    (hcutoff : (Fintype.card K : ℝ) * (ζ / 2 ^ n) ^ p ≤ T) :
    spectrumTail (S 0) (fun k => ‖∏ b, c b k‖) ≤
      2 * A * 2 ^ a * ζ ^ (Fintype.card B - a) + T * ζ ^ (Fintype.card B - p) := by
  have hc : ∀ i < n, ((S (i + 1)).card : ℝ) ≤
      (A * (2 / ζ) ^ a) * ((2 : ℝ) ^ a) ^ i := by
    intro i hi
    rw [← dyadic_polynomial_count_factor]
    exact hcount i hi
  have ht := product_spectrumTail_dyadic c S n a (by positivity) hζ.le hab hc hsmall
  rw [polynomial_bias_mass_factor hζ (by omega)] at ht
  have hδ : ζ / 2 ^ n ≤ ζ := by
    exact div_le_self hζ.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hb := cutoff_power_mass_bound hT (by positivity) hδ hpb hcutoff
  exact ht.trans (by nlinarith only [hb])

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_spectrum_retained_level {A T ε : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hε : 0 < ε) (a : ℕ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧ (2 * A * 2 ^ a + T) * ζ ≤ ε := by
  let C := 2 * A * 2 ^ a + T
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let ζ := min 1 (ε / (C + 1))
  have hζ : 0 < ζ := lt_min (by norm_num) (div_pos hε (by linarith))
  refine ⟨ζ, hζ, min_le_left _ _, ?_⟩
  change C * ζ ≤ ε
  calc
    _ ≤ (C + 1) * ζ := mul_le_mul_of_nonneg_right (by linarith) hζ.le
    _ ≤ (C + 1) * (ε / (C + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    _ = ε := by field_simp

theorem product_spectrumTail_le_accuracy {B K : Type*}
    [Fintype B] [Fintype K] [DecidableEq K]
    (c : B → K → ℂ) (S : ℕ → Finset K) (n a p : ℕ) {A T ζ ε : ℝ}
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hab : a + 1 ≤ Fintype.card B) (hpb : p + 1 ≤ Fintype.card B)
    (hcount : ∀ i < n, ((S (i + 1)).card : ℝ) ≤ A * (2 ^ (i + 1) / ζ) ^ a)
    (hsmall : ∀ i ≤ n, ∀ b k, k ∉ S i → ‖c b k‖ ≤ ζ / 2 ^ i)
    (hcutoff : (Fintype.card K : ℝ) * (ζ / 2 ^ n) ^ p ≤ T)
    (haccuracy : (2 * A * 2 ^ a + T) * ζ ≤ ε) :
    spectrumTail (S 0) (fun k => ‖∏ b, c b k‖) ≤ ε := by
  have ht := product_spectrumTail_polynomial_cutoff c S n a p hA hT hζ hab (by omega)
    hcount hsmall hcutoff
  have ha : ζ ^ (Fintype.card B - a) ≤ ζ :=
    pow_le_of_le_one hζ.le hζ1 (by omega)
  have hp : ζ ^ (Fintype.card B - p) ≤ ζ :=
    pow_le_of_le_one hζ.le hζ1 (by omega)
  apply ht.trans
  calc
    _ ≤ 2 * A * 2 ^ a * ζ + T * ζ := by gcongr
    _ = (2 * A * 2 ^ a + T) * ζ := by ring
    _ ≤ ε := haccuracy

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialGridCover
noncomputable section
namespace OAI

section

namespace Erdos3

theorem inverse_power_mono {A B ζ : ℝ} {a b : ℕ}
    (hB : 0 ≤ B) (hAB : A ≤ B) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hab : a ≤ b) :
    A / ζ ^ a ≤ B / ζ ^ b := by
  exact div_le_div₀ hB hAB (pow_pos hζ _)
    (pow_le_pow_of_le_one hζ.le hζ1 hab)

theorem one_le_inverse_power {C ζ : ℝ} (hC : 1 ≤ C) (hζ : 0 < ζ)
    (hζ1 : ζ ≤ 1) (r : ℕ) : 1 ≤ C / ζ ^ r := by
  apply (le_div_iff₀ (pow_pos hζ r)).mpr
  simpa only [one_mul] using (pow_le_one₀ hζ.le hζ1 : ζ ^ r ≤ 1).trans hC

noncomputable def polynomialGridCover (J : Type*) [Fintype J] [DecidableEq J]
    (M : ℕ) (C : ℝ) (r : ℕ) (ζ : ℝ) : Finset (J → Fin M) :=
  rationalGridMajorBox J M ⌈C / ζ ^ r⌉₊ ⌈C / ζ ^ r⌉₊

theorem rationalGridMajorBox_ceil_card (J : Type*) [Fintype J] [DecidableEq J]
    (M : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    ((rationalGridMajorBox J M ⌈X⌉₊ ⌈X⌉₊).card : ℝ) ≤
      (195 * X ^ 4) ^ Fintype.card J := by
  have hX0 : 0 ≤ X := by linarith
  have hQ0 : (0 : ℝ) ≤ ⌈X⌉₊ := Nat.cast_nonneg _
  have hQ : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one hX0
    linarith
  have hQ1 : (⌈X⌉₊ : ℝ) + 1 ≤ 3 * X := by linarith
  have hp := mul_le_mul hQ hQ1 (by positivity : 0 ≤ (⌈X⌉₊ : ℝ) + 1) (by positivity)
  have hm : 2 * (⌈X⌉₊ : ℝ) * (⌈X⌉₊ + 1) + 1 ≤ 13 * X ^ 2 := by
    nlinarith [sq_nonneg (X - 1)]
  have hr : 2 * (⌈X⌉₊ : ℝ) + 1 ≤ 5 * X := by linarith
  have hbase : ((⌈X⌉₊ : ℝ) + 1) * (2 * ⌈X⌉₊ * (⌈X⌉₊ + 1) + 1) *
      (2 * ⌈X⌉₊ + 1) ≤ 195 * X ^ 4 := by
    calc
      _ ≤ (3 * X) * (13 * X ^ 2) * (5 * X) := by gcongr
      _ = _ := by ring
  exact (rationalGridMajorBox_card J M ⌈X⌉₊ ⌈X⌉₊).trans
    (pow_le_pow_left₀ (by positivity) hbase _)

theorem polynomialGridCover_card (J : Type*) [Fintype J] [DecidableEq J]
    (M : ℕ) {C ζ : ℝ} (r : ℕ) (hC : 1 ≤ C) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    ((polynomialGridCover J M C r ζ).card : ℝ) ≤
      (195 * C ^ 4) ^ Fintype.card J / ζ ^ (4 * r * Fintype.card J) := by
  have h := rationalGridMajorBox_ceil_card J M (one_le_inverse_power hC hζ hζ1 r)
  unfold polynomialGridCover
  apply h.trans_eq
  simp only [div_pow, ← mul_div_assoc, ← pow_mul]
  rw [Nat.mul_comm r 4]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LengthDyadicCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_length_dyadic_cutoff {C L ζ : ℝ} {c : ℕ}
    (hC : 0 < C) (hζ : 0 < ζ) (hc : 0 < c) (hstart : C / ζ ^ c ≤ L) :
    ∃ n : ℕ, (∀ i ≤ n, C / (ζ / 2 ^ i) ^ c ≤ L) ∧
      L * (ζ / 2 ^ n) ^ c ≤ 2 ^ c * C := by
  have hpow : 0 < ζ ^ c := pow_pos hζ _
  have hstart' : C ≤ L * ζ ^ c := (div_le_iff₀ hpow).mp hstart
  have hx : 1 ≤ L * ζ ^ c / C := (le_div_iff₀ hC).mpr (by simpa)
  have hy : (1 : ℝ) < 2 ^ c := one_lt_pow₀ (by norm_num) (by omega)
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hx hy
  have hswitch (i : ℕ) : ((2 : ℝ) ^ c) ^ i = (2 ^ i) ^ c := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm c i]
  refine ⟨n, ?_, ?_⟩
  · intro i hi
    have hi' : ((2 : ℝ) ^ c) ^ i ≤ L * ζ ^ c / C :=
      (pow_le_pow_right₀ hy.le hi).trans hn
    have hi'' : C * (2 ^ i) ^ c ≤ L * ζ ^ c := by
      have hh := (le_div_iff₀ hC).mp hi'
      rw [hswitch] at hh
      linarith only [hh]
    rw [div_pow]
    apply (div_le_iff₀ (div_pos hpow (by positivity))).mpr
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ i) ^ c)).mpr
    exact hi''
  · have hh := (div_lt_iff₀ hC).mp hn'
    rw [pow_succ, hswitch] at hh
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ n) ^ c)).mpr
    nlinarith only [hh]

theorem length_cutoff_mass_bound {N V L C δ : ℝ} {c t : ℕ}
    (hV : 0 ≤ V) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hsize : N ≤ V * L ^ t) (hcutoff : L * δ ^ c ≤ C) :
    N * δ ^ (c * t) ≤ V * C ^ t := by
  calc
    _ ≤ (V * L ^ t) * δ ^ (c * t) :=
      mul_le_mul_of_nonneg_right hsize (pow_nonneg hδ _)
    _ = V * (L * δ ^ c) ^ t := by rw [mul_pow, pow_mul]; ring
    _ ≤ V * C ^ t := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hL (pow_nonneg hδ _)) hcutoff t) hV

theorem length_small_grid_bound {N V L C ζ : ℝ} {c t : ℕ}
    (hV : 0 ≤ V) (hL : 0 ≤ L)
    (hsize : N ≤ V * L ^ t) (hsmall : L ≤ C / ζ ^ c) :
    N ≤ V * C ^ t / ζ ^ (c * t) := by
  calc
    _ ≤ V * L ^ t := hsize
    _ ≤ V * (C / ζ ^ c) ^ t :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hsmall t) hV
    _ = _ := by rw [div_pow, pow_mul]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AbsorbedSiteTests
noncomputable section
namespace OAI

section

namespace Erdos3

open CircleFourier
open scoped BigOperators

noncomputable def absorbedSiteTests {A S X : Type*} [Fintype A]
    (χ : A → S → X → ℂ) (test : S → X → ℂ) : S → X → ℂ :=
  fun s x => (∏ a, χ a s x) * test s x

theorem absorbedSiteTests_norm {A S X : Type*} [Fintype A]
    (χ : A → S → X → ℂ) (hχ : ∀ a s x, ‖χ a s x‖ = 1)
    (test : S → X → ℂ) (s : S) (x : X) :
    ‖absorbedSiteTests χ test s x‖ = ‖test s x‖ := by
  simp only [absorbedSiteTests, norm_mul, norm_prod, hχ, Finset.prod_const_one, one_mul]

theorem absorbedSiteTests_product {A S X : Type*} [Fintype A] [Fintype S]
    (χ : A → S → X → ℂ) (test : S → X → ℂ) (value : S → X) :
    (∏ a, ∏ s, χ a s (value s)) * (∏ s, test s (value s)) =
      ∏ s, absorbedSiteTests χ test s (value s) := by
  rw [Finset.prod_comm]
  exact (Finset.prod_mul_distrib).symm

theorem absorb_factored_phases {A S X G : Type*} [Fintype A] [Fintype S]
    (χ : A → S → X → ℂ) (test : S → X → ℂ) (value : G → S → X)
    (high : A → G → ℝ)
    (hfactor : ∀ a g, character (high a g : CircleFourier.Circle) = ∏ s, χ a s (value g s))
    (low : G → ℝ) (g : G) :
    character ((low g + ∑ a, high a g : ℝ) : CircleFourier.Circle) * (∏ s, test s (value g s)) =
      character (low g : CircleFourier.Circle) * (∏ s, absorbedSiteTests χ test s (value g s)) := by
  rw [AddCircle.coe_add, character_add, character_real_sum]
  simp_rw [hfactor]
  rw [mul_assoc, absorbedSiteTests_product]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MaskedFiniteComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem finiteMean_abs_sub_le {Ω : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (f g : Ω → ℝ) {ε : ℝ}
    (h : ∀ x, |f x-g x| ≤ ε) : |p.mean f-p.mean g| ≤ ε := by
  rw [FiniteProbabilityWeights.mean, FiniteProbabilityWeights.mean, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, |p.weight x*f x-p.weight x*g x| := Finset.abs_sum_le_sum_abs _ _
    _ = p.mean (fun x => |f x-g x|) := by
      simp only [← mul_sub, abs_mul, abs_of_nonneg (p.nonneg _), FiniteProbabilityWeights.mean]
    _ ≤ p.mean (fun _ => ε) := p.mean_mono h
    _ = ε := p.mean_const ε

theorem finiteMean_masked_comparison {Ω : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (mass density : Ω → ℝ) {mask G ε η target : ℝ}
    (hm : 0 ≤ mask) (hG : mask ≤ G) (hη : 0 ≤ η)
    (hcoeff : ∀ x, |mass x-mask*density x| ≤ ε)
    (hquad : |p.mean density-target| ≤ η) :
    |p.mean mass-mask*target| ≤ ε+G*η := by
  have hmean : p.mean (fun x => mask*density x) = mask*p.mean density := by
    unfold FiniteProbabilityWeights.mean
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have h₁ := finiteMean_abs_sub_le p mass (fun x => mask*density x) hcoeff
  rw [hmean] at h₁
  have h₂ : |mask*p.mean density-mask*target| ≤ G*η := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hm]
    exact (mul_le_mul_of_nonneg_left hquad hm).trans (mul_le_mul_of_nonneg_right hG hη)
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportedFiniteComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem finiteProbability_exists_nonzero_weight {Ω : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) : ∃ x, p.weight x ≠ 0 := by
  by_contra! h
  have he := p.total
  simp only [h, Finset.sum_const_zero] at he
  norm_num at he

theorem finiteMean_abs_sub_le_of_support {Ω : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (f g : Ω → ℝ) {ε : ℝ}
    (h : ∀ x, p.weight x ≠ 0 → |f x-g x| ≤ ε) : |p.mean f-p.mean g| ≤ ε := by
  rw [FiniteProbabilityWeights.mean, FiniteProbabilityWeights.mean, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, |p.weight x*f x-p.weight x*g x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, p.weight x*ε := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : p.weight x = 0
      · simp [hx]
      · rw [← mul_sub, abs_mul, abs_of_nonneg (p.nonneg x)]
        exact mul_le_mul_of_nonneg_left (h x hx) (p.nonneg x)
    _ = ε := p.mean_const ε

theorem finiteMean_masked_comparison_of_support {Ω : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (mass density : Ω → ℝ) {mask G ε η target : ℝ}
    (hm : 0 ≤ mask) (hG : mask ≤ G) (hη : 0 ≤ η)
    (hcoeff : ∀ x, p.weight x ≠ 0 → |mass x-mask*density x| ≤ ε)
    (hquad : |p.mean density-target| ≤ η) :
    |p.mean mass-mask*target| ≤ ε+G*η := by
  have hmean : p.mean (fun x => mask*density x) = mask*p.mean density := by
    unfold FiniteProbabilityWeights.mean
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have h₁ := finiteMean_abs_sub_le_of_support p mass (fun x => mask*density x) hcoeff
  rw [hmean] at h₁
  have h₂ : |mask*p.mean density-mask*target| ≤ G*η := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hm]
    exact (mul_le_mul_of_nonneg_left hquad hm).trans (mul_le_mul_of_nonneg_right hG hη)
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.RetainedWeightedDensityTest
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem norm_weighted_density_sum_sub_le {X : Type*} (s : Finset X)
    (D a b : X → ℝ) (φ : X → ℂ) {ε : ℝ}
    (hD : ∀ x ∈ s, 0 ≤ D x) (hφ : ∀ x ∈ s, ‖φ x‖ ≤ 1)
    (hab : ∀ x ∈ s, |a x-b x| ≤ ε) :
    ‖(∑ x ∈ s, ((D x*a x : ℝ) : ℂ)*φ x) -
      (∑ x ∈ s, ((D x*b x : ℝ) : ℂ)*φ x)‖ ≤ ε*(∑ x ∈ s, D x) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro x hx
  have heq : ((D x*a x : ℝ) : ℂ)*φ x-((D x*b x : ℝ) : ℂ)*φ x =
      ((D x*(a x-b x) : ℝ) : ℂ)*φ x := by push_cast; ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hD x hx)]
  calc
    _ ≤ D x * |a x-b x| * 1 := mul_le_mul_of_nonneg_left (hφ x hx)
      (mul_nonneg (hD x hx) (abs_nonneg _))
    _ ≤ ε*D x := by
      rw [mul_one, mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hab x hx) (hD x hx)

theorem retained_weighted_density_test {Z X Y : Type*} [Fintype Z]
    (p : FiniteProbabilityWeights Z) (s : Z → Finset X) (grid : Z → Y)
    (D a b : Z → X → ℝ) (φ : Y → X → ℂ) {ε : ℝ}
    (hD : ∀ z, p.weight z ≠ 0 → ∀ x ∈ s z, 0 ≤ D z x)
    (hφ : ∀ z, p.weight z ≠ 0 → ∀ x ∈ s z, ‖φ (grid z) x‖ ≤ 1)
    (hab : ∀ z, p.weight z ≠ 0 → ∀ x ∈ s z, |a z x-b z x| ≤ ε) :
    ‖p.complexMean (fun z => ∑ x ∈ s z, ((D z x*a z x : ℝ) : ℂ)*φ (grid z) x) -
      p.complexMean (fun z => ∑ x ∈ s z, ((D z x*b z x : ℝ) : ℂ)*φ (grid z) x)‖ ≤
        ε*p.mean (fun z => ∑ x ∈ s z, D z x) := by
  have he := p.norm_complexMean_sub_le _ _ (fun z => ε*(∑ x ∈ s z, D z x))
    (fun z hz => norm_weighted_density_sum_sub_le (s z) (D z) (a z) (b z) (φ (grid z))
      (hD z hz) (hφ z hz) (hab z hz))
  convert he using 1
  unfold FiniteProbabilityWeights.mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem retained_weighted_density_test_of_mass {Z X Y : Type*} [Fintype Z]
    (p : FiniteProbabilityWeights Z) (s : Z → Finset X) (grid : Z → Y)
    (D a b : Z → X → ℝ) (φ : Y → X → ℂ) {ε M : ℝ} (hε : 0 ≤ ε)
    (hD : ∀ z, p.weight z ≠ 0 → ∀ x ∈ s z, 0 ≤ D z x)
    (hφ : ∀ z, p.weight z ≠ 0 → ∀ x ∈ s z, ‖φ (grid z) x‖ ≤ 1)
    (hab : ∀ z, p.weight z ≠ 0 → ∀ x ∈ s z, |a z x-b z x| ≤ ε)
    (hmass : p.mean (fun z => ∑ x ∈ s z, D z x) ≤ M) :
    ‖p.complexMean (fun z => ∑ x ∈ s z, ((D z x*a z x : ℝ) : ℂ)*φ (grid z) x) -
      p.complexMean (fun z => ∑ x ∈ s z, ((D z x*b z x : ℝ) : ℂ)*φ (grid z) x)‖ ≤ ε*M :=
  (retained_weighted_density_test p s grid D a b φ hD hφ hab).trans
    (mul_le_mul_of_nonneg_left hmass hε)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RowPolynomialCombination
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem rowPolynomial_map {K R S : Type*} [Fintype K] [CommRing R] [CommRing S]
    (f : R →+* S) (a : K → R) :
    map f (rowPolynomial a) = rowPolynomial (fun k => f (a k)) := by
  simp only [rowPolynomial, map_sum, map_mul, map_C, map_X]

theorem rowPolynomial_linear_combination {K H R : Type*} [Fintype K] [Fintype H]
    [CommRing R] (a : H → K → R) (x : H → R) :
    rowPolynomial (fun k => ∑ i, x i * a i k) = ∑ i, x i • rowPolynomial (a i) := by
  simp only [rowPolynomial, map_sum, map_mul, smul_eq_C_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem rowPolynomial_diagonal {K H R : Type*} [Fintype K] [Fintype H] [CommRing R]
    (a : H → K → R) (x : H → R) (w : R) :
    rowPolynomial (fun k => ∑ i, a i k * (x i * w)) =
      C w * ∑ i, x i • rowPolynomial (a i) := by
  simp only [rowPolynomial, map_sum, map_mul, smul_eq_C_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.EmptyCubeCoordinate
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def emptyCubeCoordinateEquiv (X : Type*) : (Option Empty → X) ≃ X where
  toFun x := x none
  invFun x := fun _ => x
  left_inv x := by
    funext i
    cases i with
    | none => rfl
    | some a => exact a.elim
  right_inv _ := rfl

theorem expect_emptyCubeCoordinate {X M : Type*} [Fintype X]
    [AddCommMonoid M] [Module ℚ≥0 M] (F : X → M) :
    (𝔼 x : Option Empty → X, F (x none)) = 𝔼 x : X, F x :=
  Fintype.expect_equiv (emptyCubeCoordinateEquiv X) _ _ (fun _ => rfl)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MinkowskiSecondBox
noncomputable section
namespace OAI

section

namespace Erdos3.BohrLattice.MinkowskiSecondBox

open scoped BigOperators Matrix
open Erdos3.BohrLattice.BoxCertificate Set Module Submodule

noncomputable def minkowskiSecondConstant (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (n * (n - 1) / 2)

@[simp] theorem minkowskiSecondConstant_zero : minkowskiSecondConstant 0 = 1 := by
  simp [minkowskiSecondConstant]

@[simp] theorem minkowskiSecondConstant_one : minkowskiSecondConstant 1 = 1 := by
  simp [minkowskiSecondConstant]

theorem minkowskiSecondConstant_nonneg (n : ℕ) :
    0 ≤ minkowskiSecondConstant n := by
  exact pow_nonneg (by norm_num) _

theorem exists_shortest_nonzero_of_basis {n : ℕ}
    (b : Basis (Fin (n + 1)) ℝ (Fin (n + 1) → ℝ)) :
    ∃ v : Fin (n + 1) → ℝ,
      v ∈ Submodule.span ℤ (Set.range b) ∧ v ≠ 0 ∧
        ∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → ‖v‖ ≤ ‖x‖ := by
  classical
  let e : Fin (n + 1) := 0
  have hbe_mem : b e ∈ Submodule.span ℤ (Set.range b) :=
    Submodule.subset_span ⟨e, rfl⟩
  have hbe_ne : b e ≠ 0 := b.ne_zero e
  let S : Set (Fin (n + 1) → ℝ) :=
    Metric.closedBall 0 ‖b e‖ ∩ Submodule.span ℤ (Set.range b)
  have hSfin : S.Finite := by
    exact ZSpan.setFinite_inter b Metric.isBounded_closedBall
  let T : Set (Fin (n + 1) → ℝ) := {x ∈ S | x ≠ 0}
  have hTfin : T.Finite := hSfin.subset (by intro x hx; exact hx.1)
  have hbeS : b e ∈ S := by
    refine ⟨?_, hbe_mem⟩
    simp
  have hTne : T.Nonempty := ⟨b e, hbeS, hbe_ne⟩
  obtain ⟨v, hvT, hvmin⟩ := Set.exists_min_image T norm hTfin hTne
  refine ⟨v, hvT.1.2, hvT.2, ?_⟩
  intro x hxL hx0
  by_cases hxle : ‖x‖ ≤ ‖b e‖
  · exact hvmin x ⟨⟨by simpa [Metric.mem_closedBall] using hxle, hxL⟩, hx0⟩
  · have hvle : ‖v‖ ≤ ‖b e‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hvT.1.1
    exact hvle.trans (le_of_not_ge hxle)

theorem abs_det_zspan_basis_eq {n : ℕ}
    (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (B : Basis (Fin n) ℤ (span ℤ (Set.range b))) :
    |(Matrix.of (((↑) : span ℤ (Set.range b) → (Fin n → ℝ)) ∘ B)).det| =
      |(Matrix.of b).det| := by
  let L : Submodule ℤ (Fin n → ℝ) := span ℤ (Set.range b)
  have hB := ZLattice.covolume_eq_det L B
  have hb := ZLattice.covolume_eq_det L
    (Erdos3.BohrLattice.PrimitiveExtension.zspanBasis b)
  calc
    |(Matrix.of (((↑) : L → (Fin n → ℝ)) ∘ B)).det| =
        ZLattice.covolume L := hB.symm
    _ = |(Matrix.of (((↑) : L → (Fin n → ℝ)) ∘
        Erdos3.BohrLattice.PrimitiveExtension.zspanBasis b)).det| := hb
    _ = |(Matrix.of b).det| := by
      congr 2
      ext i j
      simp [L]

def intCastVec {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ :=
  fun i ↦ (z i : ℝ)

@[simp] theorem intCastVec_zero {n : ℕ} :
    intCastVec (0 : Fin n → ℤ) = 0 := by
  funext i
  simp [intCastVec]

@[simp] theorem intCastVec_add {n : ℕ} (z w : Fin n → ℤ) :
    intCastVec (z + w) = intCastVec z + intCastVec w := by
  funext i
  simp [intCastVec]

@[simp] theorem intCastVec_smul {n : ℕ} (a : ℤ) (z : Fin n → ℤ) :
    intCastVec (a • z) = (a : ℝ) • intCastVec z := by
  funext i
  simp [intCastVec]

theorem mem_realBox_const_iff_norm_le {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (x : Fin n → ℝ) :
    x ∈ realBox (fun _ ↦ s) ↔ ‖x‖ ≤ s := by
  rw [pi_norm_le_iff_of_nonneg hs]
  constructor
  · intro hx i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hx.1 i, hx.2 i⟩
  · intro hx
    constructor <;> intro i
    · have hi := hx i
      rw [Real.norm_eq_abs, abs_le] at hi
      exact hi.1
    · have hi := hx i
      rw [Real.norm_eq_abs, abs_le] at hi
      exact hi.2

theorem reducedLift_norm_le_two {n : ℕ} (v w : Fin n → ℝ) (a : ℝ)
    (ha : |a| ≤ (1 : ℝ) / 2) (hshort : ‖v‖ ≤ ‖w + a • v‖) :
    ‖w + a • v‖ ≤ 2 * ‖w‖ := by
  have htri : ‖w + a • v‖ ≤ ‖w‖ + |a| * ‖v‖ := by
    simpa [norm_smul, Real.norm_eq_abs] using norm_add_le w (a • v)
  have hav : |a| * ‖v‖ ≤ ((1 : ℝ) / 2) * ‖v‖ :=
    mul_le_mul_of_nonneg_right ha (norm_nonneg v)
  have hvw : ‖v‖ ≤ 2 * ‖w‖ := by linarith
  calc
    ‖w + a • v‖ ≤ ‖w‖ + |a| * ‖v‖ := htri
    _ ≤ ‖w‖ + ((1 : ℝ) / 2) * ‖v‖ := by linarith
    _ ≤ 2 * ‖w‖ := by linarith

theorem shortest_le_two_projection {n : ℕ} (v w : Fin n → ℝ) (a : ℝ)
    (ha : |a| ≤ (1 : ℝ) / 2) (hshort : ‖v‖ ≤ ‖w + a • v‖) :
    ‖v‖ ≤ 2 * ‖w‖ := by
  exact hshort.trans (reducedLift_norm_le_two v w a ha hshort)

noncomputable def roundedCoefficient (a : ℝ) : ℤ := round a

theorem abs_sub_roundedCoefficient_le_half (a : ℝ) :
    |a - (roundedCoefficient a : ℝ)| ≤ (1 : ℝ) / 2 := by
  simpa [roundedCoefficient] using abs_sub_round a

noncomputable def deleteProjection {n : ℕ} (h : Fin (n + 1))
    (v x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i ↦ x (h.succAbove i) - (x h / v h) * v (h.succAbove i)

noncomputable def deleteProjectionLinear {n : ℕ} (h : Fin (n + 1))
    (v : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := deleteProjection h v
  map_add' x y := by
    funext i
    simp only [deleteProjection, Pi.add_apply]
    ring
  map_smul' a x := by
    funext i
    simp [deleteProjection]
    ring

@[simp] theorem deleteProjectionLinear_apply {n : ℕ} (h : Fin (n + 1))
    (v x : Fin (n + 1) → ℝ) :
    deleteProjectionLinear h v x = deleteProjection h v x := rfl

theorem deleteProjection_add_smul {n : ℕ} (h : Fin (n + 1))
    (v x : Fin (n + 1) → ℝ) (a : ℝ) (hvh : v h ≠ 0) :
    deleteProjection h v (x + a • v) = deleteProjection h v x := by
  funext i
  simp only [deleteProjection, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem deleteProjection_self {n : ℕ} (h : Fin (n + 1))
    (v : Fin (n + 1) → ℝ) (hvh : v h ≠ 0) :
    deleteProjection h v v = 0 := by
  funext i
  simp [deleteProjection, hvh]

theorem abs_apply_le_norm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ ‖x‖ := by
  have hi := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp (le_refl ‖x‖) i
  simpa only [Real.norm_eq_abs] using hi

theorem reducedLift_apply_le {n : ℕ} (h : Fin (n + 1))
    (v x : Fin (n + 1) → ℝ) (t a : ℝ)
    (hh : |v h| = ‖v‖) (hvh : v h ≠ 0)
    (ha : |x h / v h + a| ≤ (1 : ℝ) / 2)
    (hx : ‖deleteProjection h v x‖ ≤ t) :
    ‖x + a • v‖ ≤ t + ‖v‖ / 2 := by
  have ht : 0 ≤ t := (norm_nonneg _).trans hx
  rw [pi_norm_le_iff_of_nonneg (add_nonneg ht (by positivity))]
  rw [h.forall_iff_succAbove]
  constructor
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    have heq : x h + a * v h = (x h / v h + a) * v h := by
      field_simp
    rw [heq, abs_mul, hh]
    calc
      |x h / v h + a| * ‖v‖ ≤ ((1 : ℝ) / 2) * ‖v‖ :=
        mul_le_mul_of_nonneg_right ha (norm_nonneg v)
      _ ≤ t + ‖v‖ / 2 := by linarith
  · intro j
    have hproj : |deleteProjection h v x j| ≤ t := by
      simpa only [Real.norm_eq_abs] using
        (abs_apply_le_norm (deleteProjection h v x) j).trans hx
    have hv : |v (h.succAbove j)| ≤ ‖v‖ :=
      abs_apply_le_norm v (h.succAbove j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    have hdecomp : x (h.succAbove j) + a * v (h.succAbove j) =
        deleteProjection h v x j +
          (x h / v h + a) * v (h.succAbove j) := by
      rw [deleteProjection]
      ring
    rw [hdecomp]
    calc
      |deleteProjection h v x j + (x h / v h + a) * v (h.succAbove j)| ≤
          |deleteProjection h v x j| +
            |x h / v h + a| * |v (h.succAbove j)| := by
            simpa only [abs_mul] using
              abs_add_le (deleteProjection h v x j)
                ((x h / v h + a) * v (h.succAbove j))
      _ ≤ t + ((1 : ℝ) / 2) * ‖v‖ := by
        exact add_le_add hproj
          (mul_le_mul ha hv (abs_nonneg _) (by norm_num))
      _ = t + ‖v‖ / 2 := by ring

noncomputable def tailShear {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j ↦
    if j = 0 then (if i = 0 then 1 else 0)
    else if i = 0 then -(B h j / B h 0)
    else if i = j then 1 else 0

@[simp] theorem tailShear_apply_zero_zero {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    tailShear h B 0 0 = 1 := by simp [tailShear]

@[simp] theorem tailShear_apply_succ_zero {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin n) :
    tailShear h B i.succ 0 = 0 := by simp [tailShear]

@[simp] theorem tailShear_apply_zero_succ {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j : Fin n) :
    tailShear h B 0 j.succ = -(B h j.succ / B h 0) := by simp [tailShear]

@[simp] theorem tailShear_apply_succ_succ {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin n) :
    tailShear h B i.succ j.succ = if i = j then 1 else 0 := by
  simp [tailShear]

theorem tailShear_det {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (tailShear h B).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro i _
    by_cases hi : i = 0
    · subst i
      simp [tailShear]
    · simp [tailShear, hi]
  · intro i j hji
    have hi0 : i ≠ 0 := by
      intro hi
      subst i
      exact (not_lt_of_ge (Fin.zero_le j)) hji
    have hij : i ≠ j := ne_of_gt hji
    simp [tailShear, hi0, hij]

noncomputable def projectedTail {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ B (h.succAbove i) j.succ -
    (B h j.succ / B h 0) * B (h.succAbove i) 0

theorem mul_tailShear_apply_zero {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    (B * tailShear h B) i 0 = B i 0 := by
  simp [Matrix.mul_apply, tailShear]

theorem mul_tailShear_apply_succ {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1))
    (j : Fin n) :
    (B * tailShear h B) i j.succ =
      B i j.succ - (B h j.succ / B h 0) * B i 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, tailShear]
  ring

theorem mul_tailShear_pivot_succ {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hB : B h 0 ≠ 0)
    (j : Fin n) :
    (B * tailShear h B) h j.succ = 0 := by
  rw [mul_tailShear_apply_succ]
  field_simp
  ring

theorem mul_tailShear_minor {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (B * tailShear h B).submatrix h.succAbove Fin.succ = projectedTail h B := by
  ext i j
  simp [projectedTail, mul_tailShear_apply_succ]

theorem abs_det_eq_abs_pivot_mul_abs_det_projectedTail {n : ℕ}
    (h : Fin (n + 1)) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hB : B h 0 ≠ 0) :
    |B.det| = |B h 0| * |(projectedTail h B).det| := by
  have hdetC : (B * tailShear h B).det = B.det := by
    simp [Matrix.det_mul, tailShear_det]
  have hminor :
      (B * tailShear h B).submatrix h.succAbove (Fin.succAbove 0) =
        projectedTail h B := by
    simpa using mul_tailShear_minor h B
  have hLaplace := Matrix.det_succ_row (B * tailShear h B) h
  rw [Fin.sum_univ_succ] at hLaplace
  rw [mul_tailShear_apply_zero] at hLaplace
  simp_rw [mul_tailShear_pivot_succ h B hB] at hLaplace
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at hLaplace
  rw [hdetC] at hLaplace
  rw [hminor] at hLaplace
  rw [hLaplace, abs_mul, abs_mul]
  simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul]

end Erdos3.BohrLattice.MinkowskiSecondBox

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NormalizedBasisBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open Module MeasureTheory
open scoped BigOperators

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem covolume_basis_eq_orthonormal_det [DecidableEq I]
    (o : OrthonormalBasis I ℝ E) (b : Basis I ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) = |o.toBasis.det b| := by
  classical
  have hvolume : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_def]
    have hfd : volume (ZSpan.fundamentalDomain o.toBasis) = 1 := by
      rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume)]
      exact o.volume_parallelepiped
    rw [hfd]
    simp
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain b volume),
    ZSpan.measureReal_fundamentalDomain b volume o.toBasis, hvolume, mul_one]

theorem covolume_basis_scale (o : OrthonormalBasis I ℝ E) (b c : Basis I ℝ E)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (hc : ∀ i, c i = t i • b i) :
    ZLattice.covolume (Submodule.span ℤ (Set.range c)) =
      (∏ i, t i) * ZLattice.covolume (Submodule.span ℤ (Set.range b)) := by
  classical
  rw [covolume_basis_eq_orthonormal_det o c, covolume_basis_eq_orthonormal_det o b]
  rw [show (c : I → E) = (fun i => t i • b i) from funext hc,
    AlternatingMap.map_smul_univ, smul_eq_mul, abs_mul,
    abs_of_nonneg (Finset.prod_nonneg (fun i _ => ht i))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem orthonormal_basis_coordinate_abs_le (o : OrthonormalBasis I ℝ E) (x : E) (i : I) :
    |o.toBasis.equivFun x i| ≤ ‖x‖ := by
  have h := PiLp.norm_apply_le (o.repr x) i
  change |o.repr x i| ≤ ‖x‖
  simpa only [Real.norm_eq_abs, LinearIsometryEquiv.norm_map] using h

theorem covolume_basis_le_norm_bound (o : OrthonormalBasis I ℝ E) (b : Basis I ℝ E)
    {H : ℝ} (hb : ∀ i, ‖b i‖ ≤ H) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) ≤
      (Fintype.card I).factorial * H ^ Fintype.card I := by
  classical
  rw [covolume_basis_eq_orthonormal_det o b, Basis.det_apply]
  apply matrix_det_abs_le_uniform_bound
  intro i j
  exact (orthonormal_basis_coordinate_abs_le o (b j) i).trans (hb j)

end Erdos3

end

section

namespace Erdos3

open Module Submodule MeasureTheory
open scoped BigOperators Matrix

theorem basis_synthesis_norm_le {E : Type*} {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Basis (Fin n) ℝ E) {H : ℝ} (hb : ∀ i, ‖b i‖ ≤ H) (x : Fin n → ℝ) :
    ‖b.equivFun.symm x‖ ≤ (n : ℝ) * H * ‖x‖ := by
  rw [Basis.equivFun_symm_apply]
  calc
    _ ≤ ∑ i, ‖x i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖x‖ * H := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm x i) (hb i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem basis_coordinates_norm_le_of_covolume {E : Type*} {n : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (o : OrthonormalBasis (Fin n) ℝ E) (b : Basis (Fin n) ℝ E)
    {H κ : ℝ} (hH : 0 ≤ H) (hκ : 0 < κ) (hb : ∀ i, ‖b i‖ ≤ H)
    (hcovol : κ ≤ ZLattice.covolume (span ℤ (Set.range b))) (x : E) :
    ‖b.equivFun x‖ ≤ ((n : ℝ) * n.factorial * H ^ (n - 1) / κ) * ‖x‖ := by
  classical
  let A := o.toBasis.toMatrix b
  have hdet : κ ≤ |A.det| := by
    simpa only [covolume_basis_eq_orthonormal_det o b, Basis.det_apply] using hcovol
  have hentry : ∀ i j, |A i j| ≤ H := fun i j =>
    (orthonormal_basis_coordinate_abs_le o (b j) i).trans (hb j)
  have hinv : ∀ i j, |A⁻¹ i j| ≤ (n.factorial : ℝ) * H ^ (n - 1) / κ := by
    intro i j
    simpa only [Fintype.card_fin] using matrix_inverse_entry_abs_le A hentry hκ hdet i j
  have hM : A *ᵥ (b.equivFun x) = o.toBasis.equivFun x :=
    basis_coordinate_matrix_mulVec b o.toBasis.equivFun.toLinearMap x
  have hback : A⁻¹ *ᵥ (o.toBasis.equivFun x) = b.equivFun x := by
    rw [← hM, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (abs_pos.mp (hκ.trans_le hdet))),
      Matrix.one_mulVec]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [← hback, Real.norm_eq_abs]
  change |∑ j, A⁻¹ i j * o.toBasis.equivFun x j| ≤ _
  calc
    _ ≤ ∑ j, |A⁻¹ i j * o.toBasis.equivFun x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, ((n.factorial : ℝ) * H ^ (n - 1) / κ) * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hinv i j) (orthonormal_basis_coordinate_abs_le o x j)
        (abs_nonneg _) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Erdos3

end

section

namespace Erdos3

open Module Submodule MeasureTheory
open scoped BigOperators

variable {E : Type*} {n : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem normalizedAxisBasis_covolume (o : OrthonormalBasis (Fin n) ℝ E)
    (b : Basis (Fin n) ℝ E) :
    ZLattice.covolume (span ℤ (Set.range (normalizedAxisBasis b))) =
      (∏ i, (basisAxisScale b i : ℝ)) * ZLattice.covolume (span ℤ (Set.range b)) :=
  covolume_basis_scale o b (normalizedAxisBasis b) (fun i => (basisAxisScale b i : ℝ))
    (fun _ => Nat.cast_nonneg _) (normalizedAxisBasis_apply b)

theorem normalizedAxisBasis_covolume_lower (o : OrthonormalBasis (Fin n) ℝ E)
    (b : Basis (Fin n) ℝ E) {D : ℝ} (hD : 0 < D)
    (hb : (∏ i, ‖b i‖) ≤ D * ZLattice.covolume (span ℤ (Set.range b))) :
    1 / D ≤ ZLattice.covolume (span ℤ (Set.range (normalizedAxisBasis b))) := by
  have hprod : 1 ≤ ∏ i, ‖normalizedAxisBasis b i‖ := by
    apply Finset.one_le_prod₀
    intro i _
    rw [normalizedAxisBasis_norm]
    exact (basisAxisScale_mul_norm b i).1
  have hupper : (∏ i, ‖normalizedAxisBasis b i‖) ≤
      D * ZLattice.covolume (span ℤ (Set.range (normalizedAxisBasis b))) := by
    rw [normalizedAxisBasis_norm_product, normalizedAxisBasis_covolume o b]
    calc
      _ ≤ (∏ i, (basisAxisScale b i : ℝ)) *
          (D * ZLattice.covolume (span ℤ (Set.range b))) :=
        mul_le_mul_of_nonneg_left hb (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
      _ = _ := by ring
  apply (div_le_iff₀ hD).mpr
  simpa only [mul_comm] using hprod.trans hupper

theorem normalizedAxisBasis_covolume_upper (o : OrthonormalBasis (Fin n) ℝ E)
    (b : Basis (Fin n) ℝ E) {B : ℝ} (hb : ∀ i, ‖b i‖ ≤ B) :
    ZLattice.covolume (span ℤ (Set.range (normalizedAxisBasis b))) ≤
      (n.factorial : ℝ) * (B + 1) ^ n := by
  simpa only [Fintype.card_fin] using covolume_basis_le_norm_bound o (normalizedAxisBasis b)
    (fun i => (normalizedAxisBasis_norm_bounds b hb i).2)

theorem normalizedAxisBasis_coordinates_bound (o : OrthonormalBasis (Fin n) ℝ E)
    (b : Basis (Fin n) ℝ E) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 < D)
    (hb : ∀ i, ‖b i‖ ≤ B)
    (hprod : (∏ i, ‖b i‖) ≤ D * ZLattice.covolume (span ℤ (Set.range b))) (x : E) :
    ‖(normalizedAxisBasis b).equivFun x‖ ≤
      ((n : ℝ) * n.factorial * (B + 1) ^ (n - 1) * D) * ‖x‖ := by
  have h := basis_coordinates_norm_le_of_covolume o (normalizedAxisBasis b)
    (by positivity : 0 ≤ B + 1) (one_div_pos.mpr hD)
    (fun i => (normalizedAxisBasis_norm_bounds b hb i).2)
    (normalizedAxisBasis_covolume_lower o b hD hprod) x
  simpa only [one_div, div_inv_eq_mul] using h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem normalizedAxisBasis_synthesis_bound (b : Basis (Fin n) ℝ E) {B : ℝ}
    (hb : ∀ i, ‖b i‖ ≤ B) (x : Fin n → ℝ) :
    ‖(normalizedAxisBasis b).equivFun.symm x‖ ≤ (n : ℝ) * (B + 1) * ‖x‖ :=
  basis_synthesis_norm_le (normalizedAxisBasis b)
    (fun i => (normalizedAxisBasis_norm_bounds b hb i).2) x

theorem normalizedAxisBasis_reciprocal_covolume (o : OrthonormalBasis (Fin n) ℝ E)
    (b : Basis (Fin n) ℝ E) {q : ℝ}
    (hq : q * ZLattice.covolume (span ℤ (Set.range b)) = 1) :
    q / (∏ i, (basisAxisScale b i : ℝ)) =
      1 / ZLattice.covolume (span ℤ (Set.range (normalizedAxisBasis b))) := by
  have hc := (ZLattice.covolume_pos (span ℤ (Set.range b)) volume).ne'
  have hp : (∏ i, (basisAxisScale b i : ℝ)) ≠ 0 :=
    (Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (basisAxisScale_pos b i))).ne'
  have heq : q = 1 / ZLattice.covolume (span ℤ (Set.range b)) := (eq_div_iff hc).mpr hq
  rw [heq, normalizedAxisBasis_covolume o b]
  field_simp [hp, hc]

theorem normalizedAxisBasis_covolume_ratio_bounds (o : OrthonormalBasis (Fin n) ℝ E)
    (b : Basis (Fin n) ℝ E) {B D q : ℝ} (hD : 0 < D)
    (hb : ∀ i, ‖b i‖ ≤ B)
    (hprod : (∏ i, ‖b i‖) ≤ D * ZLattice.covolume (span ℤ (Set.range b)))
    (hq : q * ZLattice.covolume (span ℤ (Set.range b)) = 1) :
    1 / ((n.factorial : ℝ) * (B + 1) ^ n) ≤ q / (∏ i, (basisAxisScale b i : ℝ)) ∧
      q / (∏ i, (basisAxisScale b i : ℝ)) ≤ D := by
  rw [normalizedAxisBasis_reciprocal_covolume o b hq]
  have hpos := ZLattice.covolume_pos (span ℤ (Set.range (normalizedAxisBasis b))) volume
  refine ⟨div_le_div_of_nonneg_left zero_le_one hpos
    (normalizedAxisBasis_covolume_upper o b hb), ?_⟩
  apply (div_le_iff₀ hpos).mpr
  have h := (div_le_iff₀ hD).mp (normalizedAxisBasis_covolume_lower o b hD hprod)
  simpa only [mul_comm] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.IntegralHyperplaneCorrection
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def normalFunctional (ξ : E) : E →ₗ[ℝ] ℝ := (innerSL ℝ ξ).toLinearMap

@[simp]
theorem normalFunctional_apply (ξ x : E) : normalFunctional ξ x = inner ℝ ξ x := rfl

noncomputable def integralHyperplaneCorrection (ξ x : E) : E :=
  x - ((inner ℝ ξ x - (round (inner ℝ ξ x) : ℝ)) / ‖ξ‖ ^ 2) • ξ

theorem integralHyperplaneCorrection_inner (ξ x : E) (hξ : ξ ≠ 0) :
    inner ℝ ξ (integralHyperplaneCorrection ξ x) = (round (inner ℝ ξ x) : ℝ) := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  simp only [integralHyperplaneCorrection, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem integralHyperplaneCorrection_norm_sub (ξ x : E) (hξ : ξ ≠ 0) :
    ‖integralHyperplaneCorrection ξ x - x‖ =
      CircleFourier.integerDistance ((inner ℝ ξ x : ℝ) : CircleFourier.Circle) / ‖ξ‖ := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  rw [CircleFourier.integerDistance_coe]
  have hid : integralHyperplaneCorrection ξ x - x =
      -(((inner ℝ ξ x - (round (inner ℝ ξ x) : ℝ)) / ‖ξ‖ ^ 2) • ξ) := by
    unfold integralHyperplaneCorrection
    abel
  rw [hid, norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖ξ‖)]
  field_simp

theorem exists_hyperplane_lattice_translate (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) (x : E) (n : ℤ) (hx : f x = (n : ℝ)) :
    ∃ y : f.ker, x - (y : E) ∈ Λ := by
  refine ⟨hyperplaneRetraction f w hw x, ?_⟩
  change x - (x - f x • w) ∈ Λ
  rw [sub_sub_cancel, hx]
  simpa only [Int.cast_smul_eq_zsmul] using Λ.smul_mem n hwΛ

theorem exists_corrected_hyperplane_representative (Λ : Submodule ℤ E) (ξ : E) (hξ : ξ ≠ 0)
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1) (x : E) :
    ∃ (β : E) (y : (normalFunctional ξ).ker),
      β - (y : E) ∈ Λ ∧
      ‖β - x‖ = CircleFourier.integerDistance ((inner ℝ ξ x : ℝ) : CircleFourier.Circle) / ‖ξ‖ := by
  let β := integralHyperplaneCorrection ξ x
  obtain ⟨y, hy⟩ := exists_hyperplane_lattice_translate Λ (normalFunctional ξ) w hwΛ hw β
    (round (inner ℝ ξ x)) (integralHyperplaneCorrection_inner ξ x hξ)
  exact ⟨β, y, hy, integralHyperplaneCorrection_norm_sub ξ x hξ⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.MinkowskiSecondBoxBasis
noncomputable section
namespace OAI

section

namespace Erdos3.BohrLattice.MinkowskiSecondBox

open Module

theorem projectedTail_det_ne_zero {n : ℕ}
    (h : Fin (n + 1)) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdet : B.det ≠ 0) (hB : B h 0 ≠ 0) :
    (projectedTail h B).det ≠ 0 := by
  intro hq
  have habs := abs_det_eq_abs_pivot_mul_abs_det_projectedTail h B hB
  rw [hq, abs_zero, mul_zero] at habs
  exact hdet (abs_eq_zero.mp habs)

noncomputable def projectedTailBasis {n : ℕ}
    (h : Fin (n + 1)) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdet : B.det ≠ 0) (hB : B h 0 ≠ 0) :
    Basis (Fin n) ℝ (Fin n → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (projectedTail h B).col
    (Matrix.linearIndependent_cols_of_det_ne_zero
      (projectedTail_det_ne_zero h B hdet hB))
    (by simp)

@[simp] theorem projectedTailBasis_apply {n : ℕ}
    (h : Fin (n + 1)) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdet : B.det ≠ 0) (hB : B h 0 ≠ 0) (j : Fin n) :
    projectedTailBasis h B hdet hB j = (projectedTail h B).col j := by
  simp [projectedTailBasis]

end Erdos3.BohrLattice.MinkowskiSecondBox

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeGaussianHyperplane
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def latticeHyperplaneInclusion (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ) :
    latticeHyperplane Λ f →ₗ[ℤ] Λ where
  toFun x := ⟨((x : f.ker) : E), (mem_latticeHyperplane Λ f (x : f.ker)).mp x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ E] in
theorem latticeHyperplaneInclusion_injective (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ) :
    Function.Injective (latticeHyperplaneInclusion Λ f) := by
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : Λ => (z : E)) hxy

theorem latticeGaussianMass_hyperplane_le (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (f : E →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 < t) (x : f.ker) :
    latticeGaussianMass (latticeHyperplane Λ f) t x ≤ latticeGaussianMass Λ t (x : E) := by
  have h := tsum_comp_le_tsum_of_inj (lattice_gaussian_summable Λ ht (x : E))
    (fun _ => (Real.exp_pos _).le) (latticeHyperplaneInclusion_injective Λ f)
  exact h

theorem latticeGaussianMass_hyperplane_translate_le (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (f : E →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 < t) (x : E) (y : f.ker)
    (hxy : x - (y : E) ∈ Λ) :
    latticeGaussianMass (latticeHyperplane Λ f) t y ≤ latticeGaussianMass Λ t x := by
  rw [latticeGaussianMass_eq_of_sub_mem Λ t hxy]
  exact latticeGaussianMass_hyperplane_le Λ f ht y

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MinkowskiSecondBoxGlue
noncomputable section
namespace OAI

section

namespace Erdos3.BohrLattice.MinkowskiSecondBox

open scoped BigOperators Matrix
open Erdos3.BohrLattice.BoxCertificate Set Module Submodule

def rawTailLift {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (z : Fin n → ℤ) : Fin (n + 1) → ℝ :=
  Matrix.mulVec B (Fin.cons 0 (intCastVec z))

theorem deleteProjection_rawTailLift {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (z : Fin n → ℤ) :
    deleteProjection h (fun i ↦ B i 0) (rawTailLift B z) =
      Matrix.mulVec (projectedTail h B) (intCastVec z) := by
  funext i
  simp only [deleteProjection, rawTailLift, Matrix.mulVec, dotProduct,
    projectedTail]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero,
    zero_add]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  congr 1
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

noncomputable def matrixBasis {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.det ≠ 0) : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  (Pi.basisFun ℝ (Fin n)).map
    (D.toLinearEquiv' (D.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hD)))

@[simp] theorem matrixBasis_apply {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.det ≠ 0) (j : Fin n) :
    matrixBasis D hD j = fun i ↦ D i j := by
  ext i
  rw [matrixBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.mulVec D (Pi.single j 1) i = D i j
  simp [Matrix.mulVec]

theorem matrix_mulVec_intCastVec_mem_span {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.det ≠ 0)
    (z : Fin n → ℤ) :
    Matrix.mulVec D (intCastVec z) ∈
      Submodule.span ℤ (Set.range (matrixBasis D hD)) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨z, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, intCastVec, mul_comm]

theorem minkowskiSecondConstant_succ (n : ℕ) :
    minkowskiSecondConstant (n + 1) =
      (2 : ℝ) ^ n * minkowskiSecondConstant n := by
  unfold minkowskiSecondConstant
  have he : (n + 1) * ((n + 1) - 1) / 2 = n + n * (n - 1) / 2 := by
    rw [← Nat.choose_two_right, ← Nat.choose_two_right]
    simp [Nat.choose_succ_succ]
  rw [he, pow_add]

theorem exists_abs_apply_eq_norm {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ∃ h, |x h| = ‖x‖ := by
  classical
  obtain ⟨h, -, hh⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|)
    Finset.univ_nonempty
  refine ⟨h, le_antisymm (abs_apply_le_norm x h) ?_⟩
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg (x h))]
  intro i
  simpa only [Real.norm_eq_abs] using hh i (Finset.mem_univ i)

theorem realBox_smul_one_eq_const {n : ℕ} (s : ℝ) :
    realBox (s • (fun _ : Fin n ↦ (1 : ℝ))) = realBox (fun _ ↦ s) := by
  congr 1
  funext i
  simp

theorem cube_has_successiveProductCertificate :
    ∀ {n : ℕ} (b : Basis (Fin n) ℝ (Fin n → ℝ)),
      Nonempty (SuccessiveProductCertificate
        (span ℤ (Set.range b)).toAddSubgroup (fun _ ↦ 1)
        (minkowskiSecondConstant n * |(Matrix.of b).det|)) := by
  intro n
  induction n with
  | zero =>
      intro b
      refine ⟨{
        scale := fun i ↦ Fin.elim0 i
        point := fun i ↦ Fin.elim0 i
        scale_nonneg := fun i ↦ Fin.elim0 i
        point_mem := fun i ↦ Fin.elim0 i
        independent := linearIndependent_empty_type
        mem_scaledBox := fun i ↦ Fin.elim0 i
        product_le := ?_ }⟩
      simp [minkowskiSecondConstant]
  | succ n ih =>
      intro b
      classical
      let L : Submodule ℤ (Fin (n + 1) → ℝ) := span ℤ (Set.range b)
      obtain ⟨v, hvL, hv0, hvmin⟩ := exists_shortest_nonzero_of_basis b
      let vL : L := ⟨v, hvL⟩
      have hvL0 : vL ≠ 0 := by
        intro h
        apply hv0
        exact congrArg Subtype.val h
      have hμpos : ∀ x : L, x ≠ 0 → 0 < ‖(x : Fin (n + 1) → ℝ)‖ := by
        intro x hx
        exact norm_pos_iff.mpr (by
          intro h
          apply hx
          exact Subtype.ext h)
      have hμhom : ∀ (c : ℤ), 0 < c → ∀ x : L,
          ‖((c • x : L) : Fin (n + 1) → ℝ)‖ =
            (c : ℝ) * ‖(x : Fin (n + 1) → ℝ)‖ := by
        intro c hc x
        have hcast : (((c • x : L) : Fin (n + 1) → ℝ)) =
            (c : ℝ) • (x : Fin (n + 1) → ℝ) := by
          ext i
          simp
        rw [hcast]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos]
        exact_mod_cast hc
      have hμmin : ∀ x : L, x ≠ 0 →
          ‖(vL : Fin (n + 1) → ℝ)‖ ≤ ‖(x : Fin (n + 1) → ℝ)‖ := by
        intro x hx
        exact hvmin x x.property (by
          intro h
          apply hx
          exact Subtype.ext h)
      obtain ⟨-, Bz, hBz0⟩ :=
        Erdos3.BohrLattice.PrimitiveExtension.shortest_zspan_vector_primitive_and_extends
          (Nat.succ_pos n) b vL hvL0
          (fun x : L ↦ ‖(x : Fin (n + 1) → ℝ)‖) hμpos hμhom hμmin
      let b' : Basis (Fin (n + 1)) ℝ (Fin (n + 1) → ℝ) :=
        Bz.ofZLatticeBasis ℝ L
      have hb'0 : b' 0 = v := by
        rw [show b' 0 = ((Bz 0 : L) : Fin (n + 1) → ℝ) by
          exact Basis.ofZLatticeBasis_apply ℝ L Bz 0]
        exact congrArg Subtype.val (by simpa using hBz0)
      have hb'span : span ℤ (Set.range b') = L := by
        exact Bz.ofZLatticeBasis_span ℝ L
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (Matrix.of b')ᵀ
      have hMdet : M.det ≠ 0 := by
        have hbdet : (Pi.basisFun ℝ (Fin (n + 1))).det b' ≠ 0 :=
          (AlternatingMap.map_basis_ne_zero_iff b'
            (Pi.basisFun ℝ (Fin (n + 1))).det).mpr
              (Pi.basisFun ℝ (Fin (n + 1))).det_ne_zero
        rw [Pi.basisFun_det_apply] at hbdet
        simpa only [M, Matrix.det_transpose] using hbdet
      obtain ⟨h, hh⟩ := exists_abs_apply_eq_norm v
      have hvh : v h ≠ 0 := by
        intro hz
        have : ‖v‖ = 0 := by simpa [hz] using hh.symm
        exact hv0 (norm_eq_zero.mp this)
      have hMh0 : M h 0 ≠ 0 := by
        simpa [M, Matrix.of_apply, Function.swap, hb'0] using hvh
      let Q : Matrix (Fin n) (Fin n) ℝ := projectedTail h M
      have hQdet : Q.det ≠ 0 := projectedTail_det_ne_zero h M hMdet hMh0
      let qB : Basis (Fin n) ℝ (Fin n → ℝ) := projectedTailBasis h M hMdet hMh0
      obtain ⟨cq⟩ := ih qB
      have hQpoint : ∀ j, ∃ z : Fin n → ℤ,
          Matrix.mulVec Q (intCastVec z) = cq.point j := by
        intro j
        have hm := cq.point_mem j
        change cq.point j ∈ span ℤ (Set.range qB) at hm
        rw [Submodule.mem_span_range_iff_exists_fun] at hm
        obtain ⟨z, hz⟩ := hm
        refine ⟨z, ?_⟩
        rw [← hz]
        ext i
        simp [Q, qB, Matrix.mulVec, dotProduct, intCastVec, mul_comm]
      choose z hz using hQpoint
      let raw : Fin n → Fin (n + 1) → ℝ := fun j ↦ rawTailLift M (z j)
      let a : Fin n → ℤ := fun j ↦ -roundedCoefficient (raw j h / v h)
      let lift : Fin n → Fin (n + 1) → ℝ :=
        fun j ↦ raw j + (a j) • v
      let scale : Fin (n + 1) → ℝ := Fin.cons ‖v‖ (fun j ↦ 2 * cq.scale j)
      let point : Fin (n + 1) → Fin (n + 1) → ℝ := Fin.cons v lift
      have hraw_eq : ∀ j, raw j = ∑ k, (z j k) • b' k.succ := by
        intro j
        ext i
        simp [raw, rawTailLift, M, Matrix.mulVec, dotProduct, intCastVec,
          Fin.sum_univ_succ, mul_comm]
      have hrawL : ∀ j, raw j ∈ L := by
        intro j
        rw [hraw_eq]
        rw [← hb'span]
        apply sum_mem
        intro k hk
        exact smul_mem _ _ (subset_span (Set.mem_range_self k.succ))
      have hliftL : ∀ j, lift j ∈ L := by
        intro j
        change raw j + (a j) • v ∈ L
        exact add_mem (hrawL j) (smul_mem L (a j) hvL)
      have hcol0 : (fun i ↦ M i 0) = v := by
        funext i
        simp [M, Matrix.of_apply, Function.swap, hb'0]
      have hproj_raw : ∀ j, deleteProjection h v (raw j) = cq.point j := by
        intro j
        rw [← hcol0]
        rw [deleteProjection_rawTailLift]
        exact hz j
      have hproj_lift : ∀ j, deleteProjection h v (lift j) = cq.point j := by
        intro j
        change deleteProjection h v (raw j + (a j) • v) = cq.point j
        have hcast : (a j) • v = (a j : ℝ) • v := by
          ext i
          simp
        rw [hcast, deleteProjection_add_smul h v (raw j) (a j : ℝ) hvh]
        exact hproj_raw j
      have hqnorm : ∀ j, ‖cq.point j‖ ≤ cq.scale j := by
        intro j
        apply (mem_realBox_const_iff_norm_le (cq.scale_nonneg j) _).mp
        rw [← realBox_smul_one_eq_const]
        exact cq.mem_scaledBox j
      have ha : ∀ j, |raw j h / v h + (a j : ℝ)| ≤ (1 : ℝ) / 2 := by
        intro j
        simpa [a, sub_eq_add_neg] using
          abs_sub_roundedCoefficient_le_half (raw j h / v h)
      have hlift_upper : ∀ j, ‖lift j‖ ≤ cq.scale j + ‖v‖ / 2 := by
        intro j
        have hcast : (a j) • v = (a j : ℝ) • v := by
          ext i
          simp
        change ‖raw j + (a j) • v‖ ≤ cq.scale j + ‖v‖ / 2
        rw [hcast]
        exact reducedLift_apply_le h v (raw j) (cq.scale j) (a j : ℝ)
          hh hvh (ha j) ((congrArg norm (hproj_raw j)).le.trans (hqnorm j))
      have hlift0 : ∀ j, lift j ≠ 0 := by
        intro j hj
        apply cq.independent.ne_zero j
        rw [← hproj_lift j, hj]
        ext i
        simp [deleteProjection]
      have hshortlift : ∀ j, ‖v‖ ≤ ‖lift j‖ := by
        intro j
        exact hvmin (lift j) (hliftL j) (hlift0 j)
      have hliftnorm : ∀ j, ‖lift j‖ ≤ 2 * cq.scale j := by
        intro j
        have hu := hlift_upper j
        have hs := hshortlift j
        linarith
      have hind : LinearIndependent ℝ point := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hprojrel : ∑ j, g j.succ • cq.point j = 0 := by
          have hm := congrArg (deleteProjectionLinear h v) hg
          rw [map_sum] at hm
          rw [Fin.sum_univ_succ] at hm
          simp only [point, Fin.cons_zero, Fin.cons_succ] at hm
          rw [map_smul, deleteProjectionLinear_apply,
            deleteProjection_self h v hvh, smul_zero, zero_add] at hm
          simp only [map_smul, deleteProjectionLinear_apply, map_zero] at hm
          simp_rw [hproj_lift] at hm
          exact hm
        have htail : ∀ j : Fin n, g j.succ = 0 :=
          (Fintype.linearIndependent_iff.mp cq.independent) _ hprojrel
        refine Fin.cases ?_ htail i
        rw [Fin.sum_univ_succ] at hg
        simp only [point, Fin.cons_zero, Fin.cons_succ] at hg
        simp_rw [htail] at hg
        simp only [zero_smul, Finset.sum_const_zero, add_zero] at hg
        exact (smul_eq_zero.mp hg).resolve_right hv0
      have hqdet : |(Matrix.of qB).det| = |Q.det| := by
        have hmat : Matrix.of qB = Qᵀ := by
          ext i j
          simp [qB, Q, Matrix.of_apply, Matrix.col]
        rw [hmat, Matrix.det_transpose]
      have hMabs : |M.det| = |(Matrix.of b).det| := by
        have hchange := abs_det_zspan_basis_eq b Bz
        have hmat : Matrix.of (((↑) : L → (Fin (n + 1) → ℝ)) ∘ Bz) =
            Matrix.of b' := by
          ext i j
          simp [b', Matrix.of_apply]
        rw [hmat] at hchange
        simpa only [M, Matrix.det_transpose] using hchange
      have hfactor : |(Matrix.of b).det| = ‖v‖ * |Q.det| := by
        rw [← hMabs]
        have hd := abs_det_eq_abs_pivot_mul_abs_det_projectedTail h M hMh0
        have hentry : M h 0 = v h := congrFun hcol0 h
        rw [hentry, hh] at hd
        simpa [Q] using hd
      refine ⟨{
        scale := scale
        point := point
        scale_nonneg := ?_
        point_mem := ?_
        independent := hind
        mem_scaledBox := ?_
        product_le := ?_ }⟩
      · intro i
        refine Fin.cases (norm_nonneg v) (fun j ↦ ?_) i
        exact mul_nonneg (by norm_num) (cq.scale_nonneg j)
      · intro i
        refine Fin.cases hvL (fun j ↦ hliftL j) i
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · rw [realBox_smul_one_eq_const]
          apply (mem_realBox_const_iff_norm_le (norm_nonneg v) v).mpr
          simp
        · have hm := (mem_realBox_const_iff_norm_le
              (mul_nonneg (by norm_num) (cq.scale_nonneg j)) (lift j)).mpr
              (hliftnorm j)
          rw [realBox_smul_one_eq_const]
          simpa [scale, point] using hm
      · have hcq : ∏ j, cq.scale j ≤ minkowskiSecondConstant n * |Q.det| := by
          simpa [hqdet] using cq.product_le
        calc
          ∏ i, scale i = ‖v‖ * ((2 : ℝ) ^ n * ∏ j, cq.scale j) := by
            simp [scale, Fin.prod_univ_succ, Finset.prod_mul_distrib,
              Finset.prod_const]
          _ ≤ ‖v‖ * ((2 : ℝ) ^ n *
              (minkowskiSecondConstant n * |Q.det|)) := by
            gcongr
          _ = minkowskiSecondConstant (n + 1) * |(Matrix.of b).det| := by
            rw [minkowskiSecondConstant_succ, hfactor]
            ring

noncomputable def roundedTailLift {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (z : Fin n → ℤ) :
    Fin (n + 1) → ℝ :=
  rawTailLift B z -
    (roundedCoefficient ((rawTailLift B z) h / B h 0) : ℝ) •
      (fun i ↦ B i 0)

theorem deleteProjection_roundedTailLift {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hB : B h 0 ≠ 0)
    (z : Fin n → ℤ) :
    deleteProjection h (fun i ↦ B i 0) (roundedTailLift h B z) =
      Matrix.mulVec (projectedTail h B) (intCastVec z) := by
  rw [roundedTailLift, sub_eq_add_neg, ← neg_smul]
  rw [deleteProjection_add_smul h (fun i ↦ B i 0) (rawTailLift B z)
    (-(roundedCoefficient ((rawTailLift B z) h / B h 0) : ℝ)) hB]
  exact deleteProjection_rawTailLift h B z

theorem roundedTailLift_norm_le_two {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (z : Fin n → ℤ)
    (hh : |B h 0| = ‖(fun i ↦ B i 0)‖) (hB : B h 0 ≠ 0)
    (hshort : ‖(fun i ↦ B i 0)‖ ≤ ‖roundedTailLift h B z‖) :
    ‖roundedTailLift h B z‖ ≤
      2 * ‖Matrix.mulVec (projectedTail h B) (intCastVec z)‖ := by
  let x := rawTailLift B z
  let v : Fin (n + 1) → ℝ := fun i ↦ B i 0
  let a : ℝ := -(roundedCoefficient (x h / v h) : ℝ)
  have ha : |x h / v h + a| ≤ (1 : ℝ) / 2 := by
    change |x h / v h - (round (x h / v h) : ℝ)| ≤ (1 : ℝ) / 2
    simpa only [sub_eq_add_neg] using abs_sub_round (x h / v h)
  have hproj : ‖deleteProjection h v x‖ ≤
      ‖Matrix.mulVec (projectedTail h B) (intCastVec z)‖ := by
    rw [deleteProjection_rawTailLift]
  have hu := reducedLift_apply_le h v x
    ‖Matrix.mulVec (projectedTail h B) (intCastVec z)‖ a hh hB ha hproj
  have hlift : x + a • v = roundedTailLift h B z := by
    simp [x, v, a, roundedTailLift, sub_eq_add_neg]
  rw [hlift] at hu
  have hhalf : ‖(fun i ↦ B i 0)‖ / 2 ≤
      ‖Matrix.mulVec (projectedTail h B) (intCastVec z)‖ := by
    linarith
  linarith

theorem rawTailLift_mem_of_columns_mem {n : ℕ}
    (L : Submodule ℤ (Fin (n + 1) → ℝ))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hcol : ∀ j, (fun i ↦ B i j) ∈ L) (z : Fin n → ℤ) :
    rawTailLift B z ∈ L := by
  have heq : rawTailLift B z =
      ∑ j : Fin n, z j • (fun i ↦ B i j.succ) := by
    ext i
    rw [rawTailLift, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, intCastVec, mul_zero, zero_add,
      Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
    simpa only [smul_eq_mul] using
      Int.cast_smul_eq_zsmul ℝ (z j) (B i j.succ)
  rw [heq]
  apply Submodule.sum_mem
  intro j _
  exact L.smul_mem (z j) (hcol j.succ)

theorem roundedTailLift_mem_of_columns_mem {n : ℕ} (h : Fin (n + 1))
    (L : Submodule ℤ (Fin (n + 1) → ℝ))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hcol : ∀ j, (fun i ↦ B i j) ∈ L) (z : Fin n → ℤ) :
    roundedTailLift h B z ∈ L := by
  apply L.sub_mem (rawTailLift_mem_of_columns_mem L B hcol z)
  simpa only [Int.cast_smul_eq_zsmul] using
    L.smul_mem (roundedCoefficient ((rawTailLift B z) h / B h 0)) (hcol 0)

theorem roundedTailLift_linearIndependent {n : ℕ} (h : Fin (n + 1))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hB : B h 0 ≠ 0)
    (z : Fin n → Fin n → ℤ)
    (hli : LinearIndependent ℝ (fun j ↦
      Matrix.mulVec (projectedTail h B) (intCastVec (z j)))) :
    LinearIndependent ℝ (Fin.cons (fun i ↦ B i 0)
      (fun j ↦ roundedTailLift h B (z j))) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc i
  have hp := congrArg (deleteProjectionLinear h (fun i ↦ B i 0)) hc
  simp only [map_sum, map_smul, map_zero] at hp
  rw [Fin.sum_univ_succ] at hp
  simp only [Fin.cons_zero, Fin.cons_succ,
    deleteProjectionLinear_apply] at hp
  rw [deleteProjection_self h (fun i ↦ B i 0) hB] at hp
  simp_rw [deleteProjection_roundedTailLift h B hB] at hp
  simp only [smul_zero, zero_add] at hp
  have htail : ∀ j : Fin n, c j.succ = 0 := by
    exact fun j ↦ hli (fun j ↦ c j.succ) hp j
  have hc' := hc
  rw [Fin.sum_univ_succ] at hc'
  simp only [Fin.cons_zero, Fin.cons_succ] at hc'
  simp_rw [htail, zero_smul] at hc'
  simp only [Finset.sum_const_zero, add_zero] at hc'
  have hc0 : c 0 = 0 := by
    have hh := congrFun hc' h
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
    exact (mul_eq_zero.mp hh).resolve_right hB
  exact Fin.cases hc0 htail i

end Erdos3.BohrLattice.MinkowskiSecondBox

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NormalHyperplaneProjection
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem normalHyperplane_starProjection (ξ x : E) (hξ : ξ ≠ 0) :
    (normalFunctional ξ).ker.starProjection x =
      x - (inner ℝ ξ x / ‖ξ‖ ^ 2) • ξ := by
  have hn : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hξ)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change inner ℝ ξ (x - (inner ℝ ξ x / ‖ξ‖ ^ 2) • ξ) = 0
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hn, sub_self]
  · intro y hy
    have hy' : inner ℝ ξ y = 0 := hy
    rw [sub_sub_cancel, real_inner_smul_left, hy', mul_zero]

theorem normalHyperplane_height (ξ w : E) (hξ : ξ ≠ 0)
    (hw : inner ℝ ξ w = 1) :
    ‖w - (normalFunctional ξ).ker.starProjection w‖ = ‖ξ‖⁻¹ := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  rw [normalHyperplane_starProjection ξ w hξ, sub_sub_cancel, hw,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MinkowskiSecondInduction
noncomputable section
namespace OAI

section

namespace Erdos3.BohrLattice.MinkowskiDiagonalNormalization

open scoped BigOperators Matrix
open Erdos3.BohrLattice.BoxCertificate Set Submodule Module

noncomputable section

def divideCoordinates {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := x i / r i
  invFun x i := x i * r i
  left_inv x := by
    funext i
    exact div_mul_cancel₀ (x i) (hr i).ne'
  right_inv x := by
    funext i
    exact mul_div_cancel_right₀ (x i) (hr i).ne'
  map_add' x y := by
    funext i
    exact add_div (x i) (y i) (r i)
  map_smul' a x := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc]

@[simp] theorem divideCoordinates_apply {n : ℕ} (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (x : Fin n → ℝ) (i : Fin n) :
    divideCoordinates r hr x i = x i / r i := rfl

@[simp] theorem divideCoordinates_symm_apply {n : ℕ} (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (x : Fin n → ℝ) (i : Fin n) :
    (divideCoordinates r hr).symm x i = x i * r i := rfl

def normalizedBasis {n : ℕ} (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    Basis (Fin n) ℝ (Fin n → ℝ) :=
  b.map (divideCoordinates r hr)

@[simp] theorem normalizedBasis_apply {n : ℕ}
    (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (j i : Fin n) :
    normalizedBasis b r hr j i = b j i / r i := by
  simp [normalizedBasis]

theorem mem_realBox_mul_iff {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (s : ℝ) (_hs : 0 ≤ s) (x : Fin n → ℝ) :
    x ∈ realBox (fun i ↦ s * r i) ↔
      divideCoordinates r hr x ∈ realBox (fun _ ↦ s) := by
  constructor
  · intro hx
    constructor
    · intro i
      apply (le_div_iff₀ (hr i)).2
      simpa [mul_comm] using hx.1 i
    · intro i
      apply (div_le_iff₀ (hr i)).2
      simpa [mul_comm] using hx.2 i
  · intro hx
    constructor
    · intro i
      have hi := (le_div_iff₀ (hr i)).1 (hx.1 i)
      simpa [mul_comm] using hi
    · intro i
      have hi := (div_le_iff₀ (hr i)).1 (hx.2 i)
      simpa [mul_comm] using hi

theorem abs_det_normalizedBasis {n : ℕ}
    (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    |(Matrix.of (normalizedBasis b r hr)).det| =
      |(Matrix.of b).det| * (∏ i, r i)⁻¹ := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ (r i)⁻¹)
  have hmatrix : Matrix.of (normalizedBasis b r hr) = Matrix.of b * D := by
    ext j i
    change b j i / r i = ∑ k, b j k * D k i
    rw [Finset.sum_eq_single i]
    · simp [D, div_eq_mul_inv]
    · intro k _ hki
      simp [D, hki]
    · simp
  have hdetD : D.det = (∏ i, r i)⁻¹ := by
    simp [D, Finset.prod_inv_distrib]
  have hprod : 0 < ∏ i, r i := Finset.prod_pos fun i _ ↦ hr i
  rw [hmatrix, Matrix.det_mul, hdetD, abs_mul, abs_inv, abs_of_pos hprod]

theorem divideCoordinates_mem_span_iff {n : ℕ}
    (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (x : Fin n → ℝ) :
    divideCoordinates r hr x ∈ Submodule.span ℤ (Set.range (normalizedBasis b r hr)) ↔
      x ∈ Submodule.span ℤ (Set.range b) := by
  let e : (Fin n → ℝ) ≃ₗ[ℤ] (Fin n → ℝ) :=
    (divideCoordinates r hr).restrictScalars ℤ
  have hrange : Set.range (normalizedBasis b r hr) = e '' Set.range b := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨b i, ⟨i, rfl⟩, ?_⟩
      simp [e, normalizedBasis]
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      simp [e, normalizedBasis]
  change e x ∈ Submodule.span ℤ (Set.range (normalizedBasis b r hr)) ↔ _
  rw [hrange]
  exact Submodule.apply_mem_span_image_iff_mem_span e.injective

end

end Erdos3.BohrLattice.MinkowskiDiagonalNormalization

end

section

namespace Erdos3.BohrLattice.MinkowskiSecondBox

open scoped BigOperators Matrix
open Erdos3.BohrLattice.BoxCertificate Set Module Submodule

noncomputable section

theorem realBox_has_minkowskiSecondCertificate {n : ℕ}
    (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    Nonempty (BoxCertificate.SuccessiveProductCertificate
      (Submodule.span ℤ (Set.range b)).toAddSubgroup r
      (minkowskiSecondConstant n * |(Matrix.of b).det| *
        (∏ i, r i)⁻¹)) := by
  classical
  open Erdos3.BohrLattice.MinkowskiDiagonalNormalization in
    let b' := normalizedBasis b r hr
    let e := divideCoordinates r hr
    obtain ⟨C⟩ := cube_has_successiveProductCertificate b'
    let point : Fin n → Fin n → ℝ := fun i ↦ e.symm (C.point i)
    refine ⟨{
      scale := C.scale
      point := point
      scale_nonneg := C.scale_nonneg
      point_mem := ?_
      independent := ?_
      mem_scaledBox := ?_
      product_le := ?_ }⟩
    · intro i
      change point i ∈ Submodule.span ℤ (Set.range b)
      apply (divideCoordinates_mem_span_iff b r hr (point i)).mp
      simpa [point, e, b'] using C.point_mem i
    · apply LinearIndependent.of_comp e.toLinearMap
      convert C.independent using 1
      funext i
      simp [point, e]
    · intro i
      change point i ∈ realBox (fun j ↦ C.scale i * r j)
      apply (mem_realBox_mul_iff r hr (C.scale i) (C.scale_nonneg i) (point i)).mpr
      have hi : C.point i ∈ realBox (fun _ ↦ C.scale i) := by
        rw [← realBox_smul_one_eq_const]
        exact C.mem_scaledBox i
      simpa [point, e] using hi
    · simpa [b', abs_det_normalizedBasis, mul_assoc] using C.product_le

end

end Erdos3.BohrLattice.MinkowskiSecondBox

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ProjectedBasisSpan
noncomputable section
namespace OAI

section

namespace Erdos3.BohrLattice.MinkowskiSecondBox

open Module Submodule
open scoped BigOperators

theorem mem_first_span_of_projection_zero {n : ℕ}
    (b : Basis (Fin (n + 1)) ℝ (Fin (n + 1) → ℝ))
    (q : Basis (Fin n) ℝ (Fin n → ℝ))
    (π : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hzero : π (b 0) = 0) (htail : ∀ j, π (b j.succ) = q j)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ span ℤ (Set.range b)) (hπx : π x = 0) :
    x ∈ span ℤ ({b 0} : Set (Fin (n + 1) → ℝ)) := by
  classical
  rw [mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  have hp : ∑ j : Fin n, c j.succ • q j = 0 := by
    rw [map_sum, Fin.sum_univ_succ] at hπx
    simpa only [map_zsmul, hzero, htail, smul_zero, zero_add] using hπx
  have hc : ∀ j : Fin n, c j.succ = 0 :=
    Fintype.linearIndependent_iff.mp (q.linearIndependent.restrict_scalars' ℤ) _ hp
  rw [Fin.sum_univ_succ]
  simp only [hc, zero_smul, Finset.sum_const_zero, add_zero]
  exact smul_mem _ _ (subset_span (Set.mem_singleton _))

theorem span_fin_cons_of_projected_span {n : ℕ}
    (b : Basis (Fin (n + 1)) ℝ (Fin (n + 1) → ℝ))
    (q : Basis (Fin n) ℝ (Fin n → ℝ))
    (π : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hzero : π (b 0) = 0) (htail : ∀ j, π (b j.succ) = q j)
    (w : Fin n → Fin (n + 1) → ℝ)
    (hw : ∀ j, w j ∈ span ℤ (Set.range b))
    (hspan : span ℤ (Set.range (fun j => π (w j))) = span ℤ (Set.range q)) :
    span ℤ (Set.range (Fin.cons (b 0) w)) = span ℤ (Set.range b) := by
  classical
  let L := span ℤ (Set.range b)
  let S := span ℤ (Set.range (Fin.cons (b 0) w))
  have hfirst : b 0 ∈ S := subset_span ⟨0, rfl⟩
  have hwm : ∀ j, w j ∈ S := fun j => subset_span ⟨j.succ, rfl⟩
  have hsmall : span ℤ ({b 0} : Set (Fin (n + 1) → ℝ)) ≤ S := by
    exact span_le.mpr (fun x hx => (Set.mem_singleton_iff.mp hx) ▸ hfirst)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Fin.cases (subset_span (Set.mem_range_self 0)) hw i
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine Fin.cases hfirst (fun k => ?_) i
    change b k.succ ∈ S
    have hk : q k ∈ span ℤ (Set.range (fun j => π (w j))) := by
      rw [hspan]
      exact subset_span (Set.mem_range_self k)
    rw [mem_span_range_iff_exists_fun] at hk
    obtain ⟨c, hc⟩ := hk
    let y := ∑ j, c j • w j
    have hyL : y ∈ L := sum_mem (fun j _ => smul_mem _ _ (hw j))
    have hyS : y ∈ S := sum_mem (fun j _ => smul_mem _ _ (hwm j))
    have hdiff : b k.succ - y ∈ L :=
      sub_mem (subset_span (Set.mem_range_self k.succ)) hyL
    have hπdiff : π (b k.succ - y) = 0 := by
      rw [map_sub, htail]
      change q k - π (∑ j, c j • w j) = 0
      rw [map_sum]
      simp only [map_zsmul, hc, sub_self]
    have hm := mem_first_span_of_projection_zero b q π hzero htail hdiff hπdiff
    have hadd := S.add_mem (hsmall hm) hyS
    simpa only [sub_add_cancel] using hadd

end Erdos3.BohrLattice.MinkowskiSecondBox

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NormalizedSupportPlateau
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {J : Type*} [Fintype J]

noncomputable def normalizedSupportPlateau (H : ℝ) (x : J → ℝ) : ℝ :=
  linearCutoff H (1 / 4) ‖x‖

theorem normalizedSupportPlateau_range (H : ℝ) (x : J → ℝ) :
    0 ≤ normalizedSupportPlateau H x ∧ normalizedSupportPlateau H x ≤ 1 :=
  linearCutoff_range _ _ _

theorem normalizedSupportPlateau_one {H : ℝ} (hH : 0 ≤ H) (x : J → ℝ)
    (hx : ∀ j, |x j| ≤ H) : normalizedSupportPlateau H x = 1 := by
  apply linearCutoff_eq_one _ _ (by norm_num)
  exact (pi_norm_le_iff_of_nonneg hH).mpr (by simpa only [Real.norm_eq_abs] using hx)

theorem normalizedSupportPlateau_support {H : ℝ} (x : J → ℝ)
    (hx : normalizedSupportPlateau H x ≠ 0) : ∀ j, |x j| < H + 1 / 4 := by
  have hn : ‖x‖ < H + 1 / 4 := by
    apply lt_of_not_ge
    intro h
    apply hx
    exact linearCutoff_eq_zero H (1 / 4) (by simpa using h)
  intro j
  have hj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
  exact hj.trans_lt hn

theorem normalizedSupportPlateau_lipschitz (H : ℝ) :
    LipschitzWith 4 (normalizedSupportPlateau (J := J) H) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (linearCutoff_lipschitz H (1 / 4) (by norm_num)).dist_le_mul ‖x‖ ‖y‖
  norm_num only [NNReal.coe_inv, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    one_div, inv_inv] at h
  exact h.trans (mul_le_mul_of_nonneg_left (dist_norm_norm_le x y) (by norm_num))

theorem normalizedSupportPlateau_grid_one {H : ℝ} (hH : 0 ≤ H) {K : ℕ} (hK : 0 < K)
    (center z : J → ℤ) (hz : ∀ j, |(z j : ℝ) - center j| ≤ H * K) :
    normalizedSupportPlateau H (fun j => ((z j : ℝ) - center j) / K) = 1 := by
  apply normalizedSupportPlateau_one hH
  intro j
  rw [abs_div, abs_of_pos (show (0 : ℝ) < K by exact_mod_cast hK)]
  exact (div_le_iff₀ (show (0 : ℝ) < K by exact_mod_cast hK)).mpr (hz j)

theorem normalizedSupportPlateau_grid_support {H : ℝ} {K : ℕ} (hK : 0 < K)
    (center z : J → ℤ)
    (hz : normalizedSupportPlateau H (fun j => ((z j : ℝ) - center j) / K) ≠ 0) :
    ∀ j, |(z j : ℝ) - center j| ≤ (H + 1 / 4) * K := by
  have h := normalizedSupportPlateau_support _ hz
  intro j
  have hj := h j
  rw [abs_div, abs_of_pos (show (0 : ℝ) < K by exact_mod_cast hK)] at hj
  exact ((div_lt_iff₀ (show (0 : ℝ) < K by exact_mod_cast hK)).mp hj).le

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ReducedLatticeBasis
noncomputable section
namespace OAI

section

namespace Erdos3.BohrLattice.MinkowskiSecondBox

open scoped BigOperators Matrix
open Erdos3.BohrLattice.BoxCertificate Set Module Submodule

theorem exists_integral_spanning_product_certificate :
    ∀ {n : ℕ} (b : Basis (Fin n) ℝ (Fin n → ℝ)),
      ∃ C : SuccessiveProductCertificate
        (span ℤ (Set.range b)).toAddSubgroup (fun _ ↦ 1)
        (minkowskiSecondConstant n * |(Matrix.of b).det|),
      span ℤ (Set.range C.point) = span ℤ (Set.range b) := by
  intro n
  induction n with
  | zero =>
      intro b
      refine ⟨{
        scale := fun i ↦ Fin.elim0 i
        point := fun i ↦ Fin.elim0 i
        scale_nonneg := fun i ↦ Fin.elim0 i
        point_mem := fun i ↦ Fin.elim0 i
        independent := linearIndependent_empty_type
        mem_scaledBox := fun i ↦ Fin.elim0 i
        product_le := ?_ }, ?_⟩
      · simp [minkowskiSecondConstant]
      · simp
  | succ n ih =>
      intro b
      classical
      let L : Submodule ℤ (Fin (n + 1) → ℝ) := span ℤ (Set.range b)
      obtain ⟨v, hvL, hv0, hvmin⟩ := exists_shortest_nonzero_of_basis b
      let vL : L := ⟨v, hvL⟩
      have hvL0 : vL ≠ 0 := by
        intro h
        apply hv0
        exact congrArg Subtype.val h
      have hμpos : ∀ x : L, x ≠ 0 → 0 < ‖(x : Fin (n + 1) → ℝ)‖ := by
        intro x hx
        exact norm_pos_iff.mpr (by
          intro h
          apply hx
          exact Subtype.ext h)
      have hμhom : ∀ (c : ℤ), 0 < c → ∀ x : L,
          ‖((c • x : L) : Fin (n + 1) → ℝ)‖ =
            (c : ℝ) * ‖(x : Fin (n + 1) → ℝ)‖ := by
        intro c hc x
        have hcast : (((c • x : L) : Fin (n + 1) → ℝ)) =
            (c : ℝ) • (x : Fin (n + 1) → ℝ) := by
          ext i
          simp
        rw [hcast]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos]
        exact_mod_cast hc
      have hμmin : ∀ x : L, x ≠ 0 →
          ‖(vL : Fin (n + 1) → ℝ)‖ ≤ ‖(x : Fin (n + 1) → ℝ)‖ := by
        intro x hx
        exact hvmin x x.property (by
          intro h
          apply hx
          exact Subtype.ext h)
      obtain ⟨-, Bz, hBz0⟩ :=
        Erdos3.BohrLattice.PrimitiveExtension.shortest_zspan_vector_primitive_and_extends
          (Nat.succ_pos n) b vL hvL0
          (fun x : L ↦ ‖(x : Fin (n + 1) → ℝ)‖) hμpos hμhom hμmin
      let b' : Basis (Fin (n + 1)) ℝ (Fin (n + 1) → ℝ) :=
        Bz.ofZLatticeBasis ℝ L
      have hb'0 : b' 0 = v := by
        rw [show b' 0 = ((Bz 0 : L) : Fin (n + 1) → ℝ) by
          exact Basis.ofZLatticeBasis_apply ℝ L Bz 0]
        exact congrArg Subtype.val (by simpa using hBz0)
      have hb'span : span ℤ (Set.range b') = L := by
        exact Bz.ofZLatticeBasis_span ℝ L
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (Matrix.of b')ᵀ
      have hMdet : M.det ≠ 0 := by
        have hbdet : (Pi.basisFun ℝ (Fin (n + 1))).det b' ≠ 0 :=
          (AlternatingMap.map_basis_ne_zero_iff b'
            (Pi.basisFun ℝ (Fin (n + 1))).det).mpr
              (Pi.basisFun ℝ (Fin (n + 1))).det_ne_zero
        rw [Pi.basisFun_det_apply] at hbdet
        simpa only [M, Matrix.det_transpose] using hbdet
      obtain ⟨h, hh⟩ := exists_abs_apply_eq_norm v
      have hvh : v h ≠ 0 := by
        intro hz
        have : ‖v‖ = 0 := by simpa [hz] using hh.symm
        exact hv0 (norm_eq_zero.mp this)
      have hMh0 : M h 0 ≠ 0 := by
        simpa [M, Matrix.of_apply, Function.swap, hb'0] using hvh
      let Q : Matrix (Fin n) (Fin n) ℝ := projectedTail h M
      have hQdet : Q.det ≠ 0 := projectedTail_det_ne_zero h M hMdet hMh0
      let qB : Basis (Fin n) ℝ (Fin n → ℝ) := projectedTailBasis h M hMdet hMh0
      obtain ⟨cq, hcqspan⟩ := ih qB
      have hQpoint : ∀ j, ∃ z : Fin n → ℤ,
          Matrix.mulVec Q (intCastVec z) = cq.point j := by
        intro j
        have hm := cq.point_mem j
        change cq.point j ∈ span ℤ (Set.range qB) at hm
        rw [Submodule.mem_span_range_iff_exists_fun] at hm
        obtain ⟨z, hz⟩ := hm
        refine ⟨z, ?_⟩
        rw [← hz]
        ext i
        simp [Q, qB, Matrix.mulVec, dotProduct, intCastVec, mul_comm]
      choose z hz using hQpoint
      let raw : Fin n → Fin (n + 1) → ℝ := fun j ↦ rawTailLift M (z j)
      let a : Fin n → ℤ := fun j ↦ -roundedCoefficient (raw j h / v h)
      let lift : Fin n → Fin (n + 1) → ℝ :=
        fun j ↦ raw j + (a j) • v
      let scale : Fin (n + 1) → ℝ := Fin.cons ‖v‖ (fun j ↦ 2 * cq.scale j)
      let point : Fin (n + 1) → Fin (n + 1) → ℝ := Fin.cons v lift
      have hraw_eq : ∀ j, raw j = ∑ k, (z j k) • b' k.succ := by
        intro j
        ext i
        simp [raw, rawTailLift, M, Matrix.mulVec, dotProduct, intCastVec,
          Fin.sum_univ_succ, mul_comm]
      have hrawL : ∀ j, raw j ∈ L := by
        intro j
        rw [hraw_eq]
        rw [← hb'span]
        apply sum_mem
        intro k hk
        exact smul_mem _ _ (subset_span (Set.mem_range_self k.succ))
      have hliftL : ∀ j, lift j ∈ L := by
        intro j
        change raw j + (a j) • v ∈ L
        exact add_mem (hrawL j) (smul_mem L (a j) hvL)
      have hcol0 : (fun i ↦ M i 0) = v := by
        funext i
        simp [M, Matrix.of_apply, Function.swap, hb'0]
      have hproj_raw : ∀ j, deleteProjection h v (raw j) = cq.point j := by
        intro j
        rw [← hcol0]
        rw [deleteProjection_rawTailLift]
        exact hz j
      have hproj_lift : ∀ j, deleteProjection h v (lift j) = cq.point j := by
        intro j
        change deleteProjection h v (raw j + (a j) • v) = cq.point j
        have hcast : (a j) • v = (a j : ℝ) • v := by
          ext i
          simp
        rw [hcast, deleteProjection_add_smul h v (raw j) (a j : ℝ) hvh]
        exact hproj_raw j
      have hqnorm : ∀ j, ‖cq.point j‖ ≤ cq.scale j := by
        intro j
        apply (mem_realBox_const_iff_norm_le (cq.scale_nonneg j) _).mp
        rw [← realBox_smul_one_eq_const]
        exact cq.mem_scaledBox j
      have ha : ∀ j, |raw j h / v h + (a j : ℝ)| ≤ (1 : ℝ) / 2 := by
        intro j
        simpa [a, sub_eq_add_neg] using
          abs_sub_roundedCoefficient_le_half (raw j h / v h)
      have hlift_upper : ∀ j, ‖lift j‖ ≤ cq.scale j + ‖v‖ / 2 := by
        intro j
        have hcast : (a j) • v = (a j : ℝ) • v := by
          ext i
          simp
        change ‖raw j + (a j) • v‖ ≤ cq.scale j + ‖v‖ / 2
        rw [hcast]
        exact reducedLift_apply_le h v (raw j) (cq.scale j) (a j : ℝ)
          hh hvh (ha j) ((congrArg norm (hproj_raw j)).le.trans (hqnorm j))
      have hlift0 : ∀ j, lift j ≠ 0 := by
        intro j hj
        apply cq.independent.ne_zero j
        rw [← hproj_lift j, hj]
        ext i
        simp [deleteProjection]
      have hshortlift : ∀ j, ‖v‖ ≤ ‖lift j‖ := by
        intro j
        exact hvmin (lift j) (hliftL j) (hlift0 j)
      have hliftnorm : ∀ j, ‖lift j‖ ≤ 2 * cq.scale j := by
        intro j
        have hu := hlift_upper j
        have hs := hshortlift j
        linarith
      have hind : LinearIndependent ℝ point := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hprojrel : ∑ j, g j.succ • cq.point j = 0 := by
          have hm := congrArg (deleteProjectionLinear h v) hg
          rw [map_sum] at hm
          rw [Fin.sum_univ_succ] at hm
          simp only [point, Fin.cons_zero, Fin.cons_succ] at hm
          rw [map_smul, deleteProjectionLinear_apply,
            deleteProjection_self h v hvh, smul_zero, zero_add] at hm
          simp only [map_smul, deleteProjectionLinear_apply, map_zero] at hm
          simp_rw [hproj_lift] at hm
          exact hm
        have htail : ∀ j : Fin n, g j.succ = 0 :=
          (Fintype.linearIndependent_iff.mp cq.independent) _ hprojrel
        refine Fin.cases ?_ htail i
        rw [Fin.sum_univ_succ] at hg
        simp only [point, Fin.cons_zero, Fin.cons_succ] at hg
        simp_rw [htail] at hg
        simp only [zero_smul, Finset.sum_const_zero, add_zero] at hg
        exact (smul_eq_zero.mp hg).resolve_right hv0
      have hqdet : |(Matrix.of qB).det| = |Q.det| := by
        have hmat : Matrix.of qB = Qᵀ := by
          ext i j
          simp [qB, Q, Matrix.of_apply, Matrix.col]
        rw [hmat, Matrix.det_transpose]
      have hMabs : |M.det| = |(Matrix.of b).det| := by
        have hchange := abs_det_zspan_basis_eq b Bz
        have hmat : Matrix.of (((↑) : L → (Fin (n + 1) → ℝ)) ∘ Bz) =
            Matrix.of b' := by
          ext i j
          simp [b', Matrix.of_apply]
        rw [hmat] at hchange
        simpa only [M, Matrix.det_transpose] using hchange
      have hfactor : |(Matrix.of b).det| = ‖v‖ * |Q.det| := by
        rw [← hMabs]
        have hd := abs_det_eq_abs_pivot_mul_abs_det_projectedTail h M hMh0
        have hentry : M h 0 = v h := congrFun hcol0 h
        rw [hentry, hh] at hd
        simpa [Q] using hd
      have hspan : span ℤ (Set.range point) = L := by
        have hz : deleteProjectionLinear h v (b' 0) = 0 := by
          rw [hb'0, deleteProjectionLinear_apply, deleteProjection_self h v hvh]
        have ht : ∀ j, deleteProjectionLinear h v (b' j.succ) = qB j := by
          intro j
          ext i
          simp [qB, projectedTail, M, deleteProjection, Function.swap, hb'0]
        have hw : ∀ j, lift j ∈ span ℤ (Set.range b') := by
          intro j
          rw [hb'span]
          exact hliftL j
        have hs : span ℤ (Set.range (fun j => deleteProjectionLinear h v (lift j))) =
            span ℤ (Set.range qB) := by
          simpa only [deleteProjectionLinear_apply, hproj_lift] using hcqspan
        have hhspan := span_fin_cons_of_projected_span b' qB
          (deleteProjectionLinear h v) hz ht lift hw hs
        simpa only [hb'0, hb'span] using hhspan
      refine ⟨{
        scale := scale
        point := point
        scale_nonneg := ?_
        point_mem := ?_
        independent := hind
        mem_scaledBox := ?_
        product_le := ?_ }, hspan⟩
      · intro i
        refine Fin.cases (norm_nonneg v) (fun j ↦ ?_) i
        exact mul_nonneg (by norm_num) (cq.scale_nonneg j)
      · intro i
        refine Fin.cases hvL (fun j ↦ hliftL j) i
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · rw [realBox_smul_one_eq_const]
          apply (mem_realBox_const_iff_norm_le (norm_nonneg v) v).mpr
          simp
        · have hm := (mem_realBox_const_iff_norm_le
              (mul_nonneg (by norm_num) (cq.scale_nonneg j)) (lift j)).mpr
              (hliftnorm j)
          rw [realBox_smul_one_eq_const]
          simpa [scale, point] using hm
      · have hcq : ∏ j, cq.scale j ≤ minkowskiSecondConstant n * |Q.det| := by
          simpa [hqdet] using cq.product_le
        calc
          ∏ i, scale i = ‖v‖ * ((2 : ℝ) ^ n * ∏ j, cq.scale j) := by
            simp [scale, Fin.prod_univ_succ, Finset.prod_mul_distrib,
              Finset.prod_const]
          _ ≤ ‖v‖ * ((2 : ℝ) ^ n *
              (minkowskiSecondConstant n * |Q.det|)) := by
            gcongr
          _ = minkowskiSecondConstant (n + 1) * |(Matrix.of b).det| := by
            rw [minkowskiSecondConstant_succ, hfactor]
            ring

theorem exists_same_lattice_basis_norm_product_le {n : ℕ}
    (b : Basis (Fin n) ℝ (Fin n → ℝ)) :
    ∃ c : Basis (Fin n) ℝ (Fin n → ℝ),
      span ℤ (Set.range c) = span ℤ (Set.range b) ∧
      (∏ i, ‖c i‖) ≤ minkowskiSecondConstant n * |(Matrix.of b).det| := by
  obtain ⟨C, hspan⟩ := exists_integral_spanning_product_certificate b
  let c := basisOfLinearIndependentOfCardEqFinrank' C.point C.independent (by simp)
  have hc : ∀ i, c i = C.point i := by intro i; simp [c]
  refine ⟨c, ?_, ?_⟩
  · simpa only [show (c : Fin n → Fin n → ℝ) = C.point from funext hc] using hspan
  · apply le_trans (b := ∏ i, C.scale i) _ C.product_le
    apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
    rw [hc]
    apply (mem_realBox_const_iff_norm_le (C.scale_nonneg i) _).mp
    simpa only [realBox_smul_one_eq_const] using C.mem_scaledBox i

end Erdos3.BohrLattice.MinkowskiSecondBox

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.PlateauFourierMode
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

variable {J : Type*} [Fintype J]

noncomputable def realLinearCharacter (ω x : J → ℝ) : ℂ :=
  CircleFourier.character ((∑ j, ω j * x j : ℝ) : CircleFourier.Circle)

theorem realLinearCharacter_norm (ω x : J → ℝ) : ‖realLinearCharacter ω x‖ = 1 :=
  CircleFourier.norm_character _

theorem realLinearCharacter_lipschitz (ω : J → ℝ) (W : ℝ≥0)
    (hW : ∀ j, |ω j| ≤ W) :
    LipschitzWith (CircleFourier.characterLipConstant * (Fintype.card J * W))
      (realLinearCharacter ω) := by
  have hlin : LipschitzWith (Fintype.card J * W) (fun x : J → ℝ => ∑ j, ω j * x j) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, |ω j * x j - ω j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : J, (W : ℝ) * dist x y := by
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_sub, abs_mul]
        exact mul_le_mul (hW j) (by simpa only [Real.dist_eq] using dist_le_pi_dist x y j)
          (abs_nonneg _) W.coe_nonneg
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast]; ring
  have hquot : LipschitzWith 1 (fun x : ℝ => (x : CircleFourier.Circle)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← AddCircle.coe_sub, NNReal.coe_one, one_mul, dist_eq_norm]
    exact QuotientAddGroup.norm_mk_le_norm
  have hc := CircleFourier.character_lipschitz.comp (hquot.comp hlin)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [one_mul, Function.comp_def, realLinearCharacter] using hc.dist_le_mul x y

noncomputable def plateauFourierMode (H : ℝ) (ω x : J → ℝ) : ℂ :=
  (normalizedSupportPlateau H x : ℂ) * realLinearCharacter ω x

theorem plateauFourierMode_norm (H : ℝ) (ω x : J → ℝ) : ‖plateauFourierMode H ω x‖ ≤ 1 := by
  rw [plateauFourierMode, norm_mul, realLinearCharacter_norm, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (normalizedSupportPlateau_range H x).1]
  exact (normalizedSupportPlateau_range H x).2

theorem plateauFourierMode_lipschitz (H : ℝ) (ω : J → ℝ) (W : ℝ≥0)
    (hW : ∀ j, |ω j| ≤ W) :
    LipschitzWith (CircleFourier.characterLipConstant * (Fintype.card J * W) + 4)
      (plateauFourierMode H ω) := by
  have hp : LipschitzWith 4 (fun x : J → ℝ => (normalizedSupportPlateau H x : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using
      (normalizedSupportPlateau_lipschitz (J := J) H).dist_le_mul x y
  have hc := lipschitz_mul_of_bounds (fun x : J → ℝ => (normalizedSupportPlateau H x : ℂ))
      (realLinearCharacter ω) hp (realLinearCharacter_lipschitz ω W hW)
      (Bf := 1) (Bg := 1)
      (fun x => by
        rw [Complex.norm_real, Real.norm_of_nonneg (normalizedSupportPlateau_range H x).1]
        exact (normalizedSupportPlateau_range H x).2)
      (fun x => (realLinearCharacter_norm ω x).le)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [one_mul, plateauFourierMode] using hc.dist_le_mul x y

noncomputable def rationalGridPhase (D : ℕ) [NeZero D] (a : J → ℤ) (r : J → ZMod D) : ℂ :=
  CircleFourier.character (ZMod.toAddCircle (∑ j, (a j : ZMod D) * r j))

theorem rationalGridPhase_norm (D : ℕ) [NeZero D] (a : J → ℤ) (r : J → ZMod D) :
    ‖rationalGridPhase D a r‖ = 1 := CircleFourier.norm_character _

theorem rationalGridPhase_intCast (D : ℕ) [NeZero D] (a z : J → ℤ) :
    rationalGridPhase D a (integerGridResidue D z) =
      realLinearCharacter (fun j => (a j : ℝ) / D) (fun j => (z j : ℝ)) := by
  have he : (∑ j, (a j : ZMod D) * (z j : ZMod D)) = ((∑ j, a j * z j : ℤ) : ZMod D) := by
    simp only [Int.cast_sum, Int.cast_mul]
  unfold rationalGridPhase integerGridResidue realLinearCharacter
  rw [he, ZMod.toAddCircle_intCast]
  congr 2
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem plateau_grid_character_split (H : ℝ) {K M D : ℕ} [NeZero M] [NeZero D]
    (hK : 0 < K) (k : J → Fin M) (a : J → ℤ) (ω : J → ℝ)
    (hfreq : ∀ j, ((k j).val : ℝ) / M = (a j : ℝ) / D + ω j / K)
    (shift z : J → ℤ) :
    (normalizedSupportPlateau H (fun j => ((z j : ℝ) - shift j) / K) : ℂ) *
        (rectangularGridCharacter M k shift * star (rectangularGridCharacter M k z)) =
      rationalGridPhase D a (integerGridResidue D (shift - z)) *
        plateauFourierMode H (fun j => -ω j) (fun j => ((z j : ℝ) - shift j) / K) := by
  have hK0 : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  have hphase : (∑ j, ((k j).val : ℝ) / M * ((shift j : ℝ) - z j)) =
      (∑ j, (a j : ℝ) / D * ((shift j : ℝ) - z j)) +
        ∑ j, -ω j * (((z j : ℝ) - shift j) / K) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hfreq j]
    field_simp [hK0]
    ring
  rw [← rectangularGridCharacter_sub, rectangularGridCharacter_eq,
    rationalGridPhase_intCast, plateauFourierMode]
  simp only [realLinearCharacter, Pi.sub_apply, Int.cast_sub]
  rw [hphase, AddCircle.coe_add, CircleFourier.character_add]
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ShortGeneratingBasisBound
noncomputable section
namespace OAI

section

namespace Erdos3.BohrLattice.MinkowskiSecondBox

open Module Submodule
open scoped BigOperators

theorem basis_norm_le_of_integral_combination {n : ℕ}
    (b : Basis (Fin n) ℝ (Fin n → ℝ)) {C : ℝ}
    (hprod : (∏ j, ‖b j‖) ≤ C * |(Matrix.of b).det|)
    (c : Fin n → ℤ) (i : Fin n) (hci : c i ≠ 0) :
    ‖b i‖ ≤ (n.factorial : ℝ) * C * ‖∑ j, c j • b j‖ := by
  classical
  let x := ∑ j, c j • b j
  let H := Function.update (fun j => ‖b j‖) i ‖x‖
  have hentry : ∀ j k, |((Matrix.of b).updateRow i x) j k| ≤ H j := by
    intro j k
    by_cases hji : j = i
    · subst j
      simpa only [Matrix.updateRow_self, H, Function.update_self] using abs_apply_le_norm x k
    · simpa only [Matrix.updateRow_ne hji, Matrix.of_apply, H, Function.update_of_ne hji]
        using abs_apply_le_norm (b j) k
  have hx : x = ∑ j, (c j : ℝ) • b j := by
    simp only [x, Int.cast_smul_eq_zsmul]
  have hdetx : ((Matrix.of b).updateRow i x).det = (c i : ℝ) * (Matrix.of b).det := by
    rw [hx]
    exact Matrix.det_updateRow_sum (Matrix.of b) i (fun j => (c j : ℝ))
  have hH : (∏ j, H j) = ‖x‖ * ∏ j ∈ Finset.univ.erase i, ‖b j‖ := by
    rw [← Finset.mul_prod_erase Finset.univ H (Finset.mem_univ i)]
    rw [show H i = ‖x‖ by simp [H]]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  have hbound := Erdos3.matrix_det_abs_le_row_bounds ((Matrix.of b).updateRow i x) H hentry
  rw [hdetx, abs_mul, hH, Fintype.card_fin] at hbound
  have hci1 : (1 : ℝ) ≤ |(c i : ℝ)| := by exact_mod_cast Int.one_le_abs hci
  have hdet : 0 < |(Matrix.of b).det| := by
    apply abs_pos.mpr
    have h := (AlternatingMap.map_basis_ne_zero_iff b (Pi.basisFun ℝ (Fin n)).det).mpr
      (Pi.basisFun ℝ (Fin n)).det_ne_zero
    simpa only [Pi.basisFun_det_apply] using h
  have hdetle : |(Matrix.of b).det| ≤
      (n.factorial : ℝ) * (‖x‖ * ∏ j ∈ Finset.univ.erase i, ‖b j‖) := by
    exact (le_mul_of_one_le_left hdet.le hci1).trans hbound
  have hmul : ‖b i‖ * |(Matrix.of b).det| ≤
      ((n.factorial : ℝ) * C * ‖∑ j, c j • b j‖) * |(Matrix.of b).det| := by
    calc
      ‖b i‖ * |(Matrix.of b).det| ≤ ‖b i‖ *
          ((n.factorial : ℝ) * (‖x‖ * ∏ j ∈ Finset.univ.erase i, ‖b j‖)) :=
        mul_le_mul_of_nonneg_left hdetle (norm_nonneg _)
      _ = (n.factorial : ℝ) * ‖x‖ * (∏ j, ‖b j‖) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j => ‖b j‖) (Finset.mem_univ i)]
        ring
      _ ≤ (n.factorial : ℝ) * ‖x‖ * (C * |(Matrix.of b).det|) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      _ = ((n.factorial : ℝ) * C * ‖∑ j, c j • b j‖) * |(Matrix.of b).det| := by
        dsimp only [x]
        ring
  nlinarith

theorem basis_norm_le_of_short_spanning_family {n : ℕ} {A : Type*}
    (b : Basis (Fin n) ℝ (Fin n → ℝ)) {C R : ℝ} (hC : 0 ≤ C)
    (hprod : (∏ j, ‖b j‖) ≤ C * |(Matrix.of b).det|)
    (v : A → Fin n → ℝ) (hspan : span ℝ (Set.range v) = ⊤)
    (hmem : ∀ a, v a ∈ span ℤ (Set.range b)) (hnorm : ∀ a, ‖v a‖ ≤ R)
    (i : Fin n) : ‖b i‖ ≤ (n.factorial : ℝ) * C * R := by
  classical
  have hex : ∃ a, b.coord i (v a) ≠ 0 := by
    by_contra! h
    have hs : span ℝ (Set.range v) ≤ LinearMap.ker (b.coord i) := by
      apply span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact LinearMap.mem_ker.mpr (h a)
    rw [hspan] at hs
    have hz := LinearMap.mem_ker.mp (hs (show b i ∈ (⊤ : Submodule ℝ (Fin n → ℝ)) from trivial))
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, one_ne_zero] at hz
  obtain ⟨a, ha⟩ := hex
  have hm := hmem a
  rw [mem_span_range_iff_exists_fun] at hm
  obtain ⟨c, hc⟩ := hm
  have hci : c i ≠ 0 := by
    intro hz
    apply ha
    rw [← hc, map_sum]
    simp only [map_zsmul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    simp [hz]
  have hb := basis_norm_le_of_integral_combination b hprod c i hci
  rw [hc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (hnorm a) (mul_nonneg (Nat.cast_nonneg _) hC))

theorem abs_det_eq_of_same_integer_span {n : ℕ}
    (b c : Basis (Fin n) ℝ (Fin n → ℝ))
    (hspan : span ℤ (Set.range b) = span ℤ (Set.range c)) :
    |(Matrix.of b).det| = |(Matrix.of c).det| := by
  have hcov (d : Basis (Fin n) ℝ (Fin n → ℝ)) :
      ZLattice.covolume (span ℤ (Set.range d)) = |(Matrix.of d).det| := by
    simpa only [Function.comp_def, Basis.restrictScalars_apply] using
      ZLattice.covolume_eq_det (span ℤ (Set.range d)) (d.restrictScalars ℤ)
  rw [← hcov b, hspan, hcov c]

theorem exists_short_same_lattice_basis {n : ℕ} {A : Type*}
    (b : Basis (Fin n) ℝ (Fin n → ℝ)) (v : A → Fin n → ℝ) {R : ℝ}
    (hspan : span ℝ (Set.range v) = ⊤)
    (hmem : ∀ a, v a ∈ span ℤ (Set.range b)) (hnorm : ∀ a, ‖v a‖ ≤ R) :
    ∃ c : Basis (Fin n) ℝ (Fin n → ℝ),
      span ℤ (Set.range c) = span ℤ (Set.range b) ∧
      (∏ i, ‖c i‖) ≤ minkowskiSecondConstant n * |(Matrix.of c).det| ∧
      ∀ i, ‖c i‖ ≤ (n.factorial : ℝ) * minkowskiSecondConstant n * R := by
  obtain ⟨c, hc, hp⟩ := exists_same_lattice_basis_norm_product_le b
  rw [← abs_det_eq_of_same_integer_span c b hc] at hp
  refine ⟨c, hc, hp, ?_⟩
  apply basis_norm_le_of_short_spanning_family c (minkowskiSecondConstant_nonneg n) hp v hspan
  · intro a
    rw [hc]
    exact hmem a
  · exact hnorm

end Erdos3.BohrLattice.MinkowskiSecondBox

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.EuclideanShortLatticeBasis
noncomputable section
namespace OAI

section

namespace Erdos3

open Module MeasureTheory
open scoped BigOperators

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

noncomputable def orthonormalChart (b : OrthonormalBasis I ℝ E) : (I → ℝ) ≃L[ℝ] E :=
  (EuclideanSpace.equiv I ℝ).symm.trans b.repr.toContinuousLinearEquiv.symm

omit [FiniteDimensional ℝ E] in
theorem orthonormalChart_norm_le (b : OrthonormalBasis I ℝ E) (x : I → ℝ) :
    ‖orthonormalChart b x‖ ≤ (Fintype.card I : ℝ) * ‖x‖ := by
  change ‖b.repr.symm ((EuclideanSpace.equiv I ℝ).symm x)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  calc
    _ ≤ ∑ i, |x i| := euclidean_norm_le_sum_abs _
    _ ≤ ∑ _i : I, ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    _ = _ := by simp

omit [FiniteDimensional ℝ E] in
theorem orthonormalChart_symm_norm_le (b : OrthonormalBasis I ℝ E) (x : E) :
    ‖(orthonormalChart b).symm x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  have h := PiLp.norm_apply_le (b.repr x) i
  simpa [orthonormalChart] using h

noncomputable def orthonormalCoordinateLattice (Λ : Submodule ℤ E)
    (b : OrthonormalBasis I ℝ E) : Submodule ℤ (I → ℝ) :=
  ZLattice.comap ℝ Λ (orthonormalChart b).toLinearMap

instance orthonormalCoordinateLattice_discrete (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (b : OrthonormalBasis I ℝ E) : DiscreteTopology (orthonormalCoordinateLattice Λ b) :=
  inferInstanceAs (DiscreteTopology (ZLattice.comap ℝ Λ (orthonormalChart b).toLinearMap))

instance orthonormalCoordinateLattice_full (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : OrthonormalBasis I ℝ E) :
    IsZLattice ℝ (orthonormalCoordinateLattice Λ b) :=
  inferInstanceAs (IsZLattice ℝ (ZLattice.comap ℝ Λ (orthonormalChart b).toLinearMap))

variable [MeasurableSpace E] [BorelSpace E]

theorem orthonormalChart_measurePreserving (b : OrthonormalBasis I ℝ E) :
    MeasurePreserving (orthonormalChart b) :=
  b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp I)

theorem orthonormalCoordinateLattice_covolume (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : OrthonormalBasis I ℝ E) :
    ZLattice.covolume (orthonormalCoordinateLattice Λ b) = ZLattice.covolume Λ :=
  ZLattice.covolume_comap Λ volume volume (orthonormalChart_measurePreserving b)

end Erdos3

end

section

namespace Erdos3

open Module Submodule MeasureTheory BohrLattice.MinkowskiSecondBox
open scoped BigOperators

theorem exists_short_euclidean_lattice_basis {E A : Type*} {n : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (o : OrthonormalBasis (Fin n) ℝ E) (v : A → E) {R : ℝ}
    (hspan : span ℝ (Set.range v) = ⊤) (hmem : ∀ a, v a ∈ Λ)
    (hnorm : ∀ a, ‖v a‖ ≤ R) :
    ∃ b : Basis (Fin n) ℝ E,
      span ℤ (Set.range b) = Λ ∧
      (∏ i, ‖b i‖) ≤ (n : ℝ) ^ n * minkowskiSecondConstant n * ZLattice.covolume Λ ∧
      ∀ i, ‖b i‖ ≤ (n : ℝ) * n.factorial * minkowskiSecondConstant n * R := by
  classical
  let e := orthonormalChart o
  let L := orthonormalCoordinateLattice Λ o
  let B := IsZLattice.basis L
  let b₀ := B.ofZLatticeBasis ℝ L
  let u := fun a => e.symm (v a)
  have huSpan : span ℝ (Set.range u) = ⊤ := by
    change span ℝ (Set.range (e.symm.toLinearMap ∘ v)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hspan, Submodule.map_top]
    exact e.symm.toLinearEquiv.range
  have huMem : ∀ a, u a ∈ span ℤ (Set.range b₀) := by
    intro a
    rw [show span ℤ (Set.range b₀) = L from B.ofZLatticeBasis_span ℝ L]
    change e (e.symm (v a)) ∈ Λ
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hmem a
  have huNorm : ∀ a, ‖u a‖ ≤ R := fun a =>
    (orthonormalChart_symm_norm_le o (v a)).trans (hnorm a)
  obtain ⟨c, hcSpan, hcProd, hcNorm⟩ := exists_short_same_lattice_basis b₀ u huSpan huMem huNorm
  let b := c.map e.toLinearEquiv
  have hb (i) : b i = e (c i) := by simp [b]
  have hmap : L.map (e.toLinearMap.restrictScalars ℤ) = Λ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change e (e.symm y) ∈ Λ
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hy
  have hbSpan : span ℤ (Set.range b) = Λ := by
    calc
      _ = (span ℤ (Set.range c)).map (e.toLinearMap.restrictScalars ℤ) := by
        rw [Submodule.map_span, ← Set.range_comp]
        congr 2
      _ = L.map (e.toLinearMap.restrictScalars ℤ) := by
        rw [hcSpan, show span ℤ (Set.range b₀) = L from B.ofZLatticeBasis_span ℝ L]
      _ = Λ := hmap
  have hdet : |(Matrix.of c).det| = ZLattice.covolume Λ := by
    calc
      _ = |(Matrix.of b₀).det| := abs_det_eq_of_same_integer_span c b₀ hcSpan
      _ = ZLattice.covolume L := by
        have hb₀ : (b₀ : Fin n → Fin n → ℝ) = fun i => (B i : Fin n → ℝ) :=
          funext (fun i => Basis.ofZLatticeBasis_apply ℝ L B i)
        rw [hb₀]
        exact (ZLattice.covolume_eq_det L B).symm
      _ = ZLattice.covolume Λ := orthonormalCoordinateLattice_covolume Λ o
    rfl
  have hbNorm (i) : ‖b i‖ ≤ (n : ℝ) * ‖c i‖ := by
    rw [hb]
    simpa only [Fintype.card_fin] using orthonormalChart_norm_le o (c i)
  refine ⟨b, hbSpan, ?_, ?_⟩
  · calc
      _ ≤ ∏ i, (n : ℝ) * ‖c i‖ :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hbNorm i)
      _ = (n : ℝ) ^ n * ∏ i, ‖c i‖ := by simp [Finset.prod_mul_distrib]
      _ ≤ (n : ℝ) ^ n * (minkowskiSecondConstant n * ZLattice.covolume Λ) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) _)
        simpa only [hdet] using hcProd
      _ = _ := by ring
  · intro i
    calc
      _ ≤ (n : ℝ) * ‖c i‖ := hbNorm i
      _ ≤ (n : ℝ) * ((n.factorial : ℝ) * minkowskiSecondConstant n * R) :=
        mul_le_mul_of_nonneg_left (hcNorm i) (Nat.cast_nonneg _)
      _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.QuarticBohrProgression
noncomputable section
namespace OAI

section

open scoped BigOperators Matrix Pointwise

namespace Erdos3.BohrProgression

open Erdos3.BohrLattice.BoxCertificate
open Erdos3.BohrLattice.MinkowskiSecondBox

noncomputable section

noncomputable def indexedCyclicCharacter {N : ℕ}
    (Gamma : Finset (ZMod N)) : Fin (Gamma.card + 1) → ZMod N :=
  Fin.cases 1 fun i => (Gamma.equivFin.symm i : Gamma)

@[simp] lemma indexedCyclicCharacter_zero {N : ℕ}
    (Gamma : Finset (ZMod N)) : indexedCyclicCharacter Gamma 0 = 1 := rfl

lemma indexedCyclicCharacter_succ_mem {N : ℕ}
    (Gamma : Finset (ZMod N)) (i : Fin Gamma.card) :
    indexedCyclicCharacter Gamma i.succ ∈ Gamma := by
  change ((Gamma.equivFin.symm i : Gamma) : ZMod N) ∈ Gamma
  exact (Gamma.equivFin.symm i).property

def bohrLatticeMatrixInt {N : ℕ} (Gamma : Finset (ZMod N)) :
    Matrix (Fin (Gamma.card + 1)) (Fin (Gamma.card + 1)) ℤ :=
  fun i j => if j = 0 then ((indexedCyclicCharacter Gamma i).val : ℤ)
    else if i = j then (N : ℤ) else 0

def bohrLatticeMatrix {N : ℕ} (Gamma : Finset (ZMod N)) :
    Matrix (Fin (Gamma.card + 1)) (Fin (Gamma.card + 1)) ℝ :=
  (bohrLatticeMatrixInt Gamma).map (Int.castRingHom ℝ)

@[simp] lemma bohrLatticeMatrixInt_zero_succ {N : ℕ}
    (Gamma : Finset (ZMod N)) (j : Fin Gamma.card) :
    bohrLatticeMatrixInt Gamma 0 j.succ = 0 := by
  simp [bohrLatticeMatrixInt, (Fin.succ_ne_zero j).symm]

@[simp] lemma bohrLatticeMatrix_zero_zero {N : ℕ}
    (Gamma : Finset (ZMod N)) (hN : 1 < N) :
    bohrLatticeMatrix Gamma 0 0 = 1 := by
  simp [bohrLatticeMatrix, bohrLatticeMatrixInt, ZMod.val_one'' (by omega : N ≠ 1)]

@[simp] lemma bohrLatticeMatrix_zero_succ {N : ℕ}
    (Gamma : Finset (ZMod N)) (j : Fin Gamma.card) :
    bohrLatticeMatrix Gamma 0 j.succ = 0 := by
  simp [bohrLatticeMatrix]

@[simp] lemma bohrLatticeMatrix_succ_succ {N : ℕ}
    (Gamma : Finset (ZMod N)) (i j : Fin Gamma.card) :
    bohrLatticeMatrix Gamma i.succ j.succ =
      if i = j then (N : ℝ) else 0 := by
  simp [bohrLatticeMatrix, bohrLatticeMatrixInt, Fin.succ_inj]

lemma det_bohrLatticeMatrix {N : ℕ} (Gamma : Finset (ZMod N)) (hN : 1 < N) :
    (bohrLatticeMatrix Gamma).det = (N : ℝ) ^ Gamma.card := by
  have hminor :
      (bohrLatticeMatrix Gamma).submatrix Fin.succ (Fin.succAbove 0) =
        Matrix.diagonal (fun _ : Fin Gamma.card => (N : ℝ)) := by
    ext i j
    rw [Matrix.diagonal_apply]
    simp [Matrix.submatrix]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [bohrLatticeMatrix_zero_zero Gamma hN, bohrLatticeMatrix_zero_succ]
  rw [hminor]
  rw [Matrix.det_diagonal]
  simp

lemma det_bohrLatticeMatrix_ne_zero {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) :
    (bohrLatticeMatrix Gamma).det ≠ 0 := by
  rw [det_bohrLatticeMatrix Gamma hN]
  positivity

noncomputable def bohrLatticeBasis {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) :
    Module.Basis (Fin (Gamma.card + 1)) ℝ
      (Fin (Gamma.card + 1) → ℝ) :=
  matrixBasis (bohrLatticeMatrix Gamma)
    (det_bohrLatticeMatrix_ne_zero Gamma hN)

@[simp] lemma bohrLatticeBasis_apply {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N)
    (j i : Fin (Gamma.card + 1)) :
    bohrLatticeBasis Gamma hN j i = bohrLatticeMatrix Gamma i j := by
  exact congrFun (matrixBasis_apply (bohrLatticeMatrix Gamma)
    (det_bohrLatticeMatrix_ne_zero Gamma hN) j) i

def bohrLatticePoint {N : ℕ} (Gamma : Finset (ZMod N))
    (z : Fin (Gamma.card + 1) → ℤ) : Fin (Gamma.card + 1) → ℤ :=
  Matrix.mulVec (bohrLatticeMatrixInt Gamma) z

lemma intCastVec_bohrLatticePoint {N : ℕ} (Gamma : Finset (ZMod N))
    (z : Fin (Gamma.card + 1) → ℤ) :
    intCastVec (bohrLatticePoint Gamma z) =
      Matrix.mulVec (bohrLatticeMatrix Gamma) (intCastVec z) := by
  funext i
  simp [bohrLatticePoint, bohrLatticeMatrix, Matrix.mulVec, dotProduct,
    intCastVec]

lemma bohrLatticePoint_zero {N : ℕ} (Gamma : Finset (ZMod N)) (hN : 1 < N)
    (z : Fin (Gamma.card + 1) → ℤ) :
    bohrLatticePoint Gamma z 0 = z 0 := by
  simp [bohrLatticePoint, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    bohrLatticeMatrixInt, ZMod.val_one'' (by omega : N ≠ 1),
    (fun x : Fin Gamma.card => (Fin.succ_ne_zero x).symm)]

lemma bohrLatticePoint_cast_coordinate {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (z : Fin (Gamma.card + 1) → ℤ)
    (hN : 1 < N)
    (i : Fin (Gamma.card + 1)) :
    (bohrLatticePoint Gamma z i : ZMod N) =
      (bohrLatticePoint Gamma z 0 : ZMod N) *
        indexedCyclicCharacter Gamma i := by
  rw [bohrLatticePoint_zero Gamma hN]
  simp only [bohrLatticePoint, Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_succ]
  simp only [bohrLatticeMatrixInt]
  by_cases hi : i = 0
  · subst i
    simp
  · simp [mul_comm]

structure CyclicCenteredGAP (N : ℕ) where
  rank : ℕ
  step : Fin rank → ZMod N
  radius : Fin rank → ℕ

namespace CyclicCenteredGAP

abbrev Param {N : ℕ} (Q : CyclicCenteredGAP N) :=
  (i : Fin Q.rank) → Fin (2 * Q.radius i + 1)

def coeff {N : ℕ} (Q : CyclicCenteredGAP N) (x : Q.Param)
    (i : Fin Q.rank) : ℤ := (x i : ℤ) - Q.radius i

def eval {N : ℕ} (Q : CyclicCenteredGAP N) (x : Q.Param) : ZMod N :=
  ∑ i, (Q.coeff x i : ZMod N) * Q.step i

noncomputable def carrier {N : ℕ} (Q : CyclicCenteredGAP N) : Finset (ZMod N) :=
  (Finset.univ : Finset Q.Param).image Q.eval

def Proper {N : ℕ} (Q : CyclicCenteredGAP N) : Prop :=
  Function.Injective Q.eval

lemma card_carrier_of_proper {N : ℕ} (Q : CyclicCenteredGAP N)
    (hQ : Q.Proper) :
    Q.carrier.card = ∏ i, (2 * Q.radius i + 1) := by
  rw [carrier, Finset.card_image_of_injective _ hQ, Finset.card_univ]
  simp [Param]

lemma coeff_abs_le {N : ℕ} (Q : CyclicCenteredGAP N)
    (x : Q.Param) (i : Fin Q.rank) :
    |Q.coeff x i| ≤ (Q.radius i : ℤ) := by
  change |(x i : ℤ) - Q.radius i| ≤ (Q.radius i : ℤ)
  rw [abs_le]
  have hi := (x i).isLt
  change (x i : ℕ) < 2 * Q.radius i + 1 at hi
  constructor <;> omega

lemma coeff_sub_abs_le_two_mul {N : ℕ} (Q : CyclicCenteredGAP N)
    (x y : Q.Param) (i : Fin Q.rank) :
    |Q.coeff x i - Q.coeff y i| ≤ (2 * Q.radius i : ℕ) := by
  calc
    |Q.coeff x i - Q.coeff y i| ≤
        |Q.coeff x i| + |Q.coeff y i| := abs_sub _ _
    _ ≤ (Q.radius i : ℤ) + Q.radius i :=
      add_le_add (Q.coeff_abs_le x i) (Q.coeff_abs_le y i)
    _ = (2 * Q.radius i : ℕ) := by push_cast; ring

end CyclicCenteredGAP

noncomputable def bohrSuccessiveCertificate {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R) :
    SuccessiveProductCertificate
      (Submodule.span ℤ (Set.range (bohrLatticeBasis Gamma hN))).toAddSubgroup
      (fun _ => R)
      (minkowskiSecondConstant (Gamma.card + 1) *
        |(Matrix.of (bohrLatticeBasis Gamma hN)).det| *
          (∏ _i : Fin (Gamma.card + 1), R)⁻¹) :=
  Classical.choice
    (realBox_has_minkowskiSecondCertificate
      (bohrLatticeBasis Gamma hN) (fun _ => R) (fun _ => hR))

noncomputable def bohrCertificateCoeff {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i : Fin (Gamma.card + 1)) : Fin (Gamma.card + 1) → ℤ :=
  Classical.choose
    ((Submodule.mem_span_range_iff_exists_fun ℤ).mp
      ((bohrSuccessiveCertificate Gamma hN R hR).point_mem i))

lemma bohrCertificateCoeff_spec {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i : Fin (Gamma.card + 1)) :
    ∑ j, bohrCertificateCoeff Gamma hN R hR i j •
        bohrLatticeBasis Gamma hN j =
      (bohrSuccessiveCertificate Gamma hN R hR).point i :=
  Classical.choose_spec
    ((Submodule.mem_span_range_iff_exists_fun ℤ).mp
      ((bohrSuccessiveCertificate Gamma hN R hR).point_mem i))

noncomputable def bohrCertificatePoint {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i : Fin (Gamma.card + 1)) : Fin (Gamma.card + 1) → ℤ :=
  bohrLatticePoint Gamma (bohrCertificateCoeff Gamma hN R hR i)

lemma intCastVec_bohrCertificatePoint {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i : Fin (Gamma.card + 1)) :
    intCastVec (bohrCertificatePoint Gamma hN R hR i) =
      (bohrSuccessiveCertificate Gamma hN R hR).point i := by
  rw [bohrCertificatePoint, intCastVec_bohrLatticePoint]
  rw [← bohrCertificateCoeff_spec Gamma hN R hR i]
  funext k
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [bohrLatticeBasis_apply]
  simp [intCastVec, mul_comm]

lemma bohrCertificatePoint_independent {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R) :
    LinearIndependent ℝ (fun i =>
      intCastVec (bohrCertificatePoint Gamma hN R hR i)) := by
  simpa only [intCastVec_bohrCertificatePoint] using
    (bohrSuccessiveCertificate Gamma hN R hR).independent

lemma bohrCertificate_scale_pos {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i : Fin (Gamma.card + 1)) :
    0 < (bohrSuccessiveCertificate Gamma hN R hR).scale i := by
  let C := bohrSuccessiveCertificate Gamma hN R hR
  have hs := C.scale_nonneg i
  refine hs.lt_of_ne ?_
  intro hz
  have hpzero : C.point i = 0 := by
    have hm := C.mem_scaledBox i
    rw [← hz, zero_smul] at hm
    ext j
    have hlo := hm.1 j
    have hhi := hm.2 j
    simp only [Pi.zero_apply, neg_zero] at hlo hhi
    exact le_antisymm hhi hlo
  exact C.independent.ne_zero i hpzero

noncomputable def bohrProgressionRadius {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i : Fin (Gamma.card + 1)) : ℕ :=
  ⌊((4 * (Gamma.card + 1) : ℝ) *
      (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹⌋₊

noncomputable def bohrCyclicProgression {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R) :
    CyclicCenteredGAP N where
  rank := Gamma.card + 1
  step i := (bohrCertificatePoint Gamma hN R hR i 0 : ZMod N)
  radius := bohrProgressionRadius Gamma hN R hR

lemma bohrProgressionRadius_mul_scale_le {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i : Fin (Gamma.card + 1)) :
    (bohrProgressionRadius Gamma hN R hR i : ℝ) *
        (bohrSuccessiveCertificate Gamma hN R hR).scale i ≤
      1 / (4 * (Gamma.card + 1) : ℝ) := by
  let s := (bohrSuccessiveCertificate Gamma hN R hR).scale i
  have hs : 0 < s := bohrCertificate_scale_pos Gamma hN R hR i
  have hm : (0 : ℝ) < 4 * (Gamma.card + 1) := by positivity
  have hfloor :
      (bohrProgressionRadius Gamma hN R hR i : ℝ) ≤
        ((4 * (Gamma.card + 1) : ℝ) * s)⁻¹ := by
    apply Nat.floor_le
    positivity
  calc
    (bohrProgressionRadius Gamma hN R hR i : ℝ) * s ≤
        ((4 * (Gamma.card + 1) : ℝ) * s)⁻¹ * s :=
      mul_le_mul_of_nonneg_right hfloor hs.le
    _ = 1 / (4 * (Gamma.card + 1) : ℝ) := by
      field_simp

lemma abs_intCast_bohrCertificatePoint_le {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i j : Fin (Gamma.card + 1)) :
    |(bohrCertificatePoint Gamma hN R hR i j : ℝ)| ≤
      (bohrSuccessiveCertificate Gamma hN R hR).scale i * R := by
  let C := bohrSuccessiveCertificate Gamma hN R hR
  have hm := C.mem_scaledBox i
  have hlo := hm.1 j
  have hhi := hm.2 j
  rw [← intCastVec_bohrCertificatePoint Gamma hN R hR i] at hlo hhi
  change -(C.scale i * R) ≤
      (bohrCertificatePoint Gamma hN R hR i j : ℝ) at hlo
  change (bohrCertificatePoint Gamma hN R hR i j : ℝ) ≤
      C.scale i * R at hhi
  exact (abs_le.mpr ⟨hlo, hhi⟩)

def bohrCertificateCombination {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (u : Fin (Gamma.card + 1) → ℤ) : Fin (Gamma.card + 1) → ℤ :=
  fun j => ∑ i, u i * bohrCertificatePoint Gamma hN R hR i j

lemma bohrCertificateCombination_cast_coordinate {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (u : Fin (Gamma.card + 1) → ℤ) (j : Fin (Gamma.card + 1)) :
    (bohrCertificateCombination Gamma hN R hR u j : ZMod N) =
      (bohrCertificateCombination Gamma hN R hR u 0 : ZMod N) *
        indexedCyclicCharacter Gamma j := by
  simp only [bohrCertificateCombination, Int.cast_sum, Int.cast_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hp := bohrLatticePoint_cast_coordinate Gamma
    (bohrCertificateCoeff Gamma hN R hR i) hN j
  change (bohrCertificatePoint Gamma hN R hR i j : ZMod N) =
    (bohrCertificatePoint Gamma hN R hR i 0 : ZMod N) *
      indexedCyclicCharacter Gamma j at hp
  rw [hp]
  ring

lemma abs_intCast_bohrCertificateCombination_le {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (a : ℕ) (u : Fin (Gamma.card + 1) → ℤ)
    (hu : ∀ i, |u i| ≤ (a * bohrProgressionRadius Gamma hN R hR i : ℕ))
    (j : Fin (Gamma.card + 1)) :
    |(bohrCertificateCombination Gamma hN R hR u j : ℝ)| ≤
      (a : ℝ) * R / 4 := by
  let m := Gamma.card + 1
  have hm : (0 : ℝ) < m := by positivity
  have hR0 : 0 ≤ R := hR.le
  have hterm (i : Fin m) :
      |(u i : ℝ) *
          (bohrCertificatePoint Gamma hN R hR i j : ℝ)| ≤
        (a : ℝ) * R / (4 * m : ℝ) := by
    rw [abs_mul]
    have huR : |(u i : ℝ)| ≤
        (a : ℝ) * bohrProgressionRadius Gamma hN R hR i := by
      rw [← Int.cast_abs]
      exact_mod_cast hu i
    calc
      |(u i : ℝ)| *
          |(bohrCertificatePoint Gamma hN R hR i j : ℝ)| ≤
        ((a : ℝ) * bohrProgressionRadius Gamma hN R hR i) *
          ((bohrSuccessiveCertificate Gamma hN R hR).scale i * R) := by
            gcongr
            exact abs_intCast_bohrCertificatePoint_le Gamma hN R hR i j
      _ = (a : ℝ) *
          ((bohrProgressionRadius Gamma hN R hR i : ℝ) *
            (bohrSuccessiveCertificate Gamma hN R hR).scale i) * R := by ring
      _ ≤ (a : ℝ) * (1 / (4 * m : ℝ)) * R := by
        gcongr
        simpa [m, Nat.cast_add, Nat.cast_one] using
          bohrProgressionRadius_mul_scale_le Gamma hN R hR i
      _ = (a : ℝ) * R / (4 * m : ℝ) := by ring
  have hcast : (bohrCertificateCombination Gamma hN R hR u j : ℝ) =
      ∑ i, (u i : ℝ) *
        (bohrCertificatePoint Gamma hN R hR i j : ℝ) := by
    simp [bohrCertificateCombination]
  rw [hcast]
  calc
    |∑ i, (u i : ℝ) *
        (bohrCertificatePoint Gamma hN R hR i j : ℝ)| ≤
      ∑ i, |(u i : ℝ) *
        (bohrCertificatePoint Gamma hN R hR i j : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, ((a : ℝ) * R / (4 * m : ℝ)) := by
      exact Finset.sum_le_sum fun i hi => hterm i
    _ = (a : ℝ) * R / 4 := by
      simp [m]
      field_simp

lemma eval_bohrCyclicProgression {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (x : (bohrCyclicProgression Gamma hN R hR).Param) :
    (bohrCyclicProgression Gamma hN R hR).eval x =
      (bohrCertificateCombination Gamma hN R hR
        ((bohrCyclicProgression Gamma hN R hR).coeff x) 0 : ZMod N) := by
  simp only [CyclicCenteredGAP.eval, bohrCyclicProgression,
    bohrCertificateCombination, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rfl

lemma int_eq_zero_of_cast_zmod_eq_zero_of_abs_lt {N : ℕ} [NeZero N]
    {t : ℤ} (ht0 : (t : ZMod N) = 0) (htN : |(t : ℝ)| < N) : t = 0 := by
  have hdvd : (N : ℤ) ∣ t :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd t N).mp ht0
  have habs : (t.natAbs : ℝ) = |(t : ℝ)| := by
    calc
      (t.natAbs : ℝ) = (((t.natAbs : ℕ) : ℤ) : ℝ) := by norm_num
      _ = ((|t| : ℤ) : ℝ) := by rw [Int.natCast_natAbs]
      _ = |(t : ℝ)| := Int.cast_abs
  have hnat : t.natAbs < N := by
    exact_mod_cast (habs.trans_lt htN)
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
  simpa using hnat

theorem bohrCyclicProgression_proper {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (hsmall : R < 2 * N) :
    (bohrCyclicProgression Gamma hN R hR).Proper := by
  let Q := bohrCyclicProgression Gamma hN R hR
  intro x y hxy
  let u : Fin (Gamma.card + 1) → ℤ := fun i => Q.coeff x i - Q.coeff y i
  let v := bohrCertificateCombination Gamma hN R hR u
  have hu (i : Fin (Gamma.card + 1)) :
      |u i| ≤ (2 * bohrProgressionRadius Gamma hN R hR i : ℕ) := by
    exact CyclicCenteredGAP.coeff_sub_abs_le_two_mul Q x y i
  have hv0cast : (v 0 : ZMod N) = 0 := by
    have hx := eval_bohrCyclicProgression Gamma hN R hR x
    have hy := eval_bohrCyclicProgression Gamma hN R hR y
    have hvsub : (v 0 : ZMod N) =
        (bohrCyclicProgression Gamma hN R hR).eval x -
          (bohrCyclicProgression Gamma hN R hR).eval y := by
      rw [hx, hy]
      simp only [v, u, bohrCertificateCombination, Int.cast_sum, Int.cast_mul,
        Int.cast_sub]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hvsub, hxy, sub_self]
  have hvcast (j : Fin (Gamma.card + 1)) : (v j : ZMod N) = 0 := by
    rw [bohrCertificateCombination_cast_coordinate Gamma hN R hR u j,
      hv0cast, zero_mul]
  have hvabs (j : Fin (Gamma.card + 1)) : |(v j : ℝ)| ≤ R / 2 := by
    convert abs_intCast_bohrCertificateCombination_le Gamma hN R hR 2 u hu j
      using 1; norm_num; ring
  have hvzero : v = 0 := by
    funext j
    apply int_eq_zero_of_cast_zmod_eq_zero_of_abs_lt (hvcast j)
    exact (hvabs j).trans_lt (by linarith)
  have hsum : ∑ i, (u i : ℝ) •
      intCastVec (bohrCertificatePoint Gamma hN R hR i) = 0 := by
    funext j
    have hj := congrFun hvzero j
    have hjR : (v j : ℝ) = 0 := by exact_mod_cast hj
    simpa [v, bohrCertificateCombination, intCastVec] using hjR
  have huR : ∀ i, (u i : ℝ) = 0 :=
    (Fintype.linearIndependent_iff.mp
      (bohrCertificatePoint_independent Gamma hN R hR)) _ hsum
  have hu0 : u = 0 := by
    funext i
    change u i = 0
    exact_mod_cast huR i
  funext i
  apply Fin.ext
  have hi0 : u i = 0 := by
    change u i = (0 : Fin (Gamma.card + 1) → ℤ) i
    exact congrFun hu0 i
  have hi : (x i : ℤ) = (y i : ℤ) := by
    dsimp only [u, Q] at hi0
    simp only [CyclicCenteredGAP.coeff] at hi0
    omega
  exact_mod_cast hi

lemma matrixOf_bohrLatticeBasis {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) :
    Matrix.of (bohrLatticeBasis Gamma hN) =
      (bohrLatticeMatrix Gamma)ᵀ := by
  ext i j
  rw [Matrix.of_apply, Matrix.transpose_apply]
  exact bohrLatticeBasis_apply Gamma hN i j

lemma abs_det_matrixOf_bohrLatticeBasis {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) :
    |(Matrix.of (bohrLatticeBasis Gamma hN)).det| =
      (N : ℝ) ^ Gamma.card := by
  rw [matrixOf_bohrLatticeBasis Gamma hN,
    Matrix.det_transpose, det_bohrLatticeMatrix Gamma hN, abs_of_nonneg]
  positivity

lemma inv_scale_le_two_mul_bohrProgressionRadius_add_one
    {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i : Fin (Gamma.card + 1)) :
    (((4 * (Gamma.card + 1) : ℝ) *
        (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹) ≤
      2 * (bohrProgressionRadius Gamma hN R hR i : ℝ) + 1 := by
  have hlt := Nat.lt_floor_add_one
    (((4 * (Gamma.card + 1) : ℝ) *
      (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹)
  change (((4 * (Gamma.card + 1) : ℝ) *
      (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹) <
    (bohrProgressionRadius Gamma hN R hR i : ℝ) + 1 at hlt
  have hradius : 0 ≤ (bohrProgressionRadius Gamma hN R hR i : ℝ) := by
    positivity
  linarith

theorem bohrCyclicProgression_card_lower_bound {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (hsmall : R < 2 * N) :
    ((((4 * (Gamma.card + 1) : ℝ) ^ (Gamma.card + 1)) *
        (minkowskiSecondConstant (Gamma.card + 1) *
          (N : ℝ) ^ Gamma.card *
            (R ^ (Gamma.card + 1))⁻¹))⁻¹) ≤
      ((bohrCyclicProgression Gamma hN R hR).carrier.card : ℝ) := by
  let c : ℝ := 4 * (Gamma.card + 1)
  let B : ℝ := minkowskiSecondConstant (Gamma.card + 1) *
    |(Matrix.of (bohrLatticeBasis Gamma hN)).det| *
      (∏ _i : Fin (Gamma.card + 1), R)⁻¹
  have hc : 0 < c := by positivity
  have hscale (i : Fin (Gamma.card + 1)) :
      0 < (bohrSuccessiveCertificate Gamma hN R hR).scale i := by
    exact bohrCertificate_scale_pos Gamma hN R hR i
  have hprodscale : 0 <
      ∏ i, (bohrSuccessiveCertificate Gamma hN R hR).scale i := by
    exact Finset.prod_pos fun i _ => hscale i
  have hB : 0 < B := by
    simp only [B, abs_det_matrixOf_bohrLatticeBasis Gamma hN,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    unfold minkowskiSecondConstant
    positivity
  have hcertificate :
      (∏ i, (bohrSuccessiveCertificate Gamma hN R hR).scale i) ≤ B := by
    exact (bohrSuccessiveCertificate Gamma hN R hR).product_le
  have hreciprocal : (c ^ (Gamma.card + 1) * B)⁻¹ ≤
      (c ^ (Gamma.card + 1) *
        ∏ i, (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹ := by
    apply (inv_le_inv₀ (mul_pos (pow_pos hc _) hB)
      (mul_pos (pow_pos hc _) hprodscale)).2
    exact mul_le_mul_of_nonneg_left hcertificate (pow_nonneg hc.le _)
  have hproduct :
      (c ^ (Gamma.card + 1) *
        ∏ i, (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹ ≤
      ∏ i : Fin (Gamma.card + 1),
        (2 * (bohrProgressionRadius Gamma hN R hR i : ℝ) + 1) := by
    calc
      (c ^ (Gamma.card + 1) *
          ∏ i, (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹ =
          (∏ i : Fin (Gamma.card + 1),
            c * (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹ := by
            congr 1
            rw [Finset.prod_mul_distrib]
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∏ i : Fin (Gamma.card + 1),
          (c * (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹ := by
            rw [Finset.prod_inv_distrib]
      _ ≤ ∏ i : Fin (Gamma.card + 1),
          (2 * (bohrProgressionRadius Gamma hN R hR i : ℝ) + 1) := by
            apply Finset.prod_le_prod₀
            · intro i hi
              exact inv_nonneg.mpr (mul_nonneg hc.le
                ((bohrSuccessiveCertificate Gamma hN R hR).scale_nonneg i))
            · intro i hi
              simpa [c] using
                inv_scale_le_two_mul_bohrProgressionRadius_add_one
                  Gamma hN R hR i
  have hcard := CyclicCenteredGAP.card_carrier_of_proper
    (bohrCyclicProgression Gamma hN R hR)
    (bohrCyclicProgression_proper Gamma hN R hR hsmall)
  have hBform : B = minkowskiSecondConstant (Gamma.card + 1) *
      (N : ℝ) ^ Gamma.card * (R ^ (Gamma.card + 1))⁻¹ := by
    simp [B, abs_det_matrixOf_bohrLatticeBasis Gamma hN,
      Finset.prod_const]
  calc
    ((((4 * (Gamma.card + 1) : ℝ) ^ (Gamma.card + 1)) *
        (minkowskiSecondConstant (Gamma.card + 1) *
          (N : ℝ) ^ Gamma.card *
            (R ^ (Gamma.card + 1))⁻¹))⁻¹) =
        (c ^ (Gamma.card + 1) * B)⁻¹ := by
      rw [hBform]
    _ ≤ (c ^ (Gamma.card + 1) *
        ∏ i, (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹ :=
      hreciprocal
    _ ≤ ∏ i : Fin (Gamma.card + 1),
        (2 * (bohrProgressionRadius Gamma hN R hR i : ℝ) + 1) := hproduct
    _ = ((bohrCyclicProgression Gamma hN R hR).carrier.card : ℝ) := by
      rw [hcard]
      norm_cast

end

end Erdos3.BohrProgression

end

section

namespace Erdos3.BohrProgression

open scoped BigOperators
open BohrLattice.MinkowskiSecondBox

theorem bohrCyclicProgression_carrier_subset {N : ℕ} [NeZero N]
    (B : CyclicBohr.Set N) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (hsmall : 2 * R ≤ B.radius * N) :
    (bohrCyclicProgression B.frequencies hN R hR).carrier ⊆ B.carrier := by
  intro z hz
  obtain ⟨x, _hx, rfl⟩ := Finset.mem_image.mp hz
  rw [CyclicBohr.Set.mem_carrier]
  intro k hk
  let Γ := B.frequencies
  let i : Fin Γ.card := Γ.equivFin ⟨k, hk⟩
  let u : Fin (Γ.card + 1) → ℤ :=
    (bohrCyclicProgression Γ hN R hR).coeff x
  let v := bohrCertificateCombination Γ hN R hR u
  have hu (j : Fin (Γ.card + 1)) :
      |u j| ≤ (bohrProgressionRadius Γ hN R hR j : ℕ) :=
    CyclicCenteredGAP.coeff_abs_le (bohrCyclicProgression Γ hN R hR) x j
  have heval : (bohrCyclicProgression Γ hN R hR).eval x = (v 0 : ZMod N) :=
    eval_bohrCyclicProgression Γ hN R hR x
  have hchar : indexedCyclicCharacter Γ i.succ = k := by
    change ((Γ.equivFin.symm i : Γ) : ZMod N) = k
    simp [i]
  have hvchar : k * (bohrCyclicProgression Γ hN R hR).eval x =
      (v i.succ : ZMod N) := by
    rw [bohrCertificateCombination_cast_coordinate Γ hN R hR u i.succ,
      hchar, heval, mul_comm]
  have hvabs : |(v i.succ : ℝ)| ≤ R / 4 := by
    simpa using abs_intCast_bohrCertificateCombination_le Γ hN R hR 1 u
      (by simpa using hu) i.succ
  refine (CyclicBohr.norm_one_sub_character_le_of_mul_eq_intCast
    k _ (v i.succ) hvchar).trans ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  apply (div_le_iff₀ hNpos).2
  nlinarith

theorem exists_proper_progression_subset {N : ℕ} [NeZero N]
    (B : CyclicBohr.Set N) (hB : 0 < B.radius) (hB1 : B.radius ≤ 1)
    (hN : 1 < N) :
    ∃ Q : CyclicCenteredGAP N,
      Q.rank = B.rank + 1 ∧ Q.Proper ∧ Q.carrier ⊆ B.carrier ∧
      (N : ℝ) * (B.radius / (8 * (B.rank + 1))) ^ (B.rank + 1) /
        minkowskiSecondConstant (B.rank + 1) ≤ (Q.carrier.card : ℝ) := by
  let R := B.radius * N / 2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hR : 0 < R := by dsimp [R]; positivity
  have hsmall : R < 2 * N := by dsimp [R]; nlinarith
  refine ⟨bohrCyclicProgression B.frequencies hN R hR, rfl,
    bohrCyclicProgression_proper B.frequencies hN R hR hsmall,
    bohrCyclicProgression_carrier_subset B hN R hR (by dsimp [R]; linarith), ?_⟩
  have hcard := bohrCyclicProgression_card_lower_bound B.frequencies hN R hR hsmall
  have hn : (0 : ℝ) < B.rank + 1 := by positivity
  have hc : 0 < minkowskiSecondConstant (B.rank + 1) := by
    unfold minkowskiSecondConstant
    positivity
  have heq :
      (N : ℝ) * (B.radius / (8 * (B.rank + 1))) ^ (B.rank + 1) /
          minkowskiSecondConstant (B.rank + 1) =
        (((4 * (B.rank + 1) : ℝ) ^ (B.rank + 1)) *
          (minkowskiSecondConstant (B.rank + 1) * (N : ℝ) ^ B.rank *
            (R ^ (B.rank + 1))⁻¹))⁻¹ := by
    dsimp [R]
    simp only [div_pow, mul_pow, pow_succ, mul_inv_rev, inv_inv]
    field_simp
    rw [show (8 : ℝ) ^ B.rank = (2 : ℝ) ^ B.rank * 4 ^ B.rank by
      rw [← mul_pow]; norm_num]
    ring
  rw [heq]
  exact hcard

end Erdos3.BohrProgression

end

section

namespace Erdos3.BohrProgression

open BohrLattice.MinkowskiSecondBox

lemma minkowskiSecondConstant_le_exp (m : ℕ) :
    minkowskiSecondConstant m ≤ Real.exp (2 * (m : ℝ) ^ 2) := by
  have hidx : m * (m - 1) / 2 ≤ m * m :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left m (Nat.sub_le m 1))
  have hcast : ((m * (m - 1) / 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [pow_two]
    exact_mod_cast hidx
  calc
    minkowskiSecondConstant m = (2 : ℝ) ^ (m * (m - 1) / 2) := rfl
    _ ≤ Real.exp 2 ^ (m * (m - 1) / 2) := by
      apply pow_le_pow_left₀ (by norm_num)
      linarith [Real.add_one_le_exp (2 : ℝ)]
    _ = Real.exp (((m * (m - 1) / 2 : ℕ) : ℝ) * 2) :=
      (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (2 * (m : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      linarith

lemma progression_size_factor_lower_bound (m : ℕ) (hm : 0 < m)
    {w δ : ℝ} (hδ : Real.exp (-w) ≤ δ) :
    Real.exp (-((m : ℝ) * w + 10 * (m : ℝ) ^ 2)) ≤
      (δ / (8 * m)) ^ m / minkowskiSecondConstant m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hden : (0 : ℝ) < 8 * m := by positivity
  have hrecip : Real.exp (-(8 * m : ℝ)) ≤ (8 * m : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    apply (inv_le_inv₀ (Real.exp_pos _) hden).2
    linarith [Real.add_one_le_exp (8 * m : ℝ)]
  have hbase : Real.exp (-(w + 8 * m)) ≤ δ / (8 * m) := by
    calc
      Real.exp (-(w + 8 * m)) = Real.exp (-w) * Real.exp (-(8 * m : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ δ * (8 * m : ℝ)⁻¹ :=
        mul_le_mul hδ hrecip (Real.exp_pos _).le ((Real.exp_pos _).le.trans hδ)
      _ = δ / (8 * m) := by rw [div_eq_mul_inv]
  have hpower : Real.exp (-((m : ℝ) * w + 8 * (m : ℝ) ^ 2)) ≤
      (δ / (8 * m)) ^ m := by
    calc
      _ = Real.exp (-(w + 8 * m)) ^ m := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hbase _
  have hc : 0 < minkowskiSecondConstant m := by
    unfold minkowskiSecondConstant
    positivity
  have hinv : Real.exp (-(2 * (m : ℝ) ^ 2)) ≤ (minkowskiSecondConstant m)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) hc).2 (minkowskiSecondConstant_le_exp m)
  calc
    _ = Real.exp (-((m : ℝ) * w + 8 * (m : ℝ) ^ 2)) *
        Real.exp (-(2 * (m : ℝ) ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ (δ / (8 * m)) ^ m * (minkowskiSecondConstant m)⁻¹ :=
      mul_le_mul hpower hinv (Real.exp_pos _).le ((Real.exp_pos _).le.trans hpower)
    _ = _ := by simp only [div_eq_mul_inv]

theorem exists_large_proper_progression {N : ℕ} [NeZero N]
    (B : CyclicBohr.Set N) (hB : 0 < B.radius) (hB1 : B.radius ≤ 1)
    (hN : 1 < N) {w : ℝ} (hwidth : Real.exp (-w) ≤ B.radius) :
    ∃ Q : CyclicCenteredGAP N,
      Q.rank = B.rank + 1 ∧ Q.Proper ∧ Q.carrier ⊆ B.carrier ∧
      Real.exp (-(((B.rank : ℝ) + 1) * w + 10 * ((B.rank : ℝ) + 1) ^ 2)) * N ≤
        (Q.carrier.card : ℝ) := by
  obtain ⟨Q, hr, hQ, hsub, hcard⟩ := exists_proper_progression_subset B hB hB1 hN
  refine ⟨Q, hr, hQ, hsub, ?_⟩
  have hfactor := progression_size_factor_lower_bound (B.rank + 1) (by omega) hwidth
  push_cast at hfactor
  calc
    _ ≤ ((B.radius / (8 * ((B.rank : ℝ) + 1))) ^ (B.rank + 1) /
        minkowskiSecondConstant (B.rank + 1)) * N :=
      mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg N)
    _ = _ := by ring
    _ ≤ _ := hcard

end Erdos3.BohrProgression

end

section

namespace Erdos3.BohrProgression

namespace CyclicCenteredGAP

def zero (N : ℕ) : CyclicCenteredGAP N where
  rank := 0
  step := Fin.elim0
  radius := Fin.elim0

lemma zero_proper (N : ℕ) : (zero N).Proper := by
  intro x y _
  funext i
  exact Fin.elim0 i

@[simp] lemma zero_carrier (N : ℕ) : (zero N).carrier = {0} := by
  have heval : (zero N).eval = fun _ => 0 := by
    funext x
    unfold eval
    exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  rw [carrier, heval]
  exact Finset.image_const ⟨(fun i => Fin.elim0 i), Finset.mem_univ _⟩ 0

end CyclicCenteredGAP

theorem exists_large_proper_progression_all {N : ℕ} [NeZero N]
    (B : CyclicBohr.Set N) (hB : 0 < B.radius) (hB1 : B.radius ≤ 1)
    {w : ℝ} (hw : 0 ≤ w) (hwidth : Real.exp (-w) ≤ B.radius) :
    ∃ Q : CyclicCenteredGAP N,
      Q.rank ≤ B.rank + 1 ∧ Q.Proper ∧ Q.carrier ⊆ B.carrier ∧
      Real.exp (-(((B.rank : ℝ) + 1) * w + 10 * ((B.rank : ℝ) + 1) ^ 2)) * N ≤
        (Q.carrier.card : ℝ) := by
  by_cases hN : 1 < N
  · obtain ⟨Q, hr, hQ, hsub, hcard⟩ := exists_large_proper_progression B hB hB1 hN hwidth
    exact ⟨Q, hr.le, hQ, hsub, hcard⟩
  · have hNeq : N = 1 := by have := NeZero.pos N; omega
    subst N
    refine ⟨CyclicCenteredGAP.zero 1, by simp [CyclicCenteredGAP.zero],
      CyclicCenteredGAP.zero_proper 1, ?_, ?_⟩
    · intro x hx
      rw [CyclicCenteredGAP.zero_carrier, Finset.mem_singleton] at hx
      subst x
      exact B.zero_mem
    · simp only [CyclicCenteredGAP.zero_carrier, Finset.card_singleton, Nat.cast_one,
        mul_one]
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ ((B.rank : ℝ) + 1) * w + 10 * ((B.rank : ℝ) + 1) ^ 2 := by positivity
      linarith

theorem exists_proper_progression_of_quartic_bounds {N : ℕ} [NeZero N]
    (B : CyclicBohr.Set N) {C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hB : 0 < B.radius) (hB1 : B.radius ≤ 1)
    (hrank : (B.rank : ℝ) ≤ 1 + C * (p + 1) ^ 4)
    (hwidth : Real.exp (-(C * (p + 1))) ≤ B.radius) :
    ∃ Q : CyclicCenteredGAP N,
      (Q.rank : ℝ) ≤ 2 + C * (p + 1) ^ 4 ∧ Q.Proper ∧ Q.carrier ⊆ B.carrier ∧
      Real.exp (-(11 * (C + 2) ^ 2 * (p + 1) ^ 8)) * N ≤ (Q.carrier.card : ℝ) := by
  obtain ⟨Q, hr, hQ, hsub, hcard⟩ := exists_large_proper_progression_all B hB hB1
    (by positivity : 0 ≤ C * (p + 1)) hwidth
  have hrR : (Q.rank : ℝ) ≤ B.rank + 1 := by exact_mod_cast hr
  refine ⟨Q, by linarith, hQ, hsub, ?_⟩
  let u := p + 1
  let m := (B.rank : ℝ) + 1
  have hu : 1 ≤ u := by dsimp [u]; linarith
  have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ hu
  have huu4 : u ≤ u ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hu (by decide : 1 ≤ (4 : ℕ))
  have hm0 : 0 ≤ m := by dsimp [m]; positivity
  have hm : m ≤ (C + 2) * u ^ 4 := by dsimp [m]; nlinarith
  have hw : C * u ≤ (C + 2) * u ^ 4 := by nlinarith
  have hprod : m * (C * u) ≤ ((C + 2) * u ^ 4) ^ 2 := by
    simpa only [pow_two] using mul_le_mul hm hw (by positivity : 0 ≤ C * u)
      (by positivity : 0 ≤ (C + 2) * u ^ 4)
  have hsquare : m ^ 2 ≤ ((C + 2) * u ^ 4) ^ 2 :=
    pow_le_pow_left₀ hm0 hm 2
  have hcost : m * (C * u) + 10 * m ^ 2 ≤ 11 * (C + 2) ^ 2 * u ^ 8 := by
    calc
      _ ≤ 11 * ((C + 2) * u ^ 4) ^ 2 := by linarith
      _ = _ := by ring
  apply le_trans (b := Real.exp (-(m * (C * u) + 10 * m ^ 2)) * N) ?_ hcard
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Real.exp_le_exp.mpr
  linarith

end Erdos3.BohrProgression

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SmallBoxCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {D : Type*} [Fintype D]

noncomputable def smallBoxCutoff (x : D → ℝ) : ℝ :=
  max 0 (min 1 (3 - 8 * ‖x‖))

theorem smallBoxCutoff_range (x : D → ℝ) :
    0 ≤ smallBoxCutoff x ∧ smallBoxCutoff x ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem smallBoxCutoff_one (x : D → ℝ) (hx : ∀ i, |x i| ≤ 1/4) :
    smallBoxCutoff x = 1 := by
  have hn : ‖x‖ ≤ 1/4 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    (by simpa only [Real.norm_eq_abs] using hx)
  rw [smallBoxCutoff, min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem smallBoxCutoff_zero (x : D → ℝ) (hx : 3/8 ≤ ‖x‖) :
    smallBoxCutoff x = 0 := by
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem smallBoxCutoff_support (x : D → ℝ) (hx : smallBoxCutoff x ≠ 0) :
    ∀ i, |x i| < 1/2 := by
  have hn : ‖x‖ < 3/8 := lt_of_not_ge (fun h => hx (smallBoxCutoff_zero x h))
  intro i
  have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  linarith

theorem smallBoxCutoff_lipschitz : LipschitzWith 8 (smallBoxCutoff (D := D)) := by
  have h : LipschitzWith 8 (fun x : D → ℝ => 3 - 8 * ‖x‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    have he : (3 - 8 * ‖x‖) - (3 - 8 * ‖y‖) = -8 * (‖x‖ - ‖y‖) := by ring
    rw [he, abs_mul]
    norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), NNReal.coe_ofNat]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using abs_norm_sub_norm_le x y)
      (by norm_num)
  exact (h.const_min 1).const_max 0

theorem smallBoxCutoff_mul_lipschitz (f : (D → ℝ) → ℝ) {L B : ℝ≥0}
    (hf : LipschitzWith L f) (hb : ∀ x, |f x| ≤ B) :
    LipschitzWith (L + B * 8) (fun x => smallBoxCutoff x * f x) := by
  simpa only [one_mul] using lipschitz_real_mul_of_bounds (Bf := 1) (Bg := B) smallBoxCutoff f
    smallBoxCutoff_lipschitz hf
    (fun x => by rw [abs_of_nonneg (smallBoxCutoff_range x).1]; exact (smallBoxCutoff_range x).2) hb

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeDensityL1
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem densityDifference_lipschitz {X : Type*} [PseudoMetricSpace X]
    {f g : X → ℝ} {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) :
    LipschitzWith (Kf+Kg) (fun x => |f x-g x|) := by
  simpa only [one_mul, Function.comp_def, Real.norm_eq_abs] using lipschitzWith_one_norm.comp (hf.sub hg)

theorem rectangular_density_l1_sum_le {J : Type*} [Fintype J]
    (f g : (J → ℝ) → ℝ) {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, 1/S j ≤ δ)
    (hfs : ∀ x, R < ‖x‖ → f x = 0) (hgs : ∀ x, R < ‖x‖ → g x = 0) :
    (∑' k : J → ℤ, |f (rectangularLatticePoint a S k)-g (rectangularLatticePoint a S k)|)/(∏ j, S j) ≤
      (∫ x, |f x-g x|)+(2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ := by
  have hs : ∀ x, R < ‖x‖ → |f x-g x| = 0 := by
    intro x hx
    rw [hfs x hx, hgs x hx, sub_self, abs_zero]
  have he := rectangularLattice_quadrature (fun x => |f x-g x|) (densityDifference_lipschitz hf hg)
    a S hS hR hδ hδ1 hmesh hs
  have hu := (le_abs_self _).trans he
  change _ ≤ (2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ at hu
  linarith

theorem rectangular_density_finite_l1_le {J : Type*} [Fintype J]
    (f g : (J → ℝ) → ℝ) {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, 1/S j ≤ δ)
    (hfs : ∀ x, R < ‖x‖ → f x = 0) (hgs : ∀ x, R < ‖x‖ → g x = 0)
    (s : Finset (J → ℤ)) :
    (∑ k ∈ s, |f (rectangularLatticePoint a S k)-g (rectangularLatticePoint a S k)|)/(∏ j, S j) ≤
      (∫ x, |f x-g x|)+(2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ := by
  have hs : ∀ x, R < ‖x‖ → |f x-g x| = 0 := by
    intro x hx
    rw [hfs x hx, hgs x hx, sub_self, abs_zero]
  have hsum := rectangularWeight_summable (fun x => |f x-g x|) a S hS hs
  apply le_trans (div_le_div_of_nonneg_right
    (hsum.sum_le_tsum s (fun _ _ => abs_nonneg _)) (Finset.prod_nonneg (fun j _ => (hS j).le)))
  exact rectangular_density_l1_sum_le f g hf hg a S hS hR hδ hδ1 hmesh hfs hgs

theorem scaled_density_l1_sum_le {J : Type*} [Fintype J]
    (f g : (J → ℝ) → ℝ) {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (c T : J → ℝ) {m : ℝ} (hm : 0 < m) (hT : ∀ j, 0 < T j) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, m/T j ≤ δ)
    (hfs : ∀ x, R < ‖x‖ → f x = 0) (hgs : ∀ x, R < ‖x‖ → g x = 0) :
    (m^Fintype.card J/(∏ j, T j)) *
      (∑' k : J → ℤ, |f (fun j => (c j+m*k j)/T j)-g (fun j => (c j+m*k j)/T j)|) ≤
      (∫ x, |f x-g x|)+(2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ := by
  have hs : ∀ x, R < ‖x‖ → |f x-g x| = 0 := by
    intro x hx
    rw [hfs x hx, hgs x hx, sub_self, abs_zero]
  have he := scaledRectangular_quadrature (fun x => |f x-g x|) (densityDifference_lipschitz hf hg)
    c T hm hT hR hδ hδ1 hmesh hs
  have hu := (le_abs_self _).trans he
  change _ ≤ (2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ at hu
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialThresholdBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem polynomialSublevelThreshold_inverse_le_exp (n m : ℕ) {C scale η Pc Ps Pe : ℝ}
    (hC : 0 ≤ C) (hs : 0 ≤ scale) (hη : 0 < η)
    (hPc : 0 ≤ Pc) (hPs : 0 ≤ Ps) (hPe : 0 ≤ Pe)
    (hCb : C ≤ Real.exp Pc) (hsb : scale ≤ Real.exp Ps) (hηb : η⁻¹ ≤ Real.exp Pe) :
    (polynomialSublevelThreshold n m C scale η)⁻¹ ≤
      Real.exp (Ps+2+(n : ℝ)*(Pc+m+Pe+2)) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hm : (m : ℝ)+1 ≤ Real.exp m := Real.add_one_le_exp _
  have hb : 2*C*((m : ℝ)+1)/η ≤ Real.exp (Pc+m+Pe+1) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp 1*Real.exp Pc*Real.exp m*Real.exp Pe := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hbase : 1+2*C*((m : ℝ)+1)/η ≤ Real.exp (Pc+m+Pe+2) := by
    have he : Pc+m+Pe+1+1 = Pc+m+Pe+2 := by ring
    simpa only [he] using one_add_le_exp_succ (by positivity : 0 ≤ Pc+m+Pe+1) hb
  rw [polynomialSublevelThreshold, inv_inv]
  calc
    _ ≤ Real.exp 1*Real.exp (Ps+1)*(Real.exp (Pc+m+Pe+2))^n := by
      gcongr
      exact one_add_le_exp_succ hPs hsb
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerAffineSubstitution
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {σ τ : Type*} [Fintype τ]

def integerAffineMap (A : σ → τ → ℤ) (b : σ → ℤ) (x : τ → ℤ) (i : σ) : ℤ :=
  b i + ∑ j, A i j * x j

noncomputable def integerAffinePolynomial (A : σ → τ → ℤ) (b : σ → ℤ) (i : σ) :
    MvPolynomial τ ℚ :=
  MvPolynomial.C (b i : ℚ) + ∑ j, MvPolynomial.C (A i j : ℚ) * MvPolynomial.X j

theorem integerAffinePolynomial_support (A : σ → τ → ℤ) (b : σ → ℤ) (i : σ) :
    integerAffinePolynomial A b i ∈ weightedSupportLE (fun _ : τ => 1) 1 := by
  apply Submodule.add_mem
  · exact weightedSupportLE_C _ 1 (b i : ℚ)
  · apply Submodule.sum_mem
    intro j _
    have hx : (MvPolynomial.X j : MvPolynomial τ ℚ) ∈ weightedSupportLE (fun _ : τ => 1) 1 := by
      simpa only [MvPolynomial.X, Finsupp.weight_single, smul_eq_mul, mul_one] using
        weightedSupportLE_monomial (fun _ : τ => 1) (Finsupp.single j 1) (1 : ℚ)
    simpa only [zero_add] using weightedSupportLE_mul (weightedSupportLE_C _ 0 (A i j : ℚ)) hx

theorem integerAffinePolynomial_eval (A : σ → τ → ℤ) (b : σ → ℤ) (x : τ → ℤ) (i : σ) :
    MvPolynomial.aeval (fun j => (x j : ℚ)) (integerAffinePolynomial A b i) =
      (integerAffineMap A b x i : ℚ) := by
  simp [integerAffinePolynomial, integerAffineMap]

theorem integerLinearForm_eq_sum [DecidableEq τ] (f : (τ → ℤ) →+ ℤ) (x : τ → ℤ) :
    f x = ∑ j, f (Pi.single j 1) * x j := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  change x j * f (Pi.single j 1) = f (Pi.single j 1) * x j
  exact mul_comm _ _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.IteratedCircleAverageIntegral
noncomputable section
namespace OAI

section

namespace Erdos3.CircleFourier

open MeasureTheory
open scoped BigOperators NNReal

theorem integral_circleCharacter (n : ℤ) :
    (∫ t : Circle, character (n • t) ∂circleHaar) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [hn, ite_false]
    exact integral_eq_zero_of_add_right_eq_neg (μ := circleHaar)
      (fourier_add_half_inv_index hn (by norm_num))

namespace IsometricCircleAction

variable {X : Type*} [PseudoMetricSpace X]

noncomputable def average (A : IsometricCircleAction X) (f : X → ℂ) : X → ℂ :=
  let := A.toAddAction
  circleFourierComponent 0 f

theorem average_eq_integral (A : IsometricCircleAction X) (f : X → ℂ) (x : X) :
    A.average f x = ∫ t : Circle, f (A.act t x) ∂circleHaar := by
  simp [average, circleFourierComponent]
  rfl

theorem average_lipschitz (A : IsometricCircleAction X) {f : X → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) : LipschitzWith L (A.average f) := by
  let := A.toAddAction
  let := A.toContinuousVAdd
  exact lipschitz_circleFourierComponent 0 hf A.isometry_act

theorem average_norm_le (A : IsometricCircleAction X) {f : X → ℂ} {B : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ B) (x : X) : ‖A.average f x‖ ≤ B := by
  let := A.toAddAction
  exact norm_circleFourierComponent_le 0 f hf x

theorem average_const (A : IsometricCircleAction X) (c : ℂ) (x : X) :
    A.average (fun _ => c) x = c := by
  simp [average_eq_integral]

theorem average_invariant (A : IsometricCircleAction X) (f : X → ℂ) (t : Circle) (x : X) :
    A.average f (A.act t x) = A.average f x := by
  let := A.toAddAction
  change circleFourierComponent 0 f (t +ᵥ x) = circleFourierComponent 0 f x
  simpa only [neg_zero, zero_smul, character_zero, one_mul] using
    circleFourierComponent_vadd 0 f t x

theorem average_unit_interval (A : IsometricCircleAction X) {f : X → ℂ}
    (hf : Continuous f) (hb : ∀ x, (f x).im = 0 ∧ 0 ≤ (f x).re ∧ (f x).re ≤ 1) (x : X) :
    (A.average f x).im = 0 ∧ 0 ≤ (A.average f x).re ∧ (A.average f x).re ≤ 1 := by
  have hcont : Continuous (fun t : Circle => f (A.act t x)) :=
    hf.comp (A.continuous_act.comp (continuous_id.prodMk continuous_const))
  have hi := circle_integrable_of_continuous hcont
  have him : (∫ t : Circle, f (A.act t x) ∂circleHaar).im =
      ∫ t : Circle, (f (A.act t x)).im ∂circleHaar := (integral_im hi).symm
  have hre : (∫ t : Circle, f (A.act t x) ∂circleHaar).re =
      ∫ t : Circle, (f (A.act t x)).re ∂circleHaar := (integral_re hi).symm
  rw [average_eq_integral, him, hre]
  refine ⟨?_, integral_nonneg (fun t => (hb (A.act t x)).2.1), ?_⟩
  · simp_rw [(hb _).1]
    simp
  · have hle := integral_mono (circle_integrable_of_continuous (Complex.continuous_re.comp hcont))
      (integrable_const (1 : ℝ)) (fun t => (hb (A.act t x)).2.2)
    simpa using hle

theorem average_sub (A : IsometricCircleAction X) {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) (x : X) :
    A.average (fun y => f y - g y) x = A.average f x - A.average g x := by
  simp only [average_eq_integral]
  apply integral_sub
  · exact circle_integrable_of_continuous
      (hf.comp (A.continuous_act.comp (continuous_id.prodMk continuous_const)))
  · exact circle_integrable_of_continuous
      (hg.comp (A.continuous_act.comp (continuous_id.prodMk continuous_const)))

theorem average_sub_norm_le (A : IsometricCircleAction X) {f g : X → ℂ} {B : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x, ‖f x - g x‖ ≤ B) (x : X) :
    ‖A.average f x - A.average g x‖ ≤ B := by
  rw [← A.average_sub hf hg]
  exact A.average_norm_le hfg x

theorem average_sum {ι : Type*} (A : IsometricCircleAction X) (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) (x : X) :
    A.average (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, A.average (f i) x := by
  simp only [average_eq_integral]
  apply integral_finsetSum
  intro i hi
  exact circle_integrable_of_continuous
    ((hf i hi).comp (A.continuous_act.comp (continuous_id.prodMk continuous_const)))

theorem average_equivariant (A : IsometricCircleAction X) {f : X → ℂ}
    (g : X → X) (z : ℂ) (hcomm : ∀ t x, A.act t (g x) = g (A.act t x))
    (hf : ∀ x, f (g x) = z * f x) (x : X) :
    A.average f (g x) = z * A.average f x := by
  simp only [average_eq_integral]
  simp_rw [hcomm, hf]
  exact integral_const_mul z _

theorem average_eigenfunction (A : IsometricCircleAction X) {f : X → ℂ} (n : ℤ)
    (hf : ∀ t x, f (A.act t x) = character (n • t) * f x) (x : X) :
    A.average f x = if n = 0 then f x else 0 := by
  rw [average_eq_integral]
  simp_rw [hf]
  rw [integral_mul_const, integral_circleCharacter]
  split_ifs <;> simp

end IsometricCircleAction
end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

variable {X α : Type*} [PseudoMetricSpace X]

noncomputable def iteratedCircleAverage (A : α → IsometricCircleAction X) :
    List α → (X → ℂ) → X → ℂ
  | [], f => f
  | i :: is, f => (A i).average (iteratedCircleAverage A is f)

theorem iteratedCircleAverage_lipschitz (A : α → IsometricCircleAction X) (is : List α)
    {f : X → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith L (iteratedCircleAverage A is f) := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact (A i).average_lipschitz ih

theorem iteratedCircleAverage_norm_le (A : α → IsometricCircleAction X) (is : List α)
    {f : X → ℂ} {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) :
    ∀ x, ‖iteratedCircleAverage A is f x‖ ≤ B := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact (A i).average_norm_le ih

theorem iteratedCircleAverage_unit_interval (A : α → IsometricCircleAction X) (is : List α)
    {f : X → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hb : ∀ x, (f x).im = 0 ∧ 0 ≤ (f x).re ∧ (f x).re ≤ 1) :
    ∀ x, (iteratedCircleAverage A is f x).im = 0 ∧
      0 ≤ (iteratedCircleAverage A is f x).re ∧ (iteratedCircleAverage A is f x).re ≤ 1 := by
  induction is with
  | nil => exact hb
  | cons i is ih =>
    exact (A i).average_unit_interval (iteratedCircleAverage_lipschitz A is hf).continuous ih

theorem iteratedCircleAverage_sub_norm_le (A : α → IsometricCircleAction X) (is : List α)
    {f g : X → ℂ} {Lf Lg : ℝ≥0} {B : ℝ} (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    (hfg : ∀ x, ‖f x - g x‖ ≤ B) :
    ∀ x, ‖iteratedCircleAverage A is f x - iteratedCircleAverage A is g x‖ ≤ B := by
  induction is with
  | nil => exact hfg
  | cons i is ih =>
    exact (A i).average_sub_norm_le (iteratedCircleAverage_lipschitz A is hf).continuous
      (iteratedCircleAverage_lipschitz A is hg).continuous ih

theorem iteratedCircleAverage_sum {ι : Type*} (A : α → IsometricCircleAction X) (is : List α)
    (s : Finset ι) (f : ι → X → ℂ) (L : ι → ℝ≥0) (hf : ∀ i ∈ s, LipschitzWith (L i) (f i)) :
    ∀ x, iteratedCircleAverage A is (fun y => ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, iteratedCircleAverage A is (f i) x := by
  induction is with
  | nil => intro x; rfl
  | cons i is ih =>
    have heq : iteratedCircleAverage A is (fun y => ∑ j ∈ s, f j y) =
        fun y => ∑ j ∈ s, iteratedCircleAverage A is (f j) y := funext ih
    intro x
    change (A i).average (iteratedCircleAverage A is (fun y => ∑ j ∈ s, f j y)) x = _
    rw [heq]
    exact (A i).average_sum s _ (fun j hj => (iteratedCircleAverage_lipschitz A is (hf j hj)).continuous) x

theorem iteratedCircleAverage_equivariant (A : α → IsometricCircleAction X) (is : List α)
    {f : X → ℂ} (g : X → X) (z : ℂ)
    (hcomm : ∀ i ∈ is, ∀ t x, (A i).act t (g x) = g ((A i).act t x))
    (hf : ∀ x, f (g x) = z * f x) :
    ∀ x, iteratedCircleAverage A is f (g x) = z * iteratedCircleAverage A is f x := by
  induction is with
  | nil => exact hf
  | cons i is ih =>
    exact (A i).average_equivariant g z (hcomm i (by simp))
      (ih (fun j hj => hcomm j (by simp [hj])))

theorem iteratedCircleAverage_invariant (A : α → IsometricCircleAction X) (is : List α)
    (hcomm : ∀ i ∈ is, ∀ j ∈ is, (A i).Commutes (A j)) (f : X → ℂ)
    (j : α) (hj : j ∈ is) (t : Circle) (x : X) :
    iteratedCircleAverage A is f ((A j).act t x) = iteratedCircleAverage A is f x := by
  induction is generalizing x with
  | nil => simp at hj
  | cons i is ih =>
    rcases List.mem_cons.mp hj with hji | hj
    · subst j
      exact (A i).average_invariant _ t x
    · have htcomm : ∀ a ∈ is, ∀ b ∈ is, (A a).Commutes (A b) :=
        fun a ha b hb => hcomm a (by simp [ha]) b (by simp [hb])
      have ht : ∀ y, iteratedCircleAverage A is f ((A j).act t y) =
          (1 : ℂ) * iteratedCircleAverage A is f y := by
        intro y
        simpa using ih htcomm hj y
      simpa only [iteratedCircleAverage, one_mul] using (A i).average_equivariant ((A j).act t) 1
        (fun u y => hcomm i (by simp) j (by simp [hj]) u t y) ht x

theorem iteratedCircleAverage_eigenfunction (A : α → IsometricCircleAction X) (is : List α)
    (n : α → ℤ) (f : X → ℂ)
    (hf : ∀ i ∈ is, ∀ t x, f ((A i).act t x) = character (n i • t) * f x) :
    iteratedCircleAverage A is f = if ∀ i ∈ is, n i = 0 then f else fun _ => 0 := by
  classical
  induction is with
  | nil => simp [iteratedCircleAverage]
  | cons i is ih =>
    have ht := ih (fun j hj => hf j (by simp [hj]))
    rw [iteratedCircleAverage, ht]
    by_cases htail : ∀ j ∈ is, n j = 0
    · have htail' : (∀ j ∈ is, n j = 0) = True := eq_true htail
      simp only [List.forall_mem_cons, htail', ite_true, and_true]
      funext x
      rw [(A i).average_eigenfunction (n i) (hf i (by simp))]
      split_ifs <;> rfl
    · have htail' : (∀ j ∈ is, n j = 0) = False := eq_false htail
      simp only [List.forall_mem_cons, htail', ite_false, and_false]
      funext x
      exact (A i).average_const 0 x

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open MeasureTheory

variable {α : Type*}

def CircleAverageTuple : List α → Type
  | [] => Unit
  | _ :: is => Circle × CircleAverageTuple is

instance circleAverageTupleMeasurableSpace : (is : List α) → MeasurableSpace (CircleAverageTuple is)
  | [] => inferInstanceAs (MeasurableSpace Unit)
  | _ :: is =>
      let _ := circleAverageTupleMeasurableSpace is
      inferInstanceAs (MeasurableSpace (Circle × CircleAverageTuple is))

instance circleAverageTupleTopologicalSpace : (is : List α) → TopologicalSpace (CircleAverageTuple is)
  | [] => inferInstanceAs (TopologicalSpace Unit)
  | _ :: is =>
      let _ := circleAverageTupleTopologicalSpace is
      inferInstanceAs (TopologicalSpace (Circle × CircleAverageTuple is))

instance circleAverageTupleSecondCountableTopology :
    (is : List α) → SecondCountableTopology (CircleAverageTuple is)
  | [] => inferInstanceAs (SecondCountableTopology Unit)
  | _ :: is =>
      let _ := circleAverageTupleSecondCountableTopology is
      inferInstanceAs (SecondCountableTopology (Circle × CircleAverageTuple is))

instance circleAverageTupleBorelSpace : (is : List α) → BorelSpace (CircleAverageTuple is)
  | [] => inferInstanceAs (BorelSpace Unit)
  | _ :: is =>
      let _ := circleAverageTupleBorelSpace is
      inferInstanceAs (BorelSpace (Circle × CircleAverageTuple is))

instance circleAverageTupleCompactSpace : (is : List α) → CompactSpace (CircleAverageTuple is)
  | [] => inferInstanceAs (CompactSpace Unit)
  | _ :: is =>
      let _ := circleAverageTupleCompactSpace is
      inferInstanceAs (CompactSpace (Circle × CircleAverageTuple is))

noncomputable def circleAverageTupleMeasure : (is : List α) → Measure (CircleAverageTuple is)
  | [] => Measure.dirac ()
  | _ :: is => circleHaar.prod (circleAverageTupleMeasure is)

instance circleAverageTupleMeasure_probability :
    (is : List α) → IsProbabilityMeasure (circleAverageTupleMeasure is)
  | [] => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | _ :: is =>
      let _ := circleAverageTupleMeasure_probability is
      inferInstanceAs (IsProbabilityMeasure (circleHaar.prod (circleAverageTupleMeasure is)))

variable {X : Type*} [PseudoMetricSpace X]

def iteratedCircleAction (A : α → IsometricCircleAction X) :
    (is : List α) → CircleAverageTuple is → X → X
  | [], _, x => x
  | i :: is, t, x => iteratedCircleAction A is t.2 ((A i).act t.1 x)

theorem continuous_iteratedCircleAction (A : α → IsometricCircleAction X) (is : List α) :
    Continuous (fun p : CircleAverageTuple is × X =>
      iteratedCircleAction A is p.1 p.2) := by
  induction is with
  | nil => exact continuous_snd
  | cons i is ih =>
      change Continuous (fun p : (Circle × CircleAverageTuple is) × X =>
        iteratedCircleAction A is p.1.2 ((A i).act p.1.1 p.2))
      exact ih.comp (continuous_fst.snd.prodMk
        ((A i).continuous_act.comp (continuous_fst.fst.prodMk continuous_snd)))

theorem continuous_iteratedCircleAction_parameter (A : α → IsometricCircleAction X)
    (is : List α) (x : X) : Continuous (fun t => iteratedCircleAction A is t x) :=
  (continuous_iteratedCircleAction A is).comp (continuous_id.prodMk continuous_const)

theorem integrable_iteratedCircleAction (A : α → IsometricCircleAction X)
    (is : List α) {f : X → ℂ} (hf : Continuous f) (x : X) :
    Integrable (fun t => f (iteratedCircleAction A is t x))
      (circleAverageTupleMeasure is) :=
  (hf.comp (continuous_iteratedCircleAction_parameter A is x)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem iteratedCircleAverage_eq_integral (A : α → IsometricCircleAction X)
    (is : List α) {f : X → ℂ} (hf : Continuous f) (x : X) :
    iteratedCircleAverage A is f x =
      ∫ t, f (iteratedCircleAction A is t x) ∂circleAverageTupleMeasure is := by
  induction is generalizing x with
  | nil =>
      change f x = ∫ _ : CircleAverageTuple ([] : List α), f x
        ∂circleAverageTupleMeasure ([] : List α)
      simp
  | cons i is ih =>
      change (A i).average (iteratedCircleAverage A is f) x =
        ∫ t : Circle × CircleAverageTuple is,
          f (iteratedCircleAction A is t.2 ((A i).act t.1 x))
          ∂circleHaar.prod (circleAverageTupleMeasure is)
      rw [(A i).average_eq_integral]
      have hint : Integrable
          (fun t : Circle × CircleAverageTuple is =>
            f (iteratedCircleAction A is t.2 ((A i).act t.1 x)))
          (circleHaar.prod (circleAverageTupleMeasure is)) :=
        integrable_iteratedCircleAction A (i :: is) hf x
      rw [integral_prod _ hint]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun t => ih ((A i).act t x)))

end Erdos3.CircleFourier

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteProductWitness
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem exists_bounded_subproduct {I : Type*} (S : Finset I) (f : I → ℕ) {R : ℕ}
    (hR : 1 ≤ R) (hf : ∀ i ∈ S, f i ≤ R) (hprod : R < ∏ i ∈ S, f i) :
    ∃ T ⊆ S, R < ∏ i ∈ T, f i ∧ (∏ i ∈ T, f i) ≤ R ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, not_lt_of_ge hR] at hprod
  | @insert i S hi ih =>
    by_cases htail : R < ∏ j ∈ S, f j
    · obtain ⟨T, hT, hlo, hhi⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) htail
      exact ⟨T, hT.trans (Finset.subset_insert _ _), hlo, hhi⟩
    · refine ⟨insert i S, Finset.Subset.refl _, hprod, ?_⟩
      rw [Finset.prod_insert hi, pow_two]
      exact Nat.mul_le_mul (hf i (Finset.mem_insert_self _ _)) (Nat.le_of_not_gt htail)

theorem finite_product_witness {I : Type*} (S : Finset I) (f : I → ℕ) {R : ℕ}
    (hR : 1 ≤ R) (hprod : R < ∏ i ∈ S, f i) :
    (∃ i ∈ S, R < f i) ∨
      ∃ T ⊆ S, R < ∏ i ∈ T, f i ∧ (∏ i ∈ T, f i) ≤ R ^ 2 := by
  by_cases hlarge : ∃ i ∈ S, R < f i
  · exact Or.inl hlarge
  · right
    apply exists_bounded_subproduct S f hR _ hprod
    intro i hi
    exact Nat.le_of_not_gt (fun h => hlarge ⟨i, hi, h⟩)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedSparseGenerators
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem exists_bounded_sparse_generators
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : Submodule ℚ (Fin 4 → ι → ℚ)) (K : Finset (Fin 4))
    (v : κ → Fin 4 → ι → ℚ) (hv : Submodule.span ℚ (Set.range v) = J)
    {H : ℕ} (hH : 1 ≤ H) (hvH : ∀ a k i, RationalHeightLE (v a k i) H) :
    ∃ r : ℕ, r ≤ Fintype.card (Σ _ : K, ι) ∧ ∃ w : κ → ι → ℚ,
      Submodule.span ℚ (Set.range w) = fourSparseFirstProjection J K ∧
      ∀ a i, RationalHeightLE (w a i)
        ((Fintype.card κ + 1) * (rationalKernelHeight r H * H) ^ Fintype.card κ) := by
  let P : (Fin 4 → ι → ℚ) →ₗ[ℚ] ((Σ _ : K, ι) → ℚ) := {
    toFun := fun x j => x j.1 j.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker P = fourCoordinateKernel K := by
    ext x
    rw [LinearMap.mem_ker, mem_fourCoordinateKernel]
    constructor
    · intro hx k hk
      funext i
      exact congrFun hx ⟨⟨k, hk⟩, i⟩
    · intro hx
      funext j
      exact congrFun (hx j.1 j.1.property) j.2
  obtain ⟨r, hr, z, hz, hzH⟩ := exists_bounded_span_kernel_generators
    (Pi.basis (fun _ : Fin 4 => Pi.basisFun ℚ ι)) (Pi.basisFun ℚ (Σ _ : K, ι)) P v hH
    (fun a j => by simpa only [Pi.basis_repr, Pi.basisFun_repr] using hvH a j.1 j.2)
    (fun a j => hvH a j.1 j.2)
  refine ⟨r, hr, fun a => z a 0, ?_, ?_⟩
  · change Submodule.span ℚ (Set.range (fun a => z a 0)) =
      (J ⊓ fourCoordinateKernel K).map (LinearMap.proj 0)
    rw [← hv, ← hker, ← hz, Submodule.map_span, ← Set.range_comp]
    rfl
  · intro a i
    simpa only [Pi.basis_repr, Pi.basisFun_repr] using hzH a ⟨0, i⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.EuclideanHorizontalProjection
noncomputable section
namespace OAI

section

namespace Erdos3

def euclideanHorizontalProjection {σ : Type*} {m : ℕ} (a : ℕ) (ha : a ≤ m) :
    EuclideanSpace ℝ (σ ⊕ Fin m) →ₗ[ℝ] (Fin a → ℝ) where
  toFun x i := x (Sum.inr (Fin.castLE ha i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem euclideanHorizontalProjection_apply {σ : Type*} {m : ℕ}
    (a : ℕ) (ha : a ≤ m) (x : EuclideanSpace ℝ (σ ⊕ Fin m)) (i : Fin a) :
    euclideanHorizontalProjection a ha x i = x (Sum.inr (Fin.castLE ha i)) := rfl

end Erdos3

end

end OAI
end

