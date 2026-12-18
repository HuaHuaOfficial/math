import Conjectures.Erdos.ProgressionsPort.G0015
import Conjectures.Erdos.ProgressionsPort.G0016
import Conjectures.Erdos.ProgressionsPort.G0017
import Conjectures.Erdos.ProgressionsPort.G0018

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Linear.WeightedLieUpperSpan
noncomputable section
namespace OAI

section

namespace Erdos3

variable {I L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

def weightedLieUpperGenerators (v : I → L) (w : I → ℕ) (d : ℕ) : Set L :=
  {x | ∃ a : FreeMagma I, d ≤ lieTreeWeight w a ∧ lieTreeEval v a = x}

def weightedLieUpperSpan (v : I → L) (w : I → ℕ) (d : ℕ) : Submodule ℚ L :=
  Submodule.span ℚ (weightedLieUpperGenerators v w d)

theorem weightedLieUpperSpan_antitone (v : I → L) (w : I → ℕ) :
    Antitone (weightedLieUpperSpan v w) := by
  intro d e hde
  apply Submodule.span_mono
  rintro x ⟨a, ha, rfl⟩
  exact ⟨a, hde.trans ha, rfl⟩

theorem weightedLieUpperSpan_lie_mem (v : I → L) (w : I → ℕ) {d e : ℕ} {x y : L}
    (hx : x ∈ weightedLieUpperSpan v w d) (hy : y ∈ weightedLieUpperSpan v w e) :
    ⁅x, y⁆ ∈ weightedLieUpperSpan v w (d + e) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact Submodule.subset_span ⟨a * b, Nat.add_le_add ha hb, rfl⟩
  | zero_left y _ => rw [zero_lie]; exact Submodule.zero_mem _
  | zero_right x _ => rw [lie_zero]; exact Submodule.zero_mem _
  | add_left x y z _ _ _ hx hy => rw [add_lie]; exact Submodule.add_mem _ hx hy
  | add_right x y z _ _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
  | smul_left c x y _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ c h
  | smul_right c x y _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ c h

theorem weightedLieUpperSpan_leaf (v : I → L) (w : I → ℕ) (i : I) :
    v i ∈ weightedLieUpperSpan v w (w i) :=
  Submodule.subset_span ⟨.of i, le_rfl, rfl⟩

theorem weightedLieTree_eval_mem_layer {s : ℕ} (F : NilpotentLieFiltration M s)
    (v : I → M) (w : I → ℕ) (hv : ∀ i, v i ∈ F.layer (w i)) (a : FreeMagma I) :
    lieTreeEval v a ∈ F.layer (lieTreeWeight w a) := by
  induction a using FreeMagma.rec with
  | of i => exact hv i
  | mul a b ha hb => exact F.lie_mem ha hb

theorem weightedLieUpperSpan_le_comap {s : ℕ} (F : NilpotentLieFiltration M s)
    (φ : L →ₗ⁅ℚ⁆ M) (v : I → L) (w : I → ℕ)
    (hv : ∀ i, φ (v i) ∈ F.layer (w i)) (d : ℕ) :
    weightedLieUpperSpan v w d ≤ (F.layer d).comap φ.toLinearMap := by
  apply Submodule.span_le.mpr
  rintro x ⟨a, ha, rfl⟩
  change φ (lieTreeEval v a) ∈ F.layer d
  rw [map_lieTreeEval]
  exact F.antitone ha (weightedLieTree_eval_mem_layer F (fun i => φ (v i)) w hv a)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteCountDensityError
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem count_integrable_of_zero_off_finset {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (s : Finset X) (f : X → ℝ)
    (hs : ∀ x ∉ s, f x = 0) : Integrable f Measure.count := by
  apply integrable_count_iff.mpr
  exact (hasSum_sum_of_ne_finset_zero (fun x hx => by rw [hs x hx, norm_zero])).summable

theorem count_integral_eq_sum_of_zero_off_finset {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (s : Finset X) (f : X → ℝ) (hs : ∀ x ∉ s, f x = 0) :
    (∫ x, f x ∂Measure.count) = ∑ x ∈ s, f x := by
  rw [integral_countable (count_integrable_of_zero_off_finset s f hs)]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  exact (hasSum_sum_of_ne_finset_zero hs).tsum_eq

theorem count_density_l1_le_card {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (s : Finset X) (f g : X → ℝ) (hf : ∀ x ∉ s, f x = 0) (hg : ∀ x ∉ s, g x = 0)
    {ε : ℝ} (he : ∀ x ∈ s, |f x - g x| ≤ ε) :
    (∫ x, |f x - g x| ∂Measure.count) ≤ (s.card : ℝ) * ε := by
  rw [count_integral_eq_sum_of_zero_off_finset s _ (fun x hx => by
    rw [hf x hx, hg x hx, sub_self, abs_zero])]
  exact (Finset.sum_le_sum he).trans_eq (by simp)

theorem rectangular_count_density_l1 {J : Type*} [Fintype J]
    (a S : J → ℝ) (hS : ∀ j, 1 ≤ S j) {R E : ℝ} (hR : 0 ≤ R) (hE : 0 ≤ E)
    (f q : (J → ℤ) → ℝ)
    (hf : ∀ v ∉ rectangularWeightIndices a S R, f v = 0)
    (hq : ∀ v ∉ rectangularWeightIndices a S R, q v = 0)
    (he : ∀ v, |(∏ j, S j) * f v - q v| ≤ E) :
    (∫ v, |f v - q v / (∏ j, S j)| ∂Measure.count) ≤ (2 * R + 1) ^ Fintype.card J * E := by
  have hprod : 0 < ∏ j, S j := Finset.prod_pos (fun j _ => zero_lt_one.trans_le (hS j))
  have hp (v) : |f v - q v / (∏ j, S j)| ≤ E / (∏ j, S j) := by
    have heq : f v - q v / (∏ j, S j) = ((∏ j, S j) * f v - q v) / (∏ j, S j) := by
      field_simp [hprod.ne']
    rw [heq, abs_div, abs_of_pos hprod]
    exact div_le_div_of_nonneg_right (he v) hprod.le
  refine (count_density_l1_le_card (rectangularWeightIndices a S R) f
    (fun v => q v / (∏ j, S j)) hf (fun v hv => by rw [hq v hv, zero_div])
    (fun v _ => hp v)).trans ?_
  calc
    _ ≤ ((2 * R + 1) ^ Fintype.card J * ∏ j, S j) * (E / ∏ j, S j) :=
      mul_le_mul_of_nonneg_right (rectangularWeightIndices_card_le a S hS hR)
        (div_nonneg hE hprod.le)
    _ = _ := by field_simp [hprod.ne']

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.BufferedIntegerLift
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def nearestIntegerLift {m : ℕ} (x : Fin m → ℝ) : Fin m → ℤ :=
  fun i => round (x i)

theorem nearestIntegerLift_close {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    |x i - (nearestIntegerLift x i : ℝ)| ≤ 1 / 2 := abs_sub_round (x i)

namespace PatchKernel

theorem buffered_lift_unique {m : ℕ} (Ψ : PatchKernel m) (x : Fin m → ℝ)
    (β γ : Fin m → ℤ) (hβ : ∀ i, |x i - (β i : ℝ)| ≤ 1 / 2)
    (hγ : Ψ.value (fun i => x i - (γ i : ℝ)) ≠ 0) : γ = β := by
  apply (constantSlots x).integer_unique (b := γ) (c := β) (by norm_num : (1 : ℝ) / 4 + 1 / 2 < 1)
  · intro i
    simpa only [TriangularSlots.residual, constantSlots, abs_sub_comm] using Ψ.support _ hγ i
  · intro i
    simpa only [TriangularSlots.residual, constantSlots, abs_sub_comm] using hβ i

theorem buffered_lift_value_eq {m : ℕ} (Ψ : PatchKernel m) (x : Fin m → ℝ)
    (β γ : Fin m → ℤ) (hβ : ∀ i, |x i - (β i : ℝ)| ≤ 1 / 2)
    (hmatch : Ψ.value (fun i => x i - (β i : ℝ)) ≠ 0 → γ = β)
    (f : (Fin m → ℤ) → ℝ) :
    Ψ.value (fun i => x i - (γ i : ℝ)) * f γ = Ψ.value (fun i => x i - (β i : ℝ)) * f β := by
  by_cases h : Ψ.value (fun i => x i - (β i : ℝ)) = 0
  · have hzero : Ψ.value (fun i => x i - (γ i : ℝ)) = 0 := by
      by_contra hγ
      exact hγ (by rw [Ψ.buffered_lift_unique x β γ hβ hγ, h])
    rw [hzero, h, zero_mul, zero_mul]
  · rw [hmatch h]

theorem buffered_sum_eq_nearest {m : ℕ} (Ψ : PatchKernel m) (x : Fin m → ℝ)
    (f : (Fin m → ℤ) → ℝ) :
    (∑' β, Ψ.value (fun i => x i - (β i : ℝ)) * f β) =
      Ψ.value (fun i => x i - (nearestIntegerLift x i : ℝ)) * f (nearestIntegerLift x) := by
  classical
  apply tsum_eq_single (nearestIntegerLift x)
  intro γ hγ
  have hzero : Ψ.value (fun i => x i - (γ i : ℝ)) = 0 := by
    by_contra hn
    exact hγ (Ψ.buffered_lift_unique x _ γ (nearestIntegerLift_close x) hn)
  rw [hzero, zero_mul]

end PatchKernel
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FiniteSupportCutoffTransfer
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {A H : Type*} [AddCommGroup A] [AddCommGroup H] [DecidableEq H]

theorem imageExtension_subset_indicator (φ : A →+ H) (P Q : Finset A)
    (hφ : Set.InjOn φ (P : Set A)) (hQP : Q ⊆ P) (f : A → ℂ) (y : H) :
    imageExtension φ Q f y = imageExtension φ P f y * finiteIndicator (Q.image φ) y := by
  classical
  by_cases hy : y ∈ Q.image φ
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [imageExtension_apply (hφ.mono hQP) f hx, imageExtension_apply hφ f (hQP hx)]
    simp only [finiteIndicator, ite_eq_left (Finset.mem_image.mpr ⟨x, hx, rfl⟩), mul_one]
  · rw [imageExtension_eq_zero f (by simpa using hy)]
    simp only [finiteIndicator, ite_eq_right hy, mul_zero]

variable [Fintype H]

theorem density_mul_finiteSupportGowersNorm_le (j : ℕ) (φ : A →+ H) (Q : Finset A)
    (hQ : Q.Nonempty) (hφ : ReflectsPairSums φ (Q : Set A)) (f : A → ℂ) :
    ((Q.card : ℝ) / Fintype.card H) * finiteSupportGowersNorm (j + 1) Q f ≤
      gowersNorm (j + 1) (imageExtension φ Q f) := by
  have hd := gowersNorm_restrict_one_pos j (hQ.image φ)
  have hden := norm_expect_le_gowersNorm j (restrictTo (Q.image φ) (fun _ => (1 : ℂ)))
  rw [norm_expect_restrict_one, Finset.card_image_of_injOn hφ.injOn] at hden
  rw [finiteSupportGowersNorm_eq_restricted hφ j, restrictedGowersNorm,
    restrictTo_imageExtension]
  calc
    _ ≤ gowersNorm (j + 1) (restrictTo (Q.image φ) (fun _ => (1 : ℂ))) *
        (gowersNorm (j + 1) (imageExtension φ Q f) /
          gowersNorm (j + 1) (restrictTo (Q.image φ) (fun _ => (1 : ℂ)))) :=
      mul_le_mul_of_nonneg_right hden (div_nonneg (gowersNorm_nonneg j _) hd.le)
    _ = _ := mul_div_cancel₀ _ hd.ne'

theorem gowersNorm_imageExtension_le_finiteSupport (j : ℕ) (φ : A →+ H) (Q : Finset A)
    (hQ : Q.Nonempty) (hφ : ReflectsPairSums φ (Q : Set A)) (f : A → ℂ) :
    gowersNorm (j + 1) (imageExtension φ Q f) ≤ finiteSupportGowersNorm (j + 1) Q f := by
  have hd := gowersNorm_restrict_one_pos j (hQ.image φ)
  have hden : gowersNorm (j + 1) (restrictTo (Q.image φ) (fun _ => (1 : ℂ))) ≤ 1 :=
    gowersNorm_le_one j _ (by intro x; simp [restrictTo]; split_ifs <;> norm_num)
  rw [finiteSupportGowersNorm_eq_restricted hφ j, restrictedGowersNorm,
    restrictTo_imageExtension]
  exact (le_div_iff₀ hd).mpr (mul_le_of_le_one_right (gowersNorm_nonneg j _) hden)

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (N : I → ℕ) [∀ i, NeZero (N i)]

theorem finiteSupport_product_fiber_transfer
    {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (j : ℕ) (φ : A →+ (∀ i, ZMod (N i))) (P Q : Finset A)
    (hQ : Q.Nonempty) (hQP : Q ⊆ P) (hφ : ReflectsPairSums φ (P : Set A))
    (ρ : (∀ i, ZMod (N i)) →+ K) (r : K)
    (a : ∀ i, ZMod (N i)) (L : I → ℕ)
    (himage : ∀ y, y ∈ Q.image φ ↔
      y ∈ cyclicProductBox N a L ∧ ρ y = r)
    (f : A → ℂ) (hf : ∀ x ∈ P, ‖f x‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hlarge : η ≤ ((Q.card : ℝ) / Fintype.card (∀ i, ZMod (N i))) *
      finiteSupportGowersNorm (j + 2) Q f) :
    (η / 2) ^ (2 ^ (j + 2) * Fintype.card I + 1) /
      (4 * (Fintype.card I + 1)) ^ Fintype.card I ≤ finiteSupportGowersNorm (j + 2) P f := by
  let g := imageExtension φ P f
  have hg (y) : ‖g y‖ ≤ 1 := imageExtension_norm_le_one φ P f hφ.injOn hf y
  have hmask (y) : imageExtension φ Q f y =
      (g y * finiteIndicator {r} (ρ y)) * finiteIndicator (cyclicProductBox N a L) y := by
    rw [imageExtension_subset_indicator φ P Q hφ.injOn hQP f]
    by_cases hb : y ∈ cyclicProductBox N a L <;> by_cases hr : ρ y = r <;>
      simp [finiteIndicator, himage, hb, hr, g]
  have hcut : η ≤ gowersNorm (j + 2) (fun y =>
      (g y * finiteIndicator {r} (ρ y)) * finiteIndicator (cyclicProductBox N a L) y) := by
    have hlocal := hlarge.trans
      (density_mul_finiteSupportGowersNorm_le (j + 1) φ Q hQ (hφ.mono hQP) f)
    rw [funext hmask] at hlocal
    exact hlocal
  have hgf (y) : ‖g y * finiteIndicator {r} (ρ y)‖ ≤ 1 := by
    simpa only [norm_mul, one_mul] using mul_le_mul (hg y)
      (finiteIndicator_norm_le_one {r} (ρ y)) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  exact (gowersNorm_transfer_cyclicProductBox N j _ hgf a L hη hη1 hcut).trans
    ((gowersNorm_mul_fiber j ρ r g).trans
      (gowersNorm_imageExtension_le_finiteSupport (j + 1) φ P (hQ.mono hQP) hφ f))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ProductCutoffExponentialBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem productCutoff_transfer_exp (j n : ℕ) {q : ℝ} (_hq : 0 ≤ q) :
    Real.exp (-((q + 1) * ((2 ^ (j + 2) * n + 1 : ℕ) : ℝ) + ((n + 3) * n : ℕ))) ≤
      (Real.exp (-q) / 2) ^ (2 ^ (j + 2) * n + 1) /
        (4 * (n + 1 : ℝ)) ^ n := by
  have hbase : Real.exp (-(q + 1)) ≤ Real.exp (-q) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ Real.exp (-(q + 1)) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hden : (4 * (n + 1 : ℝ)) ^ n ≤ Real.exp (((n + 3) * n : ℕ) : ℝ) := by
    have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    have hn : (n + 1 : ℝ) ≤ Real.exp n := Real.add_one_le_exp _
    calc
      _ ≤ (Real.exp 3 * Real.exp n) ^ n :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul h4 hn (by positivity) (Real.exp_nonneg _)) n
      _ = _ := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hpow := pow_le_pow_left₀ (Real.exp_nonneg (-(q + 1))) hbase (2 ^ (j + 2) * n + 1)
  calc
    _ = Real.exp (-(q + 1)) ^ (2 ^ (j + 2) * n + 1) /
        Real.exp (((n + 3) * n : ℕ) : ℝ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      ring
    _ ≤ _ := div_le_div₀ (by positivity) hpow (by positivity) hden

theorem product_box_volume_ratio_exp {I : Type*} [Fintype I]
    (N H : I → ℕ) (hN : ∀ i, 0 < N i) {d : ℕ} (hd : 0 < d)
    {p : ℝ} (_hp : 0 ≤ p) (hdp : (d : ℝ) ≤ Real.exp p)
    (hH : ∀ i, Real.exp (-p) * N i ≤ (H i : ℝ)) :
    Real.exp (-((2 * p + 2) * Fintype.card I)) ≤
      ((∏ i, H i : ℕ) : ℝ) / ((∏ i, 4 * (d * N i) : ℕ) : ℝ) := by
  classical
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      4 = (2 : ℝ) * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h2 h2 (by norm_num) (Real.exp_nonneg _)
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have haxis (i) : Real.exp (-(2 * p + 2)) ≤ (H i : ℝ) / (4 * (d * N i)) := by
    have hn : (0 : ℝ) < N i := by exact_mod_cast hN i
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (d * N i))).mpr
    calc
      _ ≤ Real.exp (-(2 * p + 2)) * (Real.exp 2 * (Real.exp p * N i)) := by
        gcongr
      _ = Real.exp (-p) * N i := by
        rw [← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := hH i
  calc
    _ = ∏ _i : I, Real.exp (-(2 * p + 2)) := by
      simp only [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ ∏ i, (H i : ℝ) / (4 * (d * N i)) :=
      Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _) (fun coordinate _ => haxis coordinate)
    _ = _ := by simp only [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_mul, Nat.cast_ofNat]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.OverlapCubeWeights
noncomputable section
namespace OAI

section

namespace Erdos3

theorem overlap_weight_comparison (j : ℕ) {q r C D c δ : ℝ}
    (hq : 0 < q) (hr : 0 ≤ r) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hD : 0 < D) (hDq : D ≤ q ^ (j + 3))
    (hC : c * r ^ (j + 2) ≤ C) (hδr : δ * q ≤ r) :
    c * δ ^ (j + 1) * (r / q ^ 2) ≤ C / D := by
  have hδq : δ ≤ r / q := (le_div_iff₀ hq).mpr hδr
  have hC0 : 0 ≤ C := (mul_nonneg hc (pow_nonneg hr _)).trans hC
  calc
    _ ≤ c * (r / q) ^ (j + 1) * (r / q ^ 2) := by gcongr
    _ = (c * r ^ (j + 2)) / q ^ (j + 3) := by
      simp only [div_pow, pow_succ]
      field_simp
    _ ≤ C / q ^ (j + 3) := div_le_div_of_nonneg_right hC (by positivity)
    _ ≤ C / D := div_le_div_of_nonneg_left hC0 hD hDq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem box_overlap_cube_weight (a : ι → ℤ) (T : ι → ℕ) [∀ i, NeZero (T i)]
    (j : ℕ) {h : ι → ℤ} (hh : h ∈ cubeDifferenceSupport (translatedIntegerBox a T))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsize : δ * (translatedIntegerBox a T).card ≤
      ((derivativeSupport (translatedIntegerBox a T) h).card : ℝ)) :
    let Q := translatedIntegerBox a T
    let R := derivativeSupport Q h
    ((1 : ℝ) / ((j : ℝ) + 2) ^ (j + 2)) ^ Fintype.card ι * δ ^ (j + 1) *
        ((R.card : ℝ) / (Q.card : ℝ) ^ 2) ≤
      (Nat.card (SupportedCube (j + 1) (R : Set (ι → ℤ))) : ℝ) /
        Nat.card (SupportedCube (j + 2) (Q : Set (ι → ℤ))) := by
  let Q := translatedIntegerBox a T
  let lengths := fun i => ((T i : ℤ) - |h i|).toNat
  let origin := fun i => a i + max 0 (-h i)
  let : ∀ i, NeZero (lengths i) := fun i => ⟨(box_overlap_length_pos a T hh i).ne'⟩
  have hR : derivativeSupport Q h = translatedIntegerBox origin lengths :=
    derivativeSupport_translatedIntegerBox a T h
  have hC := (translatedIntegerBox_cubeCount_bounds lengths origin (j + 1)).1
  rw [← hR] at hC
  have hC' : ((1 : ℝ) / ((j : ℝ) + 2) ^ (j + 2)) ^ Fintype.card ι *
      ((derivativeSupport Q h).card : ℝ) ^ (j + 2) ≤
      Nat.card (SupportedCube (j + 1) (derivativeSupport Q h : Set (ι → ℤ))) := by
    convert hC using 1
    push_cast
    ring
  apply overlap_weight_comparison j
    (by exact_mod_cast (translatedIntegerBox_nonempty T a).card_pos)
    (Nat.cast_nonneg _) (by positivity) hδ
    (by exact_mod_cast card_supportedCube_pos (j + 2) (translatedIntegerBox_nonempty T a))
    _ hC' hsize
  exact_mod_cast card_supportedCube_le (j + 2) Q

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BoxOverlapSize
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

theorem weight_correlating_large_overlaps {A : Type*} [AddCommGroup A] [DecidableEq A]
    {Q : Finset A} (hQ : Q.Nonempty) (f u : A → ℂ) {ρ B δ : ℝ}
    (hρ : 0 ≤ ρ) (hB : 0 < B) (hδ : 0 ≤ δ)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) (hu : ∀ x ∈ Q, ‖u x‖ ≤ B)
    (hcorr : ρ ≤ ‖finiteCorrelation Q f u‖) :
    ρ ^ 2 / (2 * B ^ 2) - δ * (cubeDifferenceSupport Q).card / Q.card ≤
      ∑ h ∈ cubeDifferenceSupport Q, (((derivativeSupport Q h).card : ℝ) / (Q.card : ℝ) ^ 2) *
        (if ρ ^ 2 / 2 ≤ ‖finiteCorrelation (derivativeSupport Q h)
            (multiplicativeDerivative f h) (multiplicativeDerivative u h)‖ ∧
          δ * Q.card < ((derivativeSupport Q h).card : ℝ) then (1 : ℝ) else 0) := by
  classical
  let I := cubeDifferenceSupport Q
  let w := fun h => ((derivativeSupport Q h).card : ℝ) / (Q.card : ℝ) ^ 2
  let good := fun h => ρ ^ 2 / 2 ≤ ‖finiteCorrelation (derivativeSupport Q h)
    (multiplicativeDerivative f h) (multiplicativeDerivative u h)‖
  let small := fun h => ((derivativeSupport Q h).card : ℝ) ≤ δ * Q.card
  have hw (h : A) : 0 ≤ w h := by dsimp [w]; positivity
  have hpoint (h : A) : w h * (if good h then (1 : ℝ) else 0) ≤
      w h * (if good h ∧ ¬small h then (1 : ℝ) else 0) + (if small h then w h else 0) := by
    by_cases hg : good h <;> by_cases hs : small h <;> simp [hg, hs, hw]
  have hsplit := Finset.sum_le_sum (fun h (_ : h ∈ I) => hpoint h)
  rw [Finset.sum_add_distrib] at hsplit
  have hgood := weight_correlating_overlaps hQ f u hρ hB hf hu hcorr
  change ρ ^ 2 / (2 * B ^ 2) ≤ ∑ h ∈ I, w h * (if good h then (1 : ℝ) else 0) at hgood
  have hsmall : (∑ h ∈ I, if small h then w h else 0) ≤ δ * I.card / Q.card := by
    rw [← Finset.sum_filter]
    exact weight_small_overlaps hQ hδ
  have hresult : ρ ^ 2 / (2 * B ^ 2) - δ * I.card / Q.card ≤
      ∑ h ∈ I, w h * (if good h ∧ ¬small h then (1 : ℝ) else 0) := by linarith
  simpa only [I, w, good, small, not_le] using hresult

theorem weight_correlating_large_box_overlaps {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℤ) (T : ι → ℕ) [∀ i, NeZero (T i)] (f u : (ι → ℤ) → ℂ)
    {ρ B δ : ℝ} (hρ : 0 ≤ ρ) (hB : 0 < B) (hδ : 0 ≤ δ)
    (hf : ∀ x ∈ translatedIntegerBox a T, ‖f x‖ ≤ 1)
    (hu : ∀ x ∈ translatedIntegerBox a T, ‖u x‖ ≤ B)
    (hcorr : ρ ≤ ‖finiteCorrelation (translatedIntegerBox a T) f u‖) :
    let Q := translatedIntegerBox a T
    ρ ^ 2 / (2 * B ^ 2) - 2 ^ Fintype.card ι * δ ≤
      ∑ h ∈ cubeDifferenceSupport Q, (((derivativeSupport Q h).card : ℝ) / (Q.card : ℝ) ^ 2) *
        (if ρ ^ 2 / 2 ≤ ‖finiteCorrelation (derivativeSupport Q h)
            (multiplicativeDerivative f h) (multiplicativeDerivative u h)‖ ∧
          δ * Q.card < ((derivativeSupport Q h).card : ℝ) then (1 : ℝ) else 0) := by
  let Q := translatedIntegerBox a T
  have hQ : Q.Nonempty := translatedIntegerBox_nonempty T a
  have hq : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have hd : ((cubeDifferenceSupport Q).card : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι * Q.card := by
    exact_mod_cast card_box_differenceSupport_le a T
  have hloss : δ * (cubeDifferenceSupport Q).card / Q.card ≤ 2 ^ Fintype.card ι * δ := by
    apply (div_le_iff₀ hq).mpr
    nlinarith [mul_le_mul_of_nonneg_left hd hδ]
  exact le_trans (by linarith) (weight_correlating_large_overlaps hQ f u hρ hB hδ hf hu hcorr)

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

theorem box_gowers_lower_bound_of_overlaps {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℤ) (T : ι → ℕ) [∀ i, NeZero (T i)] (j : ℕ)
    (f : (ι → ℤ) → ℂ) (P : (ι → ℤ) → Prop) [DecidablePred P]
    {δ η μ : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hμ : μ ≤ ∑ h ∈ cubeDifferenceSupport (translatedIntegerBox a T),
      (((derivativeSupport (translatedIntegerBox a T) h).card : ℝ) /
        ((translatedIntegerBox a T).card : ℝ) ^ 2) * (if P h then (1 : ℝ) else 0))
    (hretained : ∀ h ∈ cubeDifferenceSupport (translatedIntegerBox a T), P h →
      δ * (translatedIntegerBox a T).card ≤
        ((derivativeSupport (translatedIntegerBox a T) h).card : ℝ) ∧
      η ≤ finiteSupportGowersNorm (j + 1) (derivativeSupport (translatedIntegerBox a T) h)
        (multiplicativeDerivative f h)) :
    ((1 : ℝ) / ((j : ℝ) + 2) ^ (j + 2)) ^ Fintype.card ι * δ ^ (j + 1) *
        η ^ (2 ^ (j + 1)) * μ ≤
      finiteSupportGowersNorm (j + 2) (translatedIntegerBox a T) f ^ (2 ^ (j + 2)) := by
  let Q := translatedIntegerBox a T
  let c := ((1 : ℝ) / ((j : ℝ) + 2) ^ (j + 2)) ^ Fintype.card ι
  let K := c * δ ^ (j + 1) * η ^ (2 ^ (j + 1))
  let W := fun h => ((derivativeSupport Q h).card : ℝ) / (Q.card : ℝ) ^ 2
  let V := fun h => (Nat.card (SupportedCube (j + 1) (derivativeSupport Q h : Set (ι → ℤ))) : ℝ) /
    Nat.card (SupportedCube (j + 2) (Q : Set (ι → ℤ)))
  let N := fun h => finiteSupportGowersNorm (j + 1) (derivativeSupport Q h) (multiplicativeDerivative f h)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hN (h : ι → ℤ) : 0 ≤ N h := by
    have hφ := (translatedIntegerBox_reflectsPairSums T a).mono
      (fun _ hx => (Finset.mem_filter.mp hx).1 :
        (derivativeSupport Q h : Set (ι → ℤ)) ⊆ (Q : Set (ι → ℤ)))
    dsimp [N]
    rw [finiteSupportGowersNorm_eq_restricted hφ]
    exact restrictedGowersNorm_nonneg j _ _
  have hpoint (h : ι → ℤ) (hh : h ∈ cubeDifferenceSupport Q) :
      K * (W h * (if P h then (1 : ℝ) else 0)) ≤ V h * N h ^ (2 ^ (j + 1)) := by
    by_cases hp : P h
    · simp only [ite_eq_left hp, mul_one]
      have hw : c * δ ^ (j + 1) * W h ≤ V h :=
        box_overlap_cube_weight a T j hh hδ (hretained h hh hp).1
      have hn : η ^ (2 ^ (j + 1)) ≤ N h ^ (2 ^ (j + 1)) :=
        pow_le_pow_left₀ hη (hretained h hh hp).2 _
      calc
        _ = (c * δ ^ (j + 1) * W h) * η ^ (2 ^ (j + 1)) := by dsimp [K]; ring
        _ ≤ _ := mul_le_mul hw hn (pow_nonneg hη _) (by dsimp [V]; positivity)
    · simp only [ite_eq_right hp, mul_zero]
      exact mul_nonneg (by dsimp [V]; positivity) (pow_nonneg (hN h) _)
  calc
    _ ≤ K * (∑ h ∈ cubeDifferenceSupport Q, W h * (if P h then (1 : ℝ) else 0)) :=
      mul_le_mul_of_nonneg_left hμ hK
    _ = ∑ h ∈ cubeDifferenceSupport Q, K * (W h * (if P h then (1 : ℝ) else 0)) :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ h ∈ cubeDifferenceSupport Q, V h * N h ^ (2 ^ (j + 1)) := Finset.sum_le_sum hpoint
    _ = _ := (finiteSupportGowersNorm_derivative (translatedIntegerBox_reflectsPairSums T a)
      (translatedIntegerBox_nonempty T a) j f).symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem side_gt_of_prod_gt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : ι → ℝ) (hS : ∀ i, 0 ≤ S i) (hT : ∀ i, 0 < T i)
    (hST : ∀ i, S i ≤ T i) {δ : ℝ}
    (hprod : δ * ∏ i, T i < ∏ i, S i) (i : ι) : δ * T i < S i := by
  have hrest : (∏ j ∈ Finset.univ.erase i, S j) ≤ ∏ j ∈ Finset.univ.erase i, T j :=
    Finset.prod_le_prod₀ (fun j _ => hS j) (fun j _ => hST j)
  have hrestpos : 0 < ∏ j ∈ Finset.univ.erase i, T j := Finset.prod_pos (fun j _ => hT j)
  have hbound : (∏ j, S j) ≤ S i * ∏ j ∈ Finset.univ.erase i, T j := by
    rw [← Finset.mul_prod_erase Finset.univ S (Finset.mem_univ i)]
    exact mul_le_mul_of_nonneg_left hrest (hS i)
  have hlt := hprod.trans_le hbound
  rw [← Finset.mul_prod_erase Finset.univ T (Finset.mem_univ i), ← mul_assoc] at hlt
  exact (mul_lt_mul_iff_left₀ hrestpos).mp hlt

theorem box_overlap_side_gt_of_card_gt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℤ) (T : ι → ℕ) (hT : ∀ i, 0 < T i) (h : ι → ℤ) {δ : ℝ}
    (hcard : δ * (translatedIntegerBox a T).card <
      ((derivativeSupport (translatedIntegerBox a T) h).card : ℝ)) (i : ι) :
    δ * T i < (((T i : ℤ) - |h i|).toNat : ℝ) := by
  have hlen (j : ι) : ((T j : ℤ) - |h j|).toNat ≤ T j := by
    have ha := abs_nonneg (h j)
    omega
  apply side_gt_of_prod_gt (fun j => (((T j : ℤ) - |h j|).toNat : ℝ))
    (fun j => (T j : ℝ)) (fun j => Nat.cast_nonneg _) (fun j => by exact_mod_cast hT j)
    (fun j => by exact_mod_cast hlen j) _ i
  rw [derivativeSupport_translatedIntegerBox] at hcard
  simpa only [translatedIntegerBox, card_translateSupport, card_integerBox, Nat.cast_prod] using hcard

theorem cardinality_ge_overlap_weight {A : Type*} [AddCommGroup A] [DecidableEq A]
    {Q : Finset A} (hQ : Q.Nonempty) (I : Finset A) (P : A → Prop) [DecidablePred P]
    {μ : ℝ}
    (hweight : μ ≤ ∑ h ∈ I, (((derivativeSupport Q h).card : ℝ) / (Q.card : ℝ) ^ 2) *
      (if P h then (1 : ℝ) else 0)) :
    μ * Q.card ≤ ((I.filter P).card : ℝ) := by
  have hq : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have hbound (h : A) : ((derivativeSupport Q h).card : ℝ) / (Q.card : ℝ) ^ 2 ≤
      1 / Q.card := by
    have hc : ((derivativeSupport Q h).card : ℝ) ≤ Q.card := by
      exact_mod_cast Finset.card_filter_le Q (fun x => x + h ∈ Q)
    apply (div_le_div_iff₀ (sq_pos_of_pos hq) hq).mpr
    nlinarith
  have hsum : (∑ h ∈ I, (((derivativeSupport Q h).card : ℝ) / (Q.card : ℝ) ^ 2) *
      (if P h then (1 : ℝ) else 0)) ≤ ((I.filter P).card : ℝ) / Q.card := by
    calc
      _ = ∑ h ∈ I.filter P, ((derivativeSupport Q h).card : ℝ) / (Q.card : ℝ) ^ 2 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro h _
        split_ifs <;> simp
      _ ≤ ∑ _h ∈ I.filter P, 1 / (Q.card : ℝ) := Finset.sum_le_sum (fun h _ => hbound h)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  exact (le_div_iff₀ hq).mp (hweight.trans hsum)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CoefficientDensityAverage
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem retained_coefficient_density_average {W R X : Type*}
    [MeasurableSpace W] [MeasurableSpace R] [MeasurableSpace X]
    (μ : Measure W) (ρ : Measure R) (ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [SFinite ν]
    (D : R → X → ℝ) (hD : Measurable (Function.uncurry D))
    (hprob : ∀ r, (∀ x, 0 ≤ D r x) ∧ Integrable (D r) ν ∧ (∫ x, D r x ∂ν) = 1)
    (φ : W × X → ℝ) (hφ : Measurable φ) {C : ℝ} (hbound : ∀ p, ‖φ p‖ ≤ C) :
    (∫ p : (W × R) × X, D p.1.2 p.2*φ (p.1.1, p.2) ∂(μ.prod ρ).prod ν) =
      ∫ p : W × X, densityMixture ρ D p.2*φ p ∂μ.prod ν := by
  have hD' : Measurable (fun p : (W × R) × X => D p.1.2 p.2) :=
    hD.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hj := densityMixture_joint_integrable (μ.prod ρ) ν (fun wr => D wr.2) hD'
    (Filter.Eventually.of_forall (fun wr => hprob wr.2))
  have hi : Integrable (fun p : (W × R) × X => D p.1.2 p.2*φ (p.1.1, p.2)) ((μ.prod ρ).prod ν) :=
    hj.mul_bdd (hφ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hbound (p.1.1, p.2)))
  have havg := densityMixture_probability_density ρ ν D hD (Filter.Eventually.of_forall hprob)
  have hmavg : Measurable (densityMixture ρ D) := hD.stronglyMeasurable.integral_prod_left'.measurable
  have hiavg := densityMixture_joint_integrable μ ν (fun _ : W => densityMixture ρ D)
    (hmavg.comp measurable_snd) (Filter.Eventually.of_forall (fun _ => havg))
  have hr : Integrable (fun p : W × X => densityMixture ρ D p.2*φ p) (μ.prod ν) :=
    hiavg.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  rw [integral_prod _ hi, integral_prod _ hi.integral_prod_left, integral_prod _ hr]
  apply integral_congr_ae
  filter_upwards [] with w
  exact (densityMixture_test_integral ρ ν D
    (densityMixture_joint_integrable ρ ν D hD (Filter.Eventually.of_forall hprob))
    (fun x => φ (w, x)) (hφ.comp (measurable_const.prodMk measurable_id)) (fun x => hbound (w, x))).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.LocalBohrAlmostPeriodsRelative
noncomputable section
namespace OAI

section

namespace Erdos3.CyclicBohr.Set

open _root_.Finset
open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

noncomputable def characterBasis (Delta : Finset (AddChar (ZMod N) ℂ))
    (r : ℝ≥0) : Set N :=
  ofFrequencies (Delta.map AddChar.zmodAddEquiv.symm.toEmbedding) r r.coe_nonneg

@[simp] theorem rank_characterBasis (Delta : Finset (AddChar (ZMod N) ℂ)) (r : ℝ≥0) :
    (characterBasis Delta r).rank = Delta.card := by
  simp [characterBasis]

@[simp] theorem radius_characterBasis (Delta : Finset (AddChar (ZMod N) ℂ)) (r : ℝ≥0) :
    (characterBasis Delta r).radius = r := rfl

theorem norm_one_sub_le_of_mem_characterBasis
    {Delta : Finset (AddChar (ZMod N) ℂ)} {r : ℝ≥0} {x : ZMod N}
    (hx : x ∈ characterBasis Delta r) {psi : AddChar (ZMod N) ℂ} (hpsi : psi ∈ Delta) :
    ‖1 - psi x‖ ≤ r := by
  have hmem : AddChar.zmodAddEquiv.symm psi ∈
      Delta.map AddChar.zmodAddEquiv.symm.toEmbedding :=
    Finset.mem_map.mpr ⟨psi, hpsi, rfl⟩
  have h := mem_iff.mp hx _ hmem
  simpa only [characterBasis, radius_ofFrequencies, character,
    AddEquiv.apply_symm_apply] using h

theorem norm_one_sub_le_of_mem_characterBasis_addSpan
    {Delta : Finset (AddChar (ZMod N) ℂ)} {r : ℝ≥0} {x : ZMod N}
    (hx : x ∈ characterBasis Delta r) {psi : AddChar (ZMod N) ℂ}
    (hpsi : psi ∈ Delta.addSpan) :
    ‖1 - psi x‖ ≤ (Delta.card : ℝ) * r := by
  obtain ⟨epsilon, hepsilon, hsum⟩ := Finset.mem_addSpan.mp hpsi
  rw [← hsum, AddChar.sum_apply]
  calc
    ‖1 - ∏ gamma ∈ Delta, (epsilon gamma • gamma) x‖ ≤
        ∑ gamma ∈ Delta, ‖1 - (epsilon gamma • gamma) x‖ :=
      norm_one_sub_prod_le_sum Delta _ (fun gamma _ => by simp)
    _ ≤ ∑ _gamma ∈ Delta, (r : ℝ) := by
      apply Finset.sum_le_sum
      intro gamma hgamma
      have h := norm_one_sub_le_of_mem_characterBasis hx hgamma
      rcases hepsilon gamma with hneg | hzero | hone
      · rw [hneg, neg_one_zsmul, AddChar.neg_apply, AddChar.map_neg_eq_conj]
        have heq : ‖1 - (starRingEnd ℂ) (gamma x)‖ = ‖1 - gamma x‖ := by
          simpa using (RCLike.norm_conj (1 - gamma x))
        rwa [heq]
      · simp [hzero]
      · simpa [hone] using h
    _ = (Delta.card : ℝ) * r := by simp

noncomputable def adjoinCharacters (B : Set N)
    (Delta : Finset (AddChar (ZMod N) ℂ)) (sigma r : ℝ≥0) : Set N :=
  (B.ndilate sigma).meet (characterBasis Delta r)

theorem rank_adjoinCharacters_le (B : Set N)
    (Delta : Finset (AddChar (ZMod N) ℂ)) (sigma r : ℝ≥0) :
    (adjoinCharacters B Delta sigma r).rank ≤ B.rank + Delta.card := by
  simpa only [adjoinCharacters, rank_ndilate, rank_characterBasis] using
    rank_meet_le (B.ndilate sigma) (characterBasis Delta r)

@[simp] theorem radius_adjoinCharacters (B : Set N)
    (Delta : Finset (AddChar (ZMod N) ℂ)) (sigma r : ℝ≥0) :
    (adjoinCharacters B Delta sigma r).radius = min ((sigma : ℝ) * B.radius) r := by
  simp only [adjoinCharacters, radius_meet, radius_ndilate, radius_characterBasis]

theorem adjoinCharacters_subset_ndilate (B : Set N)
    (Delta : Finset (AddChar (ZMod N) ℂ)) (sigma r : ℝ≥0) :
    (adjoinCharacters B Delta sigma r).carrier ⊆ (B.ndilate sigma).carrier :=
  carrier_meet_subset_left _ _

theorem norm_one_sub_le_of_relative_cover
    (B : Set N) (hBreg : B.IsRankRegular)
    {Delta Q : Finset (AddChar (ZMod N) ℂ)} {sigma r : ℝ≥0}
    (hsigma : sigma ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    (hcover : ∀ psi ∈ Q, ∃ z ∈ Delta.addSpan,
      ∃ s ∈ Chang.largeSpectrum B.carrier (1 / 2), psi = z + s)
    {x : ZMod N} (hx : x ∈ adjoinCharacters B Delta sigma r)
    {psi : AddChar (ZMod N) ℂ} (hpsi : psi ∈ Q) :
    ‖1 - psi x‖ ≤ (Delta.card : ℝ) * r +
      800 * ((max B.rank 1 : ℕ) : ℝ) * sigma := by
  obtain ⟨z, hz, s, hs, rfl⟩ := hcover psi hpsi
  have hxB := adjoinCharacters_subset_ndilate B Delta sigma r hx
  have hxDelta : x ∈ characterBasis Delta r :=
    carrier_meet_subset_right (B.ndilate sigma) (characterBasis Delta r) hx
  have hzbound := norm_one_sub_le_of_mem_characterBasis_addSpan hxDelta hz
  have hsbound := Erdos3.norm_one_sub_le_of_mem_largeSpectrum_half hBreg hsigma hs hxB
  rw [AddChar.add_apply]
  exact (norm_one_sub_mul_of_norm_le_one (by simp)).trans (add_le_add hzbound hsbound)

theorem exists_regular_bohr_of_relative_cover
    (B : Set N) (hBpos : 0 < B.radius) (hBreg : B.IsRankRegular)
    {Delta Q : Finset (AddChar (ZMod N) ℂ)} {sigma r : ℝ≥0}
    (hsigma0 : 0 < sigma) (hr0 : 0 < r)
    (hsigma : sigma ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    (hcover : ∀ psi ∈ Q, ∃ z ∈ Delta.addSpan,
      ∃ s ∈ Chang.largeSpectrum B.carrier (1 / 2), psi = z + s) :
    ∃ R : Set N, R.IsRankRegular ∧ R.rank ≤ B.rank + Delta.card ∧
      min ((sigma : ℝ) * B.radius) r / 2 ≤ R.radius ∧
      R.radius ≤ min ((sigma : ℝ) * B.radius) r ∧
      R.carrier ⊆ (B.ndilate sigma).carrier ∧
      ∀ x ∈ R.carrier, ∀ psi ∈ Q,
        ‖1 - psi x‖ ≤ (Delta.card : ℝ) * r +
          800 * ((max B.rank 1 : ℕ) : ℝ) * sigma := by
  let D := adjoinCharacters B Delta sigma r
  have hDpos : 0 < D.radius := by
    rw [radius_adjoinCharacters]
    exact lt_min (mul_pos (by exact_mod_cast hsigma0) hBpos) (by exact_mod_cast hr0)
  obtain ⟨R, hfreq, hRreg, hlo, hhi, hsub, _⟩ :=
    exists_controlled_regular_subdilate D hDpos 1 (by norm_num) le_rfl
  have hRD : R.carrier ⊆ D.carrier := by simpa only [ndilate_one] using hsub
  have hrank : R.rank = D.rank := congrArg Finset.card hfreq
  refine ⟨R, hRreg, hrank.le.trans (rank_adjoinCharacters_le B Delta sigma r), ?_, ?_,
    hRD.trans (adjoinCharacters_subset_ndilate B Delta sigma r), ?_⟩
  · simpa only [NNReal.coe_one, one_mul, D, radius_adjoinCharacters] using hlo
  · simpa only [NNReal.coe_one, one_mul, D, radius_adjoinCharacters] using hhi
  · intro x hx psi hpsi
    exact norm_one_sub_le_of_relative_cover B hBreg hsigma hcover (hRD hx) hpsi

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3.RelativeChangSanders

open scoped NNReal

variable {N : ℕ} [NeZero N]

theorem localChangBaseScale_pos (B : CyclicBohr.Set N) (X : Finset (ZMod N)) (eta : ℝ) :
    0 < localChangBaseScale B X eta := by
  unfold localChangBaseScale
  positivity

theorem exists_regular_relative_spectrum_controller
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hBreg : B.IsRankRegular)
    (X : Finset (ZMod N)) (hX : X.Nonempty) (hXB : X ⊆ B.carrier)
    (eta : ℝ) (heta : 0 < eta) (sigma r : ℝ≥0)
    (hsigma0 : 0 < sigma) (hr0 : 0 < r)
    (hsigma : sigma ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0)) :
    ∃ rho : ℝ≥0, ∃ C : CyclicBohr.Set N,
      ∃ Delta : Finset (AddChar (ZMod N) ℂ), ∃ R : CyclicBohr.Set N,
        1 / 2 ≤ rho ∧ rho ≤ 1 ∧
        C = B.ndilate (rho * localChangBaseScale B X eta) ∧
        C.IsRankRegular ∧
        (Delta.card : ℝ) ≤ localChangDimension B X eta ∧
        Delta ⊆ Chang.largeSpectrum X eta ∧
        R.IsRankRegular ∧ R.rank ≤ B.rank + Delta.card ∧
        min ((sigma : ℝ) * ((localChangBaseScale B X eta : ℝ) * B.radius / 2)) r / 2 ≤
          R.radius ∧
        R.radius ≤ min ((sigma : ℝ) * ((localChangBaseScale B X eta : ℝ) * B.radius)) r ∧
        R.carrier ⊆ (C.ndilate sigma).carrier ∧
        ∀ x ∈ R.carrier, ∀ psi ∈ Chang.largeSpectrum X eta,
          ‖1 - psi x‖ ≤ localChangDimension B X eta * r +
            800 * ((max B.rank 1 : ℕ) : ℝ) * sigma := by
  obtain ⟨rho, C, Delta, hrho0, hrho1, hC, hCreg, hcard, hDelta, hcover⟩ :=
    exists_relativeLargeSpectrum_cover B hBpos hBreg X hX hXB eta heta
  have hCrank : C.rank = B.rank := by simp [hC]
  have hrho0R : (1 / 2 : ℝ) ≤ rho := by exact_mod_cast hrho0
  have hrho1R : (rho : ℝ) ≤ 1 := by exact_mod_cast hrho1
  have ha : (0 : ℝ) < localChangBaseScale B X eta := by
    exact_mod_cast localChangBaseScale_pos B X eta
  have hCradius : C.radius = (rho : ℝ) * ((localChangBaseScale B X eta : ℝ) * B.radius) := by
    simp only [hC, CyclicBohr.Set.radius_ndilate, NNReal.coe_mul, mul_assoc]
  have hCpos : 0 < C.radius := by
    rw [hCradius]
    exact mul_pos (by linarith) (mul_pos ha hBpos)
  have hClo : (localChangBaseScale B X eta : ℝ) * B.radius / 2 ≤ C.radius := by
    rw [hCradius]
    nlinarith [mul_nonneg ha.le hBpos.le]
  have hChi : C.radius ≤ (localChangBaseScale B X eta : ℝ) * B.radius := by
    rw [hCradius]
    nlinarith [mul_nonneg ha.le hBpos.le]
  have hsigmaC : sigma ≤ 1 / (100 * (2 * max C.rank 1 : ℕ) : ℝ≥0) := by
    simpa only [hCrank] using hsigma
  obtain ⟨R, hRreg, hRrank, hRlo, hRhi, hRsub, hRphase⟩ :=
    CyclicBohr.Set.exists_regular_bohr_of_relative_cover
      C hCpos hCreg hsigma0 hr0 hsigmaC hcover
  refine ⟨rho, C, Delta, R, hrho0, hrho1, hC, hCreg, hcard, hDelta, hRreg,
    ?_, ?_, ?_, hRsub, ?_⟩
  · simpa only [hCrank] using hRrank
  · apply le_trans _ hRlo
    exact div_le_div_of_nonneg_right
      (min_le_min_right (r : ℝ) (mul_le_mul_of_nonneg_left hClo sigma.coe_nonneg))
      (by norm_num)
  · apply hRhi.trans
    exact min_le_min_right (r : ℝ) (mul_le_mul_of_nonneg_left hChi sigma.coe_nonneg)
  · intro x hx psi hpsi
    have hphase := hRphase x hx psi hpsi
    rw [hCrank] at hphase
    exact hphase.trans (add_le_add
      (mul_le_mul_of_nonneg_right hcard r.coe_nonneg) le_rfl)

end Erdos3.RelativeChangSanders

end

section

open scoped BigOperators

namespace Erdos3

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem finiteFourierCoeff_finiteIndicator (A : Finset G) (psi : AddChar G ℂ) :
    finiteFourierCoeff (finiteIndicator A) psi =
      (∑ a ∈ A, star (psi a)) / (Fintype.card G : ℂ) := by
  simp [finiteFourierCoeff, Fintype.expect_eq_sum_div_card, finiteIndicator, ite_mul]

theorem finiteFourierCoeff_averagingKernel {A : Finset G} (hA : A.Nonempty)
    (psi : AddChar G ℂ) :
    finiteFourierCoeff (averagingKernel A) psi = setFourierMultiplier A psi := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcard : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have heq : finiteFourierCoeff (averagingKernel A) psi =
      ((Fintype.card G : ℂ) / A.card) * finiteFourierCoeff (finiteIndicator A) psi := by
    unfold finiteFourierCoeff averagingKernel
    simp only [mul_assoc, Finset.mul_expect]
  rw [heq, finiteFourierCoeff_finiteIndicator, setFourierMultiplier,
    Finset.expect_eq_sum_div_card]
  field_simp

theorem sum_sq_setFourierMultiplier {A : Finset G} (hA : A.Nonempty) :
    (∑ psi : AddChar G ℂ, ‖setFourierMultiplier A psi‖ ^ 2) =
      (Fintype.card G : ℝ) / A.card := by
  simp_rw [← finiteFourierCoeff_averagingKernel hA]
  rw [finiteFourier_parseval, mean_averagingKernel_norm_sq hA]

theorem fourierL1_triple_average_sq_le {A L : Finset G}
    (hA : A.Nonempty) (hL : L.Nonempty) (M : Finset G) :
    fourierL1 (finiteSetAverage L (finiteSetAverage A (finiteIndicator M))) ^ 2 ≤
      (M.card : ℝ) / L.card := by
  let s : ℝ := ∑ psi : AddChar G ℂ,
    ‖setFourierMultiplier L psi‖ * ‖finiteFourierCoeff (finiteIndicator M) psi‖
  have hbound : fourierL1 (finiteSetAverage L (finiteSetAverage A (finiteIndicator M))) ≤ s := by
    unfold fourierL1
    apply Finset.sum_le_sum
    intro psi _
    rw [finiteFourierCoeff_finiteSetAverage, finiteFourierCoeff_finiteSetAverage]
    simp only [norm_mul]
    have hAone := norm_setFourierMultiplier_le_one hA psi
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) hAone) (norm_nonneg _)
  have hnonneg : 0 ≤ fourierL1
      (finiteSetAverage L (finiteSetAverage A (finiteIndicator M))) :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hCS : s ^ 2 ≤
      (∑ psi : AddChar G ℂ, ‖setFourierMultiplier L psi‖ ^ 2) *
        ∑ psi : AddChar G ℂ, ‖finiteFourierCoeff (finiteIndicator M) psi‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  rw [sum_sq_setFourierMultiplier hL, finiteFourier_parseval, mean_indicator_norm_sq] at hCS
  have hN : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcancel : ((Fintype.card G : ℝ) / L.card) * (M.card / (Fintype.card G : ℝ)) =
      (M.card : ℝ) / L.card := by field_simp
  exact (pow_le_pow_left₀ hnonneg hbound 2).trans (hCS.trans_eq hcancel)

theorem fourierL1_triple_average_le {A L : Finset G}
    (hA : A.Nonempty) (hL : L.Nonempty) (M : Finset G) :
    fourierL1 (finiteSetAverage L (finiteSetAverage A (finiteIndicator M))) ≤
      Real.sqrt ((M.card : ℝ) / L.card) :=
  Real.le_sqrt_of_sq_le (fourierL1_triple_average_sq_le hA hL M)

end Erdos3

end

section

namespace Erdos3.CyclicCrootSisask

open scoped BigOperators

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem finiteSetAverage_ofReal (A : Finset (ZMod N)) (u : ZMod N → ℝ) :
    finiteSetAverage A (fun x => (u x : ℂ)) = fun x => (setAverageTranslate A u x : ℂ) := by
  funext x
  rw [finiteSetAverage, Finset.expect_eq_sum_div_card, setAverageTranslate]
  push_cast
  rfl

omit [NeZero N] in
theorem iteratedFiniteSetAverage_ofReal (A : Finset (ZMod N)) (u : ZMod N → ℝ) (q : ℕ) :
    iteratedFiniteSetAverage A (fun x => (u x : ℂ)) q =
      fun x => (iteratedSetAverage A u q x : ℂ) := by
  induction q with
  | zero => rfl
  | succ q ih =>
      rw [iteratedFiniteSetAverage, ih, finiteSetAverage_ofReal]
      rfl

omit [NeZero N] in
theorem finiteIndicator_eq_ofReal_realSetIndicator (M : Finset (ZMod N)) :
    finiteIndicator M = fun x => (realSetIndicator M x : ℂ) := by
  funext x
  by_cases hx : x ∈ M <;> simp [finiteIndicator, realSetIndicator, hx]

omit [NeZero N] in
theorem triple_average_ofReal (A L M : Finset (ZMod N)) :
    finiteSetAverage L (finiteSetAverage A (finiteIndicator M)) =
      fun x => (setAverageTranslate L (setAverageTranslate A (realSetIndicator M)) x : ℂ) := by
  rw [finiteIndicator_eq_ofReal_realSetIndicator, finiteSetAverage_ofReal, finiteSetAverage_ofReal]

theorem triple_translate_le_of_iterated_approx
    {A L X : Finset (ZMod N)} (hA : A.Nonempty) (hL : L.Nonempty) (hX : X.Nonempty)
    (M : Finset (ZMod N)) (q : ℕ) {delta eta theta : ℝ}
    (heta : 0 ≤ eta) (htheta : 0 ≤ theta) (t x : ZMod N) :
    let u := setAverageTranslate L (setAverageTranslate A (realSetIndicator M))
    (∀ y, |iteratedSetAverage X u q y - u y| ≤ delta) →
    (∀ psi ∈ Chang.largeSpectrum X eta, ‖1 - psi t‖ ≤ theta) →
    |u (x - t) - u x| ≤
      2 * delta + (theta + 2 * eta ^ q) * Real.sqrt ((M.card : ℝ) / L.card) := by
  intro u happrox hphase
  let f := finiteSetAverage L (finiteSetAverage A (finiteIndicator M))
  have hf : f = fun y => (u y : ℂ) := triple_average_ofReal A L M
  have happrox' : ∀ y, ‖iteratedFiniteSetAverage X f q y - f y‖ ≤ delta := by
    intro y
    rw [hf, iteratedFiniteSetAverage_ofReal]
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using happrox y
  have h := translate_le_of_iteratedFiniteSetAverage_approx hX q f heta htheta t x happrox' hphase
  have hreal : |u (x - t) - u x| ≤ 2 * delta + (theta + 2 * eta ^ q) * fourierL1 f := by
    simpa only [hf, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h
  exact hreal.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (fourierL1_triple_average_le hA hL M)
      (add_nonneg htheta (mul_nonneg (by norm_num) (pow_nonneg heta q)))))

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3

open scoped BigOperators NNReal Pointwise

variable {N : ℕ} [NeZero N]

namespace RelativeChangSanders

theorem localChangBaseScale_le_one
    (B : CyclicBohr.Set N) (X : Finset (ZMod N)) (eta : ℝ) :
    localChangBaseScale B X eta ≤ 1 := by
  have hd : (1 : ℝ≥0) ≤ (2 * max B.rank 1 : ℕ) := by
    exact_mod_cast (show 1 ≤ 2 * max B.rank 1 by omega)
  have hk : (1 : ℝ≥0) ≤ (2 * localChangCap B X eta + 1 : ℕ) := by
    exact_mod_cast (show 1 ≤ 2 * localChangCap B X eta + 1 by omega)
  unfold localChangBaseScale
  rw [← one_div, div_le_one (by positivity)]
  nlinarith

end RelativeChangSanders

namespace CyclicCrootSisask

open RelativeChangSanders

theorem exists_local_bohr_triple_almostPeriods
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hBreg : B.IsRankRegular)
    {A S L : Finset (ZMod N)} (hA : A.Nonempty) (hS : S.Nonempty) (hL : L.Nonempty)
    (hSB : S - S ⊆ B.carrier) (M : Finset (ZMod N))
    (q : ℕ) (hq : 0 < q) {delta : ℝ} (hdelta : 0 < delta)
    (sigma r : ℝ≥0) (hsigma0 : 0 < sigma) (hr0 : 0 < r)
    (hsigma : sigma ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0)) :
    let m := convolutionMomentOrder M L
    let k := crootSisaskSampleSize m ((delta / q) / Real.exp 1)
    let u := setAverageTranslate L (setAverageTranslate A (realSetIndicator M))
    ∃ (X : Finset (ZMod N)) (R : CyclicBohr.Set N),
      0 ∈ X ∧ X ⊆ S - S ∧
      (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ X.card) ∧
      R.IsRankRegular ∧ (R.rank : ℝ) ≤ B.rank + localChangDimension B X (1 / 2) ∧
      min ((sigma : ℝ) * ((localChangBaseScale B X (1 / 2) : ℝ) * B.radius / 2)) r / 2 ≤
        R.radius ∧
      R.carrier ⊆ B.carrier ∧
      ∀ t ∈ R.carrier, ∀ x,
        |u (x + t) - u x| ≤ 2 * delta +
          (localChangDimension B X (1 / 2) * r +
            800 * ((max B.rank 1 : ℕ) : ℝ) * sigma + 2 * (1 / 2 : ℝ) ^ q) *
              Real.sqrt ((M.card : ℝ) / L.card) := by
  intro m k u
  obtain ⟨T, X, z, hTS, hz, hXeq, hzero, hXS, hcount, happrox⟩ :=
    exists_local_boosted_triple_almostPeriods hA hS hL M q hq hdelta
  have hX : X.Nonempty := ⟨0, hzero⟩
  obtain ⟨rho, C, Delta, R, hrho0, hrho1, hC, hCreg, hcard, hDelta,
      hRreg, hRrank, hRwidth, hRupper, hRsub, hphase⟩ :=
    exists_regular_relative_spectrum_controller B hBpos hBreg X hX (hXS.trans hSB)
      (1 / 2) (by norm_num) sigma r hsigma0 hr0 hsigma
  have hsigma1 : sigma ≤ 1 := by
    apply hsigma.trans
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ 100 * (2 * max B.rank 1) by omega)
  have ha1 := localChangBaseScale_le_one B X (1 / 2)
  have hscale : sigma * (rho * localChangBaseScale B X (1 / 2)) ≤ 1 := by
    calc
      sigma * (rho * localChangBaseScale B X (1 / 2)) ≤ 1 * (1 * 1) :=
        mul_le_mul hsigma1 (mul_le_mul hrho1 ha1 (by positivity) (by norm_num))
          (by positivity) (by norm_num)
      _ = 1 := by norm_num
  have hCB : (C.ndilate sigma).carrier ⊆ B.carrier := by
    rw [hC, CyclicBohr.Set.ndilate_ndilate]
    simpa only [CyclicBohr.Set.ndilate_one] using
      CyclicBohr.Set.carrier_ndilate_mono (B := B) hscale
  have hcountX : (((A.card : ℝ) ^ k / 2 * S.card) /
      ((A + S).card : ℝ) ^ k ≤ X.card) := by simpa [hXeq] using hcount
  have hdim0 : 0 ≤ localChangDimension B X (1 / 2) :=
    (Nat.cast_nonneg Delta.card).trans hcard
  refine ⟨X, R, hzero, hXS, hcountX, hRreg, ?_, hRwidth, hRsub.trans hCB, ?_⟩
  · have hRrankR : (R.rank : ℝ) ≤ B.rank + Delta.card := by exact_mod_cast hRrank
    exact hRrankR.trans (add_le_add le_rfl hcard)
  · intro t ht x
    have htheta : 0 ≤ localChangDimension B X (1 / 2) * (r : ℝ) +
        800 * ((max B.rank 1 : ℕ) : ℝ) * sigma := by positivity
    have h := triple_translate_le_of_iterated_approx hA hL hX M q
      (eta := (1 / 2 : ℝ)) (by norm_num) htheta t (x + t) happrox
      (fun psi hpsi => hphase t ht psi hpsi)
    simpa only [add_sub_cancel_right, abs_sub_comm] using h

end CyclicCrootSisask
end Erdos3

end

section

namespace Erdos3.CyclicCrootSisask

open scoped BigOperators NNReal Pointwise
open RelativeChangSanders

variable {N : ℕ} [NeZero N]

theorem exists_local_bohr_triple_almostPeriods_relative
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hBreg : B.IsRankRegular)
    {A S L : Finset (ZMod N)} (hA : A.Nonempty) (hS : S.Nonempty) (hL : L.Nonempty)
    (hSB : S ⊆ B.carrier) (M : Finset (ZMod N))
    (q : ℕ) (hq : 0 < q) {delta : ℝ} (hdelta : 0 < delta)
    (sigma r : ℝ≥0) (hsigma0 : 0 < sigma) (hr0 : 0 < r)
    (hsigma : sigma ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0)) :
    let m := convolutionMomentOrder M L
    let k := crootSisaskSampleSize m ((delta / q) / Real.exp 1)
    let u := setAverageTranslate L (setAverageTranslate A (realSetIndicator M))
    ∃ (T : Finset (ZMod N)) (R : CyclicBohr.Set N),
      T.Nonempty ∧ T ⊆ S ∧
      (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card) ∧
      R.IsRankRegular ∧ (R.rank : ℝ) ≤ B.rank + localChangDimension B T (1 / 2) ∧
      min ((sigma : ℝ) * ((localChangBaseScale B T (1 / 2) : ℝ) * B.radius / 2)) r / 2 ≤
        R.radius ∧
      R.radius ≤ r ∧
      R.carrier ⊆ B.carrier ∧
      ∀ t ∈ R.carrier, ∀ x,
        |u (x + t) - u x| ≤ 2 * delta +
          (localChangDimension B T (1 / 2) * r +
            800 * ((max B.rank 1 : ℕ) : ℝ) * sigma + 2 * (1 / 2 : ℝ) ^ q) *
              Real.sqrt ((M.card : ℝ) / L.card) := by
  intro m k u
  obtain ⟨T, X, z, hTS, hz, hXeq, hzero, hXS, hcount, happrox⟩ :=
    exists_local_boosted_triple_almostPeriods hA hS hL M q hq hdelta
  have hX : X.Nonempty := ⟨0, hzero⟩
  have hT : T.Nonempty := ⟨z, hz⟩
  obtain ⟨rho, C, Delta, R, hrho0, hrho1, hC, hCreg, hcard, hDelta,
      hRreg, hRrank, hRwidth, hRupper, hRsub, hphase⟩ :=
    exists_regular_relative_spectrum_controller B hBpos hBreg T hT (hTS.trans hSB)
      (1 / 2) (by norm_num) sigma r hsigma0 hr0 hsigma
  have hsigma1 : sigma ≤ 1 := by
    apply hsigma.trans
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ 100 * (2 * max B.rank 1) by omega)
  have ha1 := localChangBaseScale_le_one B T (1 / 2)
  have hscale : sigma * (rho * localChangBaseScale B T (1 / 2)) ≤ 1 := by
    calc
      sigma * (rho * localChangBaseScale B T (1 / 2)) ≤ 1 * (1 * 1) :=
        mul_le_mul hsigma1 (mul_le_mul hrho1 ha1 (by positivity) (by norm_num))
          (by positivity) (by norm_num)
      _ = 1 := by norm_num
  have hCB : (C.ndilate sigma).carrier ⊆ B.carrier := by
    rw [hC, CyclicBohr.Set.ndilate_ndilate]
    simpa only [CyclicBohr.Set.ndilate_one] using
      CyclicBohr.Set.carrier_ndilate_mono (B := B) hscale
  have hdim0 : 0 ≤ localChangDimension B T (1 / 2) :=
    (Nat.cast_nonneg Delta.card).trans hcard
  refine ⟨T, R, hT, hTS, hcount, hRreg, ?_, hRwidth,
    hRupper.trans (min_le_right _ _), hRsub.trans hCB, ?_⟩
  · have hRrankR : (R.rank : ℝ) ≤ B.rank + Delta.card := by exact_mod_cast hRrank
    exact hRrankR.trans (add_le_add le_rfl hcard)
  · intro t ht x
    have htheta : 0 ≤ localChangDimension B T (1 / 2) * (r : ℝ) +
        800 * ((max B.rank 1 : ℕ) : ℝ) * sigma := by positivity
    have h := triple_translate_le_of_iterated_approx hA hL hX M q
      (eta := (1 / 2 : ℝ)) (by norm_num) htheta t (x + t) happrox
      (fun psi hpsi => hphase t ht psi (by
        rw [hXeq] at hpsi
        exact (Chang.mem_largeSpectrum_map_subRight_iff T z (1 / 2) psi).1 hpsi))
    simpa only [add_sub_cancel_right, abs_sub_comm] using h

end Erdos3.CyclicCrootSisask

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.DifferenceEventProbability
noncomputable section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

open scoped BigOperators Pointwise

variable {N : ℕ}

theorem setAverageTranslate_eq_expect (A : Finset (ZMod N)) (f : ZMod N → ℝ) (x : ZMod N) :
    setAverageTranslate A f x = 𝔼 a ∈ A, f (x - a) := by
  rw [setAverageTranslate, Finset.expect_eq_sum_div_card]

noncomputable def differenceEventProbability
    (A₁ A₂ K : Finset (ZMod N)) (t : ZMod N) : ℝ :=
  𝔼 a ∈ A₁, 𝔼 b ∈ A₂, realSetIndicator K (a - b + t)

theorem differenceEventProbability_eq_triple
    (A₁ A₂ K : Finset (ZMod N)) (t : ZMod N) :
    differenceEventProbability A₁ A₂ K t =
      setAverageTranslate (-A₁) (setAverageTranslate A₂ (realSetIndicator K)) t := by
  rw [differenceEventProbability, setAverageTranslate_eq_expect, Finset.expect_neg_index]
  apply Finset.expect_congr rfl
  intro a _
  rw [setAverageTranslate_eq_expect]
  apply Finset.expect_congr rfl
  intro b _
  congr 1
  abel

noncomputable def smoothedDifferenceEventProbability
    (A₁ A₂ K R : Finset (ZMod N)) : ℝ :=
  𝔼 t ∈ R, differenceEventProbability A₁ A₂ K t

theorem smoothedDifferenceEventProbability_eq_average
    (A₁ A₂ K R : Finset (ZMod N)) :
    smoothedDifferenceEventProbability A₁ A₂ K R =
      𝔼 a ∈ A₁, 𝔼 b ∈ A₂, 𝔼 t ∈ R, realSetIndicator K (a - b + t) := by
  unfold smoothedDifferenceEventProbability differenceEventProbability
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro a _
  rw [Finset.expect_comm]

theorem smoothedDifferenceEventProbability_sub_le
    (A₁ A₂ K : Finset (ZMod N)) {R : Finset (ZMod N)} (hR : R.Nonempty) {epsilon : ℝ}
    (hshift : ∀ t ∈ R,
      |differenceEventProbability A₁ A₂ K t - differenceEventProbability A₁ A₂ K 0| ≤ epsilon) :
    |smoothedDifferenceEventProbability A₁ A₂ K R - differenceEventProbability A₁ A₂ K 0| ≤
      epsilon := by
  have heq : smoothedDifferenceEventProbability A₁ A₂ K R - differenceEventProbability A₁ A₂ K 0 =
      𝔼 t ∈ R, (differenceEventProbability A₁ A₂ K t - differenceEventProbability A₁ A₂ K 0) := by
    rw [Finset.expect_sub_distrib, Finset.expect_const hR]
    rfl
  rw [heq]
  have hnorm := RCLike.norm_expect_le (K := ℝ)
    (f := fun t => differenceEventProbability A₁ A₂ K t - differenceEventProbability A₁ A₂ K 0)
    (s := R)
  calc
    _ ≤ 𝔼 t ∈ R, |differenceEventProbability A₁ A₂ K t - differenceEventProbability A₁ A₂ K 0| := by
      simpa only [Real.norm_eq_abs] using hnorm
    _ ≤ 𝔼 _t ∈ R, epsilon := Finset.expect_le_expect hshift
    _ = epsilon := Finset.expect_const hR epsilon

theorem differenceEventProbability_smoothing_of_triple_shifts
    (A₁ A₂ K : Finset (ZMod N)) {R : Finset (ZMod N)} (hR : R.Nonempty) {epsilon : ℝ}
    (hshift : ∀ t ∈ R, ∀ x,
      |setAverageTranslate (-A₁) (setAverageTranslate A₂ (realSetIndicator K)) (x + t) -
        setAverageTranslate (-A₁) (setAverageTranslate A₂ (realSetIndicator K)) x| ≤ epsilon) :
    |smoothedDifferenceEventProbability A₁ A₂ K R - differenceEventProbability A₁ A₂ K 0| ≤
      epsilon := by
  apply smoothedDifferenceEventProbability_sub_le A₁ A₂ K hR
  intro t ht
  simpa only [differenceEventProbability_eq_triple, zero_add] using hshift t ht 0

end Erdos3.CyclicCrootSisask

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BCHPairCoordinateMetric
noncomputable section
namespace OAI

section

namespace Erdos3

open Module MvPolynomial

variable {ι L : Type*} [Fintype ι]
  [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
  (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) {H s : ℕ}
  (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
  (hc : ∀ i j k, RationalHeightLE (c i j k) H)

include hstructure hc

theorem lieBCH_pair_coordinates_bound (x₁ y₁ x₂ y₂ : L) {B δ : ℝ}
    (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hx₁ : ∀ i, |e.repr x₁ i| ≤ B) (hy₁ : ∀ i, |e.repr y₁ i| ≤ B)
    (hx₂ : ∀ i, |e.repr x₂ i| ≤ B) (hy₂ : ∀ i, |e.repr y₂ i| ≤ B)
    (hxx : ∀ i, |e.repr x₁ i - e.repr x₂ i| ≤ δ)
    (hyy : ∀ i, |e.repr y₁ i - e.repr y₂ i| ≤ δ) (k : ι) :
    |e.repr (lieBCH s x₁ y₁) k - e.repr (lieBCH s x₂ y₂) k| ≤
      bchBoxCoordinateBound s (Fintype.card ι) H B * δ := by
  classical
  let P := bchCoordinatePolynomial c s k
  let v : Fin 2 × ι → ℝ := fun z => e.repr (![x₁, y₁] z.1) z.2
  let w : Fin 2 × ι → ℝ := fun z => e.repr (![x₂, y₂] z.1) z.2
  have hdegree : P.totalDegree ≤ s := bchCoordinatePolynomial_totalDegree c s k
  have hv (z : Fin 2 × ι) : |v z| ≤ B := by
    rcases z with ⟨j, i⟩
    fin_cases j
    · exact hx₁ i
    · exact hy₁ i
  have hw (z : Fin 2 × ι) : |w z| ≤ B := by
    rcases z with ⟨j, i⟩
    fin_cases j
    · exact hx₂ i
    · exact hy₂ i
  have hvw (z : Fin 2 × ι) : |v z - w z| ≤ δ := by
    rcases z with ⟨j, i⟩
    fin_cases j
    · exact hxx i
    · exact hyy i
  have hcoeff (m) : |((P.coeff m : ℚ) : ℝ)| ≤ bchCoordinateHeight s (Fintype.card ι) H :=
    (bchCoordinatePolynomial_height c hc s k m).abs_real_le
  have h := abs_aeval_sub_aeval_box_bound P v w (Nat.cast_nonneg _) hB hδ hcoeff hv hw hvw hdegree
  have hevalv : aeval v P = e.repr (lieBCH s x₁ y₁) k :=
    bchCoordinatePolynomial_eval_over e c hstructure s x₁ y₁ k
  have hevalw : aeval w P = e.repr (lieBCH s x₂ y₂) k :=
    bchCoordinatePolynomial_eval_over e c hstructure s x₂ y₂ k
  rw [hevalv, hevalw] at h
  have hcard := polynomial_support_card_le P hdegree
  apply h.trans
  dsimp only [bchBoxCoordinateBound]
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  gcongr
  exact_mod_cast hcard

theorem lieBCH_pair_coordinate_dist_le (x₁ y₁ x₂ y₂ : L) {B δ : ℝ}
    (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hx₁ : ‖e.equivFun x₁‖ ≤ B) (hy₁ : ‖e.equivFun y₁‖ ≤ B)
    (hx₂ : ‖e.equivFun x₂‖ ≤ B) (hy₂ : ‖e.equivFun y₂‖ ≤ B)
    (hxx : dist (e.equivFun x₁) (e.equivFun x₂) ≤ δ)
    (hyy : dist (e.equivFun y₁) (e.equivFun y₂) ≤ δ) :
    dist (e.equivFun (lieBCH s x₁ y₁)) (e.equivFun (lieBCH s x₂ y₂)) ≤
      bchBoxCoordinateBound s (Fintype.card ι) H B * δ := by
  apply (dist_pi_le_iff (mul_nonneg (bchBoxCoordinateBound_nonneg s _ H (by linarith)) hδ)).mpr
  intro i
  have hcoord (x : L) (hx : ‖e.equivFun x‖ ≤ B) (j : ι) : |e.repr x j| ≤ B := by
    calc
      _ ≤ ‖e.equivFun x‖ := by
        simpa only [Real.norm_eq_abs, Basis.equivFun_apply] using norm_le_pi_norm (e.equivFun x) j
      _ ≤ B := hx
  have hdiff (x y : L) (hxy : dist (e.equivFun x) (e.equivFun y) ≤ δ) (j : ι) :
      |e.repr x j - e.repr y j| ≤ δ := by
    calc
      _ ≤ dist (e.equivFun x) (e.equivFun y) := by
        simpa only [Real.dist_eq, Basis.equivFun_apply] using dist_le_pi_dist (e.equivFun x) (e.equivFun y) j
      _ ≤ δ := hxy
  exact lieBCH_pair_coordinates_bound e c hstructure hc x₁ y₁ x₂ y₂ hB hδ
    (hcoord _ hx₁) (hcoord _ hy₁) (hcoord _ hx₂) (hcoord _ hy₂) (hdiff _ _ hxx) (hdiff _ _ hyy) i

theorem lieBCH_coordinate_norm_le
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (x y : L) {B : ℝ} (hB : 1 ≤ B)
    (hx : ‖e.equivFun x‖ ≤ B) (hy : ‖e.equivFun y‖ ≤ B) :
    ‖e.equivFun (lieBCH s x y)‖ ≤ bchBoxCoordinateBound s (Fintype.card ι) H B * B := by
  have hB₀ : 0 ≤ B := by linarith
  simpa only [lieBCH_zero_left hnil, map_zero, norm_zero, dist_zero_right] using
    lieBCH_pair_coordinate_dist_le (s := s) e c hstructure hc x y 0 0 hB hB₀
      hx hy (by simpa using hB₀) (by simpa using hB₀)
      (by simpa using hx) (by simpa using hy)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.DifferenceEventSupport
noncomputable section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

open scoped BigOperators Pointwise

variable {N : ℕ}

theorem differenceEventProbability_self_zero (A : Finset (ZMod N)) (hA : A.Nonempty) :
    differenceEventProbability A A (A - A) 0 = 1 := by
  unfold differenceEventProbability
  have hone : ∀ a ∈ A, ∀ b ∈ A, realSetIndicator (A - A) (a - b + 0) = 1 := by
    intro a ha b hb
    simp only [add_zero, realSetIndicator, ite_eq_left (Finset.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩)]
  calc
    (𝔼 a ∈ A, 𝔼 b ∈ A, realSetIndicator (A - A) (a - b + 0)) =
        𝔼 _a ∈ A, 𝔼 _b ∈ A, (1 : ℝ) := by
      apply Finset.expect_congr rfl
      intro a ha
      apply Finset.expect_congr rfl
      intro b hb
      exact hone a ha b hb
    _ = 1 := by rw [Finset.expect_const hA, Finset.expect_const hA]

theorem exists_difference_event_of_probability_pos
    (A₁ A₂ K : Finset (ZMod N)) (t : ZMod N)
    (h : 0 < differenceEventProbability A₁ A₂ K t) :
    ∃ a ∈ A₁, ∃ b ∈ A₂, a - b + t ∈ K := by
  classical
  by_contra hnone
  push Not at hnone
  have hz : differenceEventProbability A₁ A₂ K t = 0 := by
    unfold differenceEventProbability
    calc
      (𝔼 a ∈ A₁, 𝔼 b ∈ A₂, realSetIndicator K (a - b + t)) =
          𝔼 _a ∈ A₁, 𝔼 _b ∈ A₂, (0 : ℝ) := by
        apply Finset.expect_congr rfl
        intro a ha
        apply Finset.expect_congr rfl
        intro b hb
        simp only [realSetIndicator, ite_eq_right (hnone a ha b hb)]
      _ = 0 := by simp
  linarith

theorem mem_fourfold_difference_of_probability_pos (A : Finset (ZMod N)) (t : ZMod N)
    (h : 0 < differenceEventProbability A A (A - A) t) : t ∈ 2 • A - 2 • A := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_difference_event_of_probability_pos A A (A - A) t h
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.mem_sub.mp hab
  have htwo : 2 • A = A + A := two_nsmul A
  rw [htwo]
  apply Finset.mem_sub.mpr
  refine ⟨c + b, Finset.mem_add.mpr ⟨c, hc, b, hb, rfl⟩,
    d + a, Finset.mem_add.mpr ⟨d, hd, a, ha, rfl⟩, ?_⟩
  calc
    (c + b) - (d + a) = (c - d) - (a - b) := by abel
    _ = (a - b + t) - (a - b) := by rw [hcd]
    _ = t := by abel

end Erdos3.CyclicCrootSisask

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LocalizedSiftingAlmostPeriods
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

noncomputable def goodDifferenceSet (S T : Finset G) (f : G → ℝ) (threshold : ℝ) : Finset G :=
  (S - T).filter (fun x => threshold ≤ f x)

theorem goodDifferenceSet_subset (S T : Finset G) (f : G → ℝ) (threshold : ℝ) :
    goodDifferenceSet S T f threshold ⊆ S - T := Finset.filter_subset _ _

theorem le_of_mem_goodDifferenceSet {S T : Finset G} {f : G → ℝ} {threshold : ℝ} {x : G}
    (hx : x ∈ goodDifferenceSet S T f threshold) : threshold ≤ f x :=
  (Finset.mem_filter.mp hx).2

theorem le_threshold_of_not_mem_goodDifferenceSet
    {S T : Finset G} {f : G → ℝ} {threshold : ℝ} {a b : G}
    (ha : a ∈ S) (hb : b ∈ T) (hnot : a - b ∉ goodDifferenceSet S T f threshold) :
    f (a - b) ≤ threshold := by
  have hmem : a - b ∈ S - T := Finset.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩
  have h : ¬ threshold ≤ f (a - b) := by
    intro hle
    exact hnot (Finset.mem_filter.mpr ⟨hmem, hle⟩)
  exact (lt_of_not_ge h).le

end Erdos3

end

section

namespace Erdos3.CyclicCrootSisask

theorem sqrt_le_exp_of_le_exp_two_mul {beta p : ℝ} (hbeta : beta ≤ Real.exp (2 * p)) :
    Real.sqrt beta ≤ Real.exp p := by
  apply (Real.sqrt_le_left (Real.exp_pos p).le).mpr
  simpa only [two_mul, Real.exp_add, pow_two] using hbeta

theorem old_frequency_scale_le_regularity {epsilon p d : ℝ}
    (hepsilon : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1) (hp : 0 ≤ p) (hd : 0 < d) :
    epsilon * Real.exp (-p) / (6400 * d) ≤ 1 / (200 * d) := by
  have he : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hprod : epsilon * Real.exp (-p) ≤ 1 :=
    (mul_le_mul_of_nonneg_left he hepsilon).trans (by simpa using hepsilon1)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem chosen_scales_error_le
    {epsilon p d D dim beta : ℝ} (hepsilon : 0 < epsilon) (hd : 0 < d)
    (hD : 0 ≤ D) (hdim0 : 0 ≤ dim) (hdim : dim ≤ D)
    (hbeta : beta ≤ Real.exp (2 * p)) :
    2 * (epsilon / 8) +
      (dim * (epsilon * Real.exp (-p) / (8 * (D + 1))) +
        800 * d * (epsilon * Real.exp (-p) / (6400 * d)) +
        2 * (1 / 2 : ℝ) ^ spectralIterations epsilon p) * Real.sqrt beta ≤ epsilon := by
  have hcancel : Real.exp (-p) * Real.exp p = 1 := by
    rw [← Real.exp_add]
    simp
  have hDpos : 0 < D + 1 := by linarith
  have hnew : dim * (epsilon * Real.exp (-p) / (8 * (D + 1))) * Real.exp p ≤ epsilon / 8 := by
    calc
      _ ≤ (D + 1) * (epsilon * Real.exp (-p) / (8 * (D + 1))) * Real.exp p := by
        gcongr
        linarith
      _ = epsilon / 8 := by
        field_simp
        nlinarith [hcancel]
  have hold : 800 * d * (epsilon * Real.exp (-p) / (6400 * d)) * Real.exp p = epsilon / 8 := by
    field_simp
    nlinarith [hcancel]
  have htail : 2 * (1 / 2 : ℝ) ^ spectralIterations epsilon p * Real.exp p ≤ epsilon / 8 := by
    have h := half_pow_spectralIterations_mul_exp_le (p := p) hepsilon
    linarith
  have hsqrt := sqrt_le_exp_of_le_exp_two_mul hbeta
  have hfactor : 0 ≤ dim * (epsilon * Real.exp (-p) / (8 * (D + 1))) +
      800 * d * (epsilon * Real.exp (-p) / (6400 * d)) +
      2 * (1 / 2 : ℝ) ^ spectralIterations epsilon p := by positivity
  have hbound := mul_le_mul_of_nonneg_left hsqrt hfactor
  nlinarith

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.CyclicCrootSisask

open RelativeChangSanders
open scoped NNReal Pointwise

variable {N : ℕ} [NeZero N]

theorem exists_quartic_local_almostPeriods
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hBreg : B.IsRankRegular)
    {A L : Finset (ZMod N)} (hA : A.Nonempty) (hL : L.Nonempty) (M : Finset (ZMod N))
    {epsilon p : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hp : 0 ≤ p)
    (hratio : (M.card : ℝ) / L.card ≤ Real.exp (2 * p))
    (hdoubling : ((A + B.carrier).card : ℝ) ≤ (2 * Real.exp p) * A.card) :
    let D := rankQuarticFactor epsilon * (p + 1) ^ 4
    let d := max B.rank 1
    let a : ℝ≥0 := (100 * ((2 * d : ℕ) : ℝ≥0) * ((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ≥0))⁻¹
    let sigma := epsilon * Real.exp (-p) / (6400 * (d : ℝ))
    let r := epsilon * Real.exp (-p) / (8 * (D + 1))
    let u := setAverageTranslate L (setAverageTranslate A (realSetIndicator M))
    ∃ R : CyclicBohr.Set N, R.IsRankRegular ∧ (R.rank : ℝ) ≤ B.rank + D ∧
      min (sigma * ((a : ℝ) * B.radius / 2)) r / 2 ≤ R.radius ∧
      R.radius ≤ r ∧
      R.carrier ⊆ B.carrier ∧ ∀ t ∈ R.carrier, ∀ x, |u (x + t) - u x| ≤ epsilon := by
  intro D d a sigma r u
  have hD : 0 ≤ D := by
    dsimp [D]
    exact mul_nonneg (rankQuarticFactor_pos epsilon).le (pow_nonneg (by positivity) _)
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by simp [d])
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  let sigmaN : ℝ≥0 := ⟨sigma, hsigma.le⟩
  let rN : ℝ≥0 := ⟨r, hr.le⟩
  have hsigreg : sigmaN ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0) := by
    have h := old_frequency_scale_le_regularity hepsilon.le hepsilon1 hp hd
    change sigma ≤ ((1 : ℝ) / (100 * ((2 * max B.rank 1 : ℕ) : ℝ)))
    dsimp [sigma, d] at h ⊢
    push_cast at h ⊢
    convert h using 1
    ring
  let q := spectralIterations epsilon p
  let k := crootSisaskSampleSize (convolutionMomentOrder M L) (((epsilon / 8) / q) / Real.exp 1)
  obtain ⟨T, R, hT, hTB, hcount, hRreg, hRrank, hRwidth, hRupper, hRB, hshift⟩ :=
    exists_local_bohr_triple_almostPeriods_relative B hBpos hBreg hA B.carrier_nonempty hL
      (fun _ h => h) M q (spectralIterations_pos epsilon p)
      (by positivity : 0 < epsilon / 8) sigmaN rN hsigma hr hsigreg
  have hcount' : (B.carrier.card : ℝ) / (2 * (2 * Real.exp p) ^ k) ≤ T.card :=
    samplingDensity_le_of_smallDoubling hA B.carrier_nonempty k (by positivity) hdoubling hcount
  have hk : (k : ℝ) ≤ samplingCubicFactor epsilon * (p + 1) ^ 3 :=
    local_sample_size_le_cubic M L hepsilon hepsilon1 hp hratio
  have hdim : localChangDimension B T (1 / 2) ≤ D :=
    local_dimension_le_quartic_of_cubic_sampling B hT hp (samplingCubicFactor_pos epsilon).le k hk hcount'
  have hdim0 : 0 ≤ localChangDimension B T (1 / 2) := by
    have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
    have hcard : (T.card : ℝ) ≤ B.carrier.card := by exact_mod_cast Finset.card_le_card hTB
    have hratio1 : 1 ≤ 2 * (B.carrier.card : ℝ) / T.card := by
      rw [le_div_iff₀ hTpos]
      linarith
    have hlog := Real.log_nonneg hratio1
    unfold localChangDimension
    positivity
  have ha : a ≤ localChangBaseScale B T (1 / 2) :=
    localChangBaseScale_ge_of_dimension_le B T (1 / 2) D hdim
  refine ⟨R, hRreg, hRrank.trans (add_le_add le_rfl hdim), ?_, hRupper, hRB, ?_⟩
  · apply le_trans _ hRwidth
    change min (sigma * ((a : ℝ) * B.radius / 2)) r / 2 ≤
      min (sigma * ((localChangBaseScale B T (1 / 2) : ℝ) * B.radius / 2)) r / 2
    gcongr
  · intro t ht x
    apply (hshift t ht x).trans
    exact chosen_scales_error_le hepsilon hd hD hdim0 hdim hratio

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators
open CyclicCrootSisask

variable {N : ℕ} [NeZero N]

theorem smoothed_correlation_ge_of_good_probability
    (L A B K R : Finset (ZMod N)) (f : ZMod N → ℝ)
    (hf : ∀ x, 0 ≤ f x) {threshold : ℝ}
    (hK : ∀ x ∈ K, threshold ≤ correlation L f f x) :
    threshold * smoothedDifferenceEventProbability A B K R ≤
      𝔼 a ∈ A, 𝔼 b ∈ B, 𝔼 t ∈ R, correlation L f f (a - b + t) := by
  rw [smoothedDifferenceEventProbability_eq_average]
  simp only [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro a _
  apply Finset.expect_le_expect
  intro b _
  apply Finset.expect_le_expect
  intro t _
  by_cases h : a - b + t ∈ K
  · simpa only [realSetIndicator, h, ite_true, mul_one] using hK _ h
  · simpa only [realSetIndicator, h, ite_false, mul_zero] using correlation_nonneg L f f hf hf _

end Erdos3.LocalConvolution

end

section

namespace Erdos3.CyclicCrootSisask

open scoped NNReal Pointwise

noncomputable def almostPeriodicityWidthConstant (epsilon : ℝ) : ℝ :=
  10240000000 * (rankQuarticFactor epsilon + 1) / epsilon + 8

theorem almostPeriodicityWidthConstant_pos {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < almostPeriodicityWidthConstant epsilon := by
  have hC := rankQuarticFactor_pos epsilon
  unfold almostPeriodicityWidthConstant
  positivity

theorem rankQuarticFactor_le_widthConstant {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    rankQuarticFactor epsilon ≤ almostPeriodicityWidthConstant epsilon := by
  have hC := rankQuarticFactor_pos epsilon
  have hprod := mul_le_mul_of_nonneg_left hepsilon1 hC.le
  have hquot : rankQuarticFactor epsilon ≤
      10240000000 * (rankQuarticFactor epsilon + 1) / epsilon := by
    rw [le_div_iff₀ hepsilon]
    nlinarith
  unfold almostPeriodicityWidthConstant
  linarith

variable {N : ℕ} [NeZero N]

theorem exists_difference_event_almostPeriods_with_width
    (S B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hBwidth : B.radius ≤ 1)
    (hBreg : B.IsRankRegular) (hBrank : 1 ≤ B.rank)
    (A₁ A₂ K : Finset (ZMod N)) (z : ZMod N)
    {epsilon p : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hp : 1 ≤ p)
    (hA₂B : ∀ a ∈ A₂, a - z ∈ B.carrier)
    (hdensity₁ : Real.exp (-p) * S.carrier.card ≤ A₁.card)
    (hdensity₂ : Real.exp (-p) * B.carrier.card ≤ A₂.card)
    (hK : K.card ≤ 2 * S.carrier.card) :
    ∃ R : CyclicBohr.Set N, R.IsRankRegular ∧ 0 < R.radius ∧ R.radius ≤ 1 ∧
      R.carrier ⊆ B.carrier ∧
      (R.rank : ℝ) ≤ B.rank + almostPeriodicityWidthConstant epsilon * (1 + p) ^ 4 ∧
      B.radius * Real.exp (-(almostPeriodicityWidthConstant epsilon *
        (1 + p + Real.log (2 + B.rank)))) ≤ R.radius ∧
      |smoothedDifferenceEventProbability A₁ A₂ K R.carrier - differenceEventProbability A₁ A₂ K 0| ≤
        epsilon := by
  have hp0 : 0 ≤ p := by linarith
  have hA₁pos : (0 : ℝ) < A₁.card :=
    (mul_pos (Real.exp_pos _) (by exact_mod_cast S.card_pos)).trans_le hdensity₁
  have hA₂pos : (0 : ℝ) < A₂.card :=
    (mul_pos (Real.exp_pos _) (by exact_mod_cast B.card_pos)).trans_le hdensity₂
  have hA₁ : A₁.Nonempty := Finset.card_pos.mp (by exact_mod_cast hA₁pos)
  have hA₂ : A₂.Nonempty := Finset.card_pos.mp (by exact_mod_cast hA₂pos)
  have hSsize : (S.carrier.card : ℝ) ≤ Real.exp p * A₁.card := by
    calc
      (S.carrier.card : ℝ) = Real.exp p * (Real.exp (-p) * S.carrier.card) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      _ ≤ Real.exp p * A₁.card :=
        mul_le_mul_of_nonneg_left hdensity₁ (Real.exp_pos p).le
  have htwo : 2 ≤ Real.exp p := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hp)
  have hratio : (K.card : ℝ) / (-A₁).card ≤ Real.exp (2 * p) := by
    rw [Finset.card_neg, div_le_iff₀ hA₁pos]
    calc
      (K.card : ℝ) ≤ 2 * S.carrier.card := by exact_mod_cast hK
      _ ≤ 2 * (Real.exp p * A₁.card) := mul_le_mul_of_nonneg_left hSsize (by norm_num)
      _ ≤ Real.exp p * (Real.exp p * A₁.card) :=
        mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = Real.exp (2 * p) * A₁.card := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 1
        ring_nf
  obtain ⟨B₀, hfreq, hB₀reg, hB₀lo, hB₀hi, hB₀B, hsumset⟩ :=
    B.exists_initial_regular_sampling_bohr hBpos hBreg
  have hB₀rank : B₀.rank = B.rank := congrArg Finset.card hfreq
  have hd : (0 : ℝ) < B.rank := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hBrank)
  have hd1 : (1 : ℝ) ≤ B.rank := by exact_mod_cast hBrank
  have hscale : (B.initialSamplingScale : ℝ) = 1 / (200 * (B.rank : ℝ)) := by
    norm_num [CyclicBohr.Set.initialSamplingScale, max_eq_left hBrank]
    ring
  have hB₀lower : B.radius / (400 * (B.rank : ℝ)) ≤ B₀.radius := by
    rw [hscale] at hB₀lo
    convert hB₀lo using 1
    ring
  have hB₀pos : 0 < B₀.radius := lt_of_lt_of_le (by positivity) hB₀lower
  have hdoubling : ((A₂ + B₀.carrier).card : ℝ) ≤ (2 * Real.exp p) * A₂.card :=
    B.sumset_le_exp_of_relative_density (hsumset A₂ z hA₂B) hdensity₂
  obtain ⟨R, hRreg, hRrank, hRwidth, hRupper, hRB₀, hshift⟩ :=
    exists_quartic_local_almostPeriods B₀ hB₀pos hB₀reg hA₂ hA₁.neg K
      hepsilon hepsilon1 hp0 hratio hdoubling
  let C := rankQuarticFactor epsilon
  let D := C * (p + 1) ^ 4
  have hC : 0 < C := rankQuarticFactor_pos epsilon
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hdmax : max B₀.rank 1 = B.rank := by rw [hB₀rank, max_eq_left hBrank]
  let a : ℝ≥0 :=
    (100 * ((2 * max B₀.rank 1 : ℕ) : ℝ≥0) * ((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ≥0))⁻¹
  have ha : 1 / (1000 * (B.rank : ℝ) * (D + 1)) ≤ (a : ℝ) := by
    simpa [a, hdmax] using BohrWidthBudget.selector_scale_lower_bound hd hD
  have hRrational : epsilon * Real.exp (-p) * B.radius /
      (10240000000 * (B.rank : ℝ) ^ 3 * (D + 1)) ≤ R.radius := by
    have h := BohrWidthBudget.rational_width_lower_bound
      (u := epsilon * Real.exp (-p)) (by positivity) hd1 hD hBpos hBwidth hB₀lower ha
    apply h.trans
    simpa only [a, D, C, hdmax] using hRwidth
  have hRexp : B.radius * Real.exp (-(almostPeriodicityWidthConstant epsilon *
      (1 + p + Real.log (2 + B.rank)))) ≤ R.radius := by
    have h := BohrWidthBudget.rational_width_ge_exponential hepsilon hC.le hp0 hd1 B.radius_nonneg
    apply le_trans _ hRrational
    simpa only [almostPeriodicityWidthConstant, C, D] using h
  have hRpos : 0 < R.radius :=
    (mul_pos hBpos (Real.exp_pos _)).trans_le hRexp
  have hRone : R.radius ≤ 1 := by
    apply hRupper.trans
    have he : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hnum : epsilon * Real.exp (-p) ≤ 1 :=
      (mul_le_mul_of_nonneg_left he hepsilon.le).trans (by simpa using hepsilon1)
    apply (div_le_one (by positivity : 0 < 8 * (D + 1))).mpr
    nlinarith
  have hRrank' : (R.rank : ℝ) ≤ B.rank + almostPeriodicityWidthConstant epsilon * (1 + p) ^ 4 := by
    have hconst := rankQuarticFactor_le_widthConstant hepsilon hepsilon1
    rw [hB₀rank] at hRrank
    apply hRrank.trans
    rw [add_comm 1 p]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hconst (by positivity))
  refine ⟨R, hRreg, hRpos, hRone, hRB₀.trans hB₀B, hRrank', hRexp, ?_⟩
  exact differenceEventProbability_smoothing_of_triple_shifts A₁ A₂ K R.carrier_nonempty hshift

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.CyclicCrootSisask

open scoped Pointwise NNReal

noncomputable def quarticBogolyubovConstant : ℝ :=
  3 * almostPeriodicityWidthConstant (1 / 2)

theorem quarticBogolyubovConstant_pos : 0 < quarticBogolyubovConstant := by
  exact mul_pos (by norm_num) (almostPeriodicityWidthConstant_pos (by norm_num))

theorem exists_quartic_bogolyubov {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) {p : ℝ} (hp : 0 ≤ p)
    (hdensity : Real.exp (-p) * N ≤ (A.card : ℝ)) :
    ∃ R : CyclicBohr.Set N, R.IsRankRegular ∧ 0 < R.radius ∧ R.radius ≤ 1 ∧
      (R.rank : ℝ) ≤ 1 + quarticBogolyubovConstant * (p + 1) ^ 4 ∧
      Real.exp (-(quarticBogolyubovConstant * (p + 1))) ≤ R.radius ∧
      R.carrier ⊆ 2 • A - 2 • A := by
  have hApos : (0 : ℝ) < A.card :=
    (mul_pos (Real.exp_pos _) (by exact_mod_cast NeZero.pos N)).trans_le hdensity
  have hA : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hApos)
  have hNle : (N : ℝ) ≤ Real.exp p * A.card := by
    calc
      (N : ℝ) = Real.exp p * (Real.exp (-p) * N) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      _ ≤ Real.exp p * A.card := mul_le_mul_of_nonneg_left hdensity (Real.exp_pos p).le
  have hratio : ((A - A).card : ℝ) / (-A).card ≤ Real.exp (2 * p) := by
    rw [Finset.card_neg, div_le_iff₀ hApos]
    calc
      ((A - A).card : ℝ) ≤ N := by
        exact_mod_cast (show (A - A).card ≤ N by
          simpa only [ZMod.card] using Finset.card_le_univ (A - A))
      _ ≤ Real.exp p * A.card := hNle
      _ ≤ Real.exp (2 * p) * A.card :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hApos.le
  have hdoubling : ((A + (CyclicBohr.Set.whole : CyclicBohr.Set N).carrier).card : ℝ) ≤
      (2 * Real.exp p) * A.card := by
    calc
      ((A + (CyclicBohr.Set.whole : CyclicBohr.Set N).carrier).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show (A + (CyclicBohr.Set.whole : CyclicBohr.Set N).carrier).card ≤ N by
          simpa only [ZMod.card] using Finset.card_le_univ
            (A + (CyclicBohr.Set.whole : CyclicBohr.Set N).carrier))
      _ ≤ Real.exp p * A.card := hNle
      _ ≤ (2 * Real.exp p) * A.card := by nlinarith [Real.exp_pos p]
  obtain ⟨R, hRreg, hRrank, hRwidth, hRupper, _, hshift⟩ :=
    exists_quartic_local_almostPeriods CyclicBohr.Set.whole (by norm_num)
      CyclicBohr.Set.isRankRegular_whole hA hA.neg (A - A)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hp hratio hdoubling
  let C₀ := rankQuarticFactor (1 / 2)
  let D := C₀ * (p + 1) ^ 4
  let a : ℝ≥0 := (100 * 2 * ((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ≥0))⁻¹
  have hC₀ : 0 < C₀ := rankQuarticFactor_pos _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  simp only [CyclicBohr.Set.rank_whole, CyclicBohr.Set.radius_whole, max_self,
    Nat.cast_one, Nat.cast_ofNat, mul_one] at hRrank hRwidth hRupper
  change (R.rank : ℝ) ≤ 1 + D at hRrank
  change min (((1 / 2 : ℝ) * Real.exp (-p) / 6400) * ((a : ℝ) / 2))
      (((1 / 2 : ℝ) * Real.exp (-p)) / (8 * (D + 1))) / 2 ≤ R.radius at hRwidth
  change R.radius ≤ ((1 / 2 : ℝ) * Real.exp (-p)) / (8 * (D + 1)) at hRupper
  have ha : 1 / (1000 * (1 : ℝ) * (D + 1)) ≤ (a : ℝ) := by
    simpa only [a, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_ofNat, mul_one] using BohrWidthBudget.selector_scale_lower_bound
        (d := 1) (by norm_num) hD
  have hRrat : ((1 / 2 : ℝ) * Real.exp (-p)) /
      (10240000000 * (D + 1)) ≤ R.radius := by
    have h := BohrWidthBudget.rational_width_lower_bound
      (u := (1 / 2 : ℝ) * Real.exp (-p)) (d := 1) (D := D) (w := 1) (v := 1)
      (by positivity) (by norm_num) hD (by norm_num) (by norm_num) (by norm_num) ha
    apply le_trans _ hRwidth
    simpa only [one_pow, mul_one] using h
  have hC : 0 < almostPeriodicityWidthConstant (1 / 2) :=
    almostPeriodicityWidthConstant_pos (by norm_num)
  have hRexp : Real.exp (-(almostPeriodicityWidthConstant (1 / 2) *
      (1 + p + Real.log 3))) ≤ R.radius := by
    have h := BohrWidthBudget.rational_width_ge_exponential
      (epsilon := 1 / 2) (C := C₀) (p := p) (d := 1) (w := 1)
      (by norm_num) hC₀.le hp (by norm_num) (by norm_num)
    apply le_trans _ hRrat
    simpa only [almostPeriodicityWidthConstant, D, C₀, one_pow, mul_one, one_mul,
      show (2 : ℝ) + 1 = 3 by norm_num] using h
  have hlog : Real.log 3 ≤ (2 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at h ⊢
    exact h
  have hbudget : almostPeriodicityWidthConstant (1 / 2) * (1 + p + Real.log 3) ≤
      quarticBogolyubovConstant * (p + 1) := by
    have h := mul_le_mul_of_nonneg_left hlog hC.le
    unfold quarticBogolyubovConstant
    nlinarith [mul_nonneg hC.le hp]
  have hwidth : Real.exp (-(quarticBogolyubovConstant * (p + 1))) ≤ R.radius :=
    (Real.exp_le_exp.mpr (neg_le_neg hbudget)).trans hRexp
  refine ⟨R, hRreg, (Real.exp_pos _).trans_le hwidth, ?_, ?_, hwidth, ?_⟩
  · apply hRupper.trans
    apply (div_le_one (by positivity)).mpr
    have h := Real.exp_le_one_iff.mpr (by linarith : -p ≤ 0)
    nlinarith
  · have hC₀C := rankQuarticFactor_le_widthConstant
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hCC : C₀ ≤ quarticBogolyubovConstant := by
      dsimp [C₀, quarticBogolyubovConstant]
      linarith
    have hh : C₀ * (p + 1) ^ 4 ≤ quarticBogolyubovConstant * (p + 1) ^ 4 :=
      mul_le_mul_of_nonneg_right hCC (by positivity)
    exact hRrank.trans (add_le_add le_rfl hh)
  · intro t ht
    have hprob : |differenceEventProbability A A (A - A) t - 1| ≤ (1 / 2 : ℝ) := by
      simpa only [← differenceEventProbability_eq_triple, zero_add,
        differenceEventProbability_self_zero A hA] using hshift t ht 0
    apply mem_fourfold_difference_of_probability_pos A t
    have h := (abs_le.mp hprob).1
    linarith

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal
open CyclicCrootSisask

variable {N : ℕ} [NeZero N]

theorem exists_sifted_almostPeriods
    (L S B₀ : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hBpos : 0 < B₀.radius) (hBwidth : B₀.radius ≤ 1)
    (hBreg : B₀.IsRankRegular) (hBrank : 1 ≤ B₀.rank)
    (T K : Finset (ZMod N)) (hT : T.Nonempty) (z : ZMod N)
    (hTcard : T.card = B₀.carrier.card) (hTB : ∀ b ∈ T, b - z ∈ B₀.carrier)
    {kappa : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hfsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M alpha threshold epsilon eta p C : ℝ}
    (hM : 0 < M) (halpha : 1 ≤ alpha) (hthreshold : 0 ≤ threshold)
    (hepsilon : 0 < epsilon) (heta : 0 < eta) (heta1 : eta ≤ 1)
    (hp : 1 ≤ p) (hC : 0 ≤ C) (hcap : M ≤ Real.exp p)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (q : ℕ) (hq : (q : ℝ) ≤ C * p)
    (hmoment : alpha ^ q ≤ 𝔼 a ∈ S.carrier, 𝔼 b ∈ T, correlation L.carrier f f (a - b) ^ q)
    (hbad : ∀ a ∈ S.carrier, ∀ b ∈ T, a - b ∉ K → correlation L.carrier f f (a - b) ≤ threshold)
    (hseparation : threshold ^ q ≤ epsilon / 2 * alpha ^ q)
    (hK : K.card ≤ 2 * S.carrier.card) :
    let D := (3 * C + 1) * p ^ 2
    ∃ A ⊆ S.carrier, ∃ B ⊆ T, A.Nonempty ∧ B.Nonempty ∧
      Real.exp (-D) * S.carrier.card ≤ A.card ∧
      Real.exp (-D) * B₀.carrier.card ≤ B.card ∧
      ∃ R : CyclicBohr.Set N, R.IsRankRegular ∧ 0 < R.radius ∧ R.radius ≤ 1 ∧
        R.carrier ⊆ B₀.carrier ∧
        (R.rank : ℝ) ≤ B₀.rank + almostPeriodicityWidthConstant eta * (1 + D) ^ 4 ∧
        B₀.radius * Real.exp (-(almostPeriodicityWidthConstant eta *
          (1 + D + Real.log (2 + B₀.rank)))) ≤ R.radius ∧
        1 - epsilon - eta ≤ smoothedDifferenceEventProbability A B K R.carrier := by
  intro D
  obtain ⟨A, hAS, B, hBT, hA, hB, hAdensity, hBdensity, hprob⟩ :=
    exists_dense_sets_of_bohr_correlation_moment L hL S.carrier T K S.carrier_nonempty hT
      hSL hkappa f hfsupport hM (by linarith) hthreshold hepsilon hf q hmoment hbad hseparation
  have hdensity := sifting_density_ge_exp_quadratic hM halpha hp hcap q hq
  have hAd : Real.exp (-D) * S.carrier.card ≤ A.card :=
    (mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg S.carrier.card)).trans hAdensity
  have hBd : Real.exp (-D) * B₀.carrier.card ≤ B.card := by
    rw [← hTcard]
    exact (mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg T.card)).trans hBdensity
  have hD : 1 ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg hC (sq_nonneg p)]
  obtain ⟨R, hRreg, hRpos, hRwidth, hRB, hRrank, hRlower, hRprob⟩ :=
    exists_difference_event_almostPeriods_with_width S B₀ hBpos hBwidth hBreg hBrank
      A B K z heta heta1 hD (fun b hb => hTB b (hBT hb)) hAd hBd hK
  refine ⟨A, hAS, B, hBT, hA, hB, hAd, hBd, R, hRreg, hRpos, hRwidth,
    hRB, hRrank, hRlower, ?_⟩
  have hprob₀ : 1 - epsilon ≤ differenceEventProbability A B K 0 := by
    simpa only [differenceEventProbability, realSetIndicator, add_zero] using hprob
  have hshift := (abs_le.mp hRprob).1
  linarith

end Erdos3.LocalConvolution

end

section

namespace Erdos3.CyclicCrootSisask

open scoped Pointwise

noncomputable def quarticBogolyubovVolumeConstant : ℝ :=
  (quarticBogolyubovConstant + 10) * (quarticBogolyubovConstant + 1)

theorem quarticBogolyubovVolumeConstant_pos : 0 < quarticBogolyubovVolumeConstant := by
  have h := quarticBogolyubovConstant_pos
  unfold quarticBogolyubovVolumeConstant
  positivity

theorem exists_quartic_bogolyubov_with_volume {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) {p : ℝ} (hp : 0 ≤ p)
    (hdensity : Real.exp (-p) * N ≤ (A.card : ℝ)) :
    ∃ R : CyclicBohr.Set N, R.IsRankRegular ∧ 0 < R.radius ∧ R.radius ≤ 1 ∧
      (R.rank : ℝ) ≤ 1 + quarticBogolyubovConstant * (p + 1) ^ 4 ∧
      Real.exp (-(quarticBogolyubovConstant * (p + 1))) ≤ R.radius ∧
      Real.exp (-(quarticBogolyubovVolumeConstant * (p + 1) ^ 5)) * N ≤
        (R.carrier.card : ℝ) ∧ R.carrier ⊆ 2 • A - 2 • A := by
  obtain ⟨R, hreg, hpos, hupper, hrank, hwidth, hsub⟩ := exists_quartic_bogolyubov A hp hdensity
  refine ⟨R, hreg, hpos, hupper, hrank, hwidth, ?_, hsub⟩
  exact R.card_lower_bound_of_quartic_rank quarticBogolyubovConstant_pos.le hp
    hpos hupper hrank hwidth

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.CyclicCrootSisask

open scoped Pointwise

noncomputable def quarticBogolyubovProgressionConstant : ℝ :=
  11 * (quarticBogolyubovConstant + 2) ^ 2

theorem quarticBogolyubovProgressionConstant_pos :
    0 < quarticBogolyubovProgressionConstant := by
  have h := quarticBogolyubovConstant_pos
  unfold quarticBogolyubovProgressionConstant
  positivity

theorem exists_quartic_bogolyubov_progression {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) {p : ℝ} (hp : 0 ≤ p)
    (hdensity : Real.exp (-p) * N ≤ (A.card : ℝ)) :
    ∃ Q : BohrProgression.CyclicCenteredGAP N,
      (Q.rank : ℝ) ≤ 2 + quarticBogolyubovConstant * (p + 1) ^ 4 ∧
      Q.Proper ∧ Q.carrier ⊆ 2 • A - 2 • A ∧
      Real.exp (-(quarticBogolyubovProgressionConstant * (p + 1) ^ 8)) * N ≤
        (Q.carrier.card : ℝ) := by
  obtain ⟨B, _hreg, hB, hB1, hrank, hwidth, hsub⟩ := exists_quartic_bogolyubov A hp hdensity
  obtain ⟨Q, hr, hQ, hQB, hcard⟩ := BohrProgression.exists_proper_progression_of_quartic_bounds
    B quarticBogolyubovConstant_pos.le hp hB hB1 hrank hwidth
  exact ⟨Q, hr, hQ, hQB.trans hsub, hcard⟩

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal
open CyclicCrootSisask

variable {N : ℕ} [NeZero N]

theorem exists_smoothing_of_large_correlation_at_scale
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    {kappa₀ : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa₀).carrier)
    (hkappa₀ : kappa₀ ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M c epsilon eta p H : ℝ}
    (hM : 0 < M) (hc : 0 < c) (hepsilon : 0 < epsilon)
    (heta : 0 < eta) (heta1 : eta ≤ 1) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hcap : M ≤ Real.exp p) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier f f) q)
    (hseparation : (1 + c / 4) ^ q ≤ epsilon / 2 * (1 + c / 2) ^ q)
    (kappa : ℝ≥0) (hkappa0 : 0 < kappa)
    (hscale : kappa ≤ localizedAverageScale S.rank (M ^ (2 * q))
      ((1 + c) ^ q - (1 + c / 2) ^ q)) :
    let D := (3 * H + 1) * p ^ 2
    ∃ C : CyclicBohr.Set N, C.frequencies = S.frequencies ∧ C.IsRankRegular ∧ 0 < C.radius ∧
      (kappa : ℝ) * S.radius / 2 ≤ C.radius ∧ C.radius ≤ kappa * S.radius ∧
      C.carrier ⊆ S.carrier ∧ C.carrier ⊆ (S.ndilate kappa).carrier ∧
      ∃ z ∈ S.carrier, ∃ A ⊆ S.carrier, ∃ B ⊆ C.carrier.image (fun t => z + t),
        A.Nonempty ∧ B.Nonempty ∧
        Real.exp (-D) * S.carrier.card ≤ A.card ∧ Real.exp (-D) * C.carrier.card ≤ B.card ∧
        ∃ R : CyclicBohr.Set N, R.IsRankRegular ∧ 0 < R.radius ∧ R.radius ≤ 1 ∧
          R.carrier ⊆ C.carrier ∧
          (R.rank : ℝ) ≤ C.rank + almostPeriodicityWidthConstant eta * (1 + D) ^ 4 ∧
          C.radius * Real.exp (-(almostPeriodicityWidthConstant eta *
            (1 + D + Real.log (2 + C.rank)))) ≤ R.radius ∧
          (1 + c / 4) * (1 - epsilon - eta) ≤
            𝔼 a ∈ A, 𝔼 b ∈ B, 𝔼 t ∈ R.carrier, correlation L.carrier f f (a - b + t) := by
  intro D
  obtain ⟨C, hfreq, hCreg, hCpos, hlo, hhi, hsub, z, hz, hmoment, hdiff⟩ :=
    exists_localized_correlation_moment_at_scale L.carrier L.carrier_nonempty S hSpos hSreg
      f hsupport hf hc q hq heven hlarge kappa hkappa0 hscale
  let T := C.carrier.image (fun t => z + t)
  let K := goodDifferenceSet S.carrier T (correlation L.carrier f f) (1 + c / 4)
  have hT : T.Nonempty := C.carrier_nonempty.image _
  have hTcard : T.card = C.carrier.card :=
    Finset.card_image_of_injOn (fun _ _ _ _ h => add_left_cancel h)
  have hTB : ∀ b ∈ T, b - z ∈ C.carrier := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    simpa only [add_sub_cancel_left] using ht
  have hKcard : K.card ≤ 2 * S.carrier.card :=
    (Finset.card_le_card (goodDifferenceSet_subset _ _ _ _)).trans hdiff
  have hKbad : ∀ a ∈ S.carrier, ∀ b ∈ T, a - b ∉ K →
      correlation L.carrier f f (a - b) ≤ 1 + c / 4 := by
    intro a ha b hb hnot
    exact le_threshold_of_not_mem_goodDifferenceSet ha hb hnot
  have hgap : 0 < (1 + c) ^ q - (1 + c / 2) ^ q := by
    have h := pow_lt_pow_left₀ (show 1 + c / 2 < 1 + c by linarith)
      (show 0 ≤ 1 + c / 2 by linarith) hq.ne'
    linarith
  have hkappa := hscale.trans (localizedAverageScale_spec S.rank (pow_nonneg hM.le (2 * q)) hgap).2.1
  have hkappa1 : kappa ≤ 1 := by
    apply hkappa.trans
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ 100 * (2 * max S.rank 1) by omega)
  have hkappa1R : (kappa : ℝ) ≤ 1 := by exact_mod_cast hkappa1
  have hCwidth : C.radius ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hkappa1R S.radius_nonneg
    change C.radius ≤ kappa * S.radius at hhi
    nlinarith
  have hCS : C.carrier ⊆ S.carrier := by
    apply hsub.trans
    simpa only [CyclicBohr.Set.ndilate_one] using
      CyclicBohr.Set.carrier_ndilate_mono (B := S) hkappa1
  have hCrank : C.rank = S.rank := congrArg Finset.card hfreq
  obtain ⟨A, hAS, B, hBT, hA, hB, hAd, hBd, R, hRreg, hRpos, hRwidth, hRC,
      hRrank, hRlower, hRprob⟩ :=
    exists_sifted_almostPeriods L S C hL hCpos hCwidth hCreg (by omega)
      T K hT z hTcard hTB hSL hkappa₀ f hsupport hM (by linarith) (by linarith)
      hepsilon heta heta1 hp hH hcap hf q hqp hmoment hKbad hseparation hKcard
  refine ⟨C, hfreq, hCreg, hCpos, hlo, hhi, hCS, hsub, z, hz, A, hAS, B, hBT, hA, hB, hAd, hBd,
    R, hRreg, hRpos, hRwidth, hRC, hRrank, hRlower, ?_⟩
  have hmean := smoothed_correlation_ge_of_good_probability L.carrier A B K R.carrier f
    (fun x => (hf x).1) (fun _ hx => le_of_mem_goodDifferenceSet hx)
  exact (mul_le_mul_of_nonneg_left hRprob (by linarith : 0 ≤ 1 + c / 4)).trans hmean

theorem exists_smoothing_of_large_correlation
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    {kappa₀ : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa₀).carrier)
    (hkappa₀ : kappa₀ ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M c epsilon eta p H : ℝ}
    (hM : 0 < M) (hc : 0 < c) (hepsilon : 0 < epsilon)
    (heta : 0 < eta) (heta1 : eta ≤ 1) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hcap : M ≤ Real.exp p) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier f f) q)
    (hseparation : (1 + c / 4) ^ q ≤ epsilon / 2 * (1 + c / 2) ^ q) :
    let kappa := localizedAverageScale S.rank (M ^ (2 * q)) ((1 + c) ^ q - (1 + c / 2) ^ q)
    let D := (3 * H + 1) * p ^ 2
    ∃ C : CyclicBohr.Set N, C.frequencies = S.frequencies ∧ C.IsRankRegular ∧ 0 < C.radius ∧
      (kappa : ℝ) * S.radius / 2 ≤ C.radius ∧ C.radius ≤ kappa * S.radius ∧
      C.carrier ⊆ S.carrier ∧
      ∃ z ∈ S.carrier, ∃ A ⊆ S.carrier, ∃ B ⊆ C.carrier.image (fun t => z + t),
        A.Nonempty ∧ B.Nonempty ∧
        Real.exp (-D) * S.carrier.card ≤ A.card ∧ Real.exp (-D) * C.carrier.card ≤ B.card ∧
        ∃ R : CyclicBohr.Set N, R.IsRankRegular ∧ 0 < R.radius ∧ R.radius ≤ 1 ∧
          R.carrier ⊆ C.carrier ∧
          (R.rank : ℝ) ≤ C.rank + almostPeriodicityWidthConstant eta * (1 + D) ^ 4 ∧
          C.radius * Real.exp (-(almostPeriodicityWidthConstant eta *
            (1 + D + Real.log (2 + C.rank)))) ≤ R.radius ∧
          (1 + c / 4) * (1 - epsilon - eta) ≤
            𝔼 a ∈ A, 𝔼 b ∈ B, 𝔼 t ∈ R.carrier, correlation L.carrier f f (a - b + t) := by
  intro kappa D
  have hgap : 0 < (1 + c) ^ q - (1 + c / 2) ^ q := by
    have h := pow_lt_pow_left₀ (show 1 + c / 2 < 1 + c by linarith)
      (show 0 ≤ 1 + c / 2 by linarith) hq.ne'
    linarith
  obtain ⟨C, hfreq, hCreg, hCpos, hlo, hhi, hCS, _, hrest⟩ :=
    exists_smoothing_of_large_correlation_at_scale L S hL hSpos hSwidth hSreg hSrank
      hSL hkappa₀ f hsupport hM hc hepsilon heta heta1 hp hH hcap hf q hq heven hqp
      hlarge hseparation kappa
      (localizedAverageScale_spec S.rank (pow_nonneg hM.le _) hgap).1 le_rfl
  exact ⟨C, hfreq, hCreg, hCpos, hlo, hhi, hCS, hrest⟩

end Erdos3.LocalConvolution

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CyclicModelAffineBox
noncomputable section
namespace OAI

section

namespace Erdos3.FreimanModel

open scoped Pointwise
open CyclicCrootSisask

theorem exists_affine_box_of_cyclic_model {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Q : ℕ} [NeZero Q] (A : Finset G) (hA : A.Nonempty) (B : Finset (ZMod Q))
    (hB : B.Nonempty) (f : G → ZMod Q) (hf : IsAddFreimanIso 8 (A : Set _) (B : Set _) f)
    {p : ℝ} (hp : 0 ≤ p) (hdensity : Real.exp (-p) * Q ≤ (B.card : ℝ)) :
    ∃ F ⊆ A, F.Nonempty ∧
      Real.exp (-(quarticBogolyubovProgressionConstant * (p + 1) ^ 8)) * A.card ≤ (F.card : ℝ) ∧
      ∃ (r : ℕ) (R : Fin r → ℕ) (Φ : (Fin r → ℤ) →+ G) (base : G),
        (r : ℝ) ≤ 2 + quarticBogolyubovConstant * (p + 1) ^ 4 ∧
        Set.InjOn Φ {x | ∀ i, |x i| ≤ (R i : ℤ)} ∧
        ∀ a ∈ F, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ a = base + Φ x := by
  classical
  obtain ⟨T, hrank, hT, hTsub, hTsize⟩ := exists_quartic_bogolyubov_progression B hp hdensity
  obtain ⟨L, hmap, hinj, hzero, hadd⟩ := exists_fourfold_lift_of_eight_iso A B hB f hf
  have hpair (x y z t : T.Param) (h : T.eval x + T.eval y = T.eval z + T.eval t) :
      L (T.eval x) + L (T.eval y) = L (T.eval z) + L (T.eval t) :=
    (hadd _ (hTsub (T.eval_mem_carrier x)) _ (hTsub (T.eval_mem_carrier y))
      _ (hTsub (T.eval_mem_carrier z)) _ (hTsub (T.eval_mem_carrier t))).mpr h
  let Φ := T.freimanHom L
  let S := T.coefficientBox.image Φ
  have hS : S ⊆ 2 • A - 2 • A := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, rfl⟩ := T.mem_coefficientBox.mp hx
    change T.freimanHom L (T.coeff y) ∈ _
    rw [T.freimanHom_coeff L hzero hpair]
    exact hmap (hTsub (T.eval_mem_carrier y))
  have hScard : S.card = T.carrier.card := by
    change (T.coefficientBox.image (T.freimanHom L)).card = T.carrier.card
    rw [T.image_freimanHom L hzero hpair]
    exact Finset.card_image_of_injOn (hinj.mono hTsub)
  have hbound : ((A - S).card : ℝ) ≤ (Q : ℝ) := by
    have h := card_sub_le_of_fourfold_subset A S f (hf.mono (hmn := by decide)) hS
    have h' : (A - S).card ≤ Q := by simpa only [ZMod.card] using h
    exact_mod_cast h'
  have hsize : Real.exp (-(quarticBogolyubovProgressionConstant * (p + 1) ^ 8)) * Q ≤
      (S.card : ℝ) := by rw [hScard]; exact hTsize
  obtain ⟨base, _hbase, F, hFA, hF, hFsize, hFsub⟩ := exists_dense_translate A S hA
    (Real.exp_pos _) (by exact_mod_cast NeZero.pos Q) hbound hsize
  refine ⟨F, hFA, hF, hFsize, T.rank, T.radius, Φ, base, hrank, ?_, ?_⟩
  · intro x hx y hy hxy
    exact T.freimanHom_injOn hT L (hinj.mono hTsub) hzero hpair
      (T.mem_coefficientBox_iff_abs_le.mpr hx) (T.mem_coefficientBox_iff_abs_le.mpr hy) hxy
  · intro a ha
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (hFsub a ha)
    refine ⟨x, T.mem_coefficientBox_iff_abs_le.mp hx, ?_⟩
    rw [heq]
    abel

end Erdos3.FreimanModel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BufferedKernelFamily
noncomputable section
namespace OAI

section

namespace Erdos3.PatchKernel

theorem buffered_family_lift_value_eq {m : ℕ} (Ψ : (Fin m → ℤ) → PatchKernel m)
    (x : Fin m → ℝ) (β γ : Fin m → ℤ)
    (hβ : ∀ i, |x i - (β i : ℝ)| ≤ 1 / 2)
    (hmatch : (Ψ β).value (fun i => x i - (β i : ℝ)) ≠ 0 → γ = β)
    (f : (Fin m → ℤ) → ℝ) :
    (Ψ γ).value (fun i => x i - (γ i : ℝ)) * f γ =
      (Ψ β).value (fun i => x i - (β i : ℝ)) * f β := by
  by_cases h : (Ψ β).value (fun i => x i - (β i : ℝ)) = 0
  · have hzero : (Ψ γ).value (fun i => x i - (γ i : ℝ)) = 0 := by
      by_contra hγ
      have heq := (Ψ γ).buffered_lift_unique x β γ hβ hγ
      exact hγ (by simpa only [heq] using h)
    rw [hzero, h, zero_mul, zero_mul]
  · rw [hmatch h]

theorem buffered_family_sum_eq_nearest {m : ℕ} (Ψ : (Fin m → ℤ) → PatchKernel m)
    (x : Fin m → ℝ) (f : (Fin m → ℤ) → ℝ) :
    (∑' β, (Ψ β).value (fun i => x i - (β i : ℝ)) * f β) =
      (Ψ (nearestIntegerLift x)).value (fun i => x i - (nearestIntegerLift x i : ℝ)) *
        f (nearestIntegerLift x) := by
  classical
  apply tsum_eq_single (nearestIntegerLift x)
  intro γ hγ
  have hzero : (Ψ γ).value (fun i => x i - (γ i : ℝ)) = 0 := by
    by_contra hn
    exact hγ ((Ψ γ).buffered_lift_unique x _ γ (nearestIntegerLift_close x) hn)
  rw [hzero, zero_mul]

end Erdos3.PatchKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.BufferedScalarScoreBound
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def bufferedScalarScore {Ω : Type*} {m : ℕ}
    (χ : PatchKernel m) (x : Ω → Fin m → ℝ) (T : Ω → (Fin m → ℤ) → ℝ)
    (f : Ω → ℝ) (lam : ℝ) (u : Ω) : ℝ :=
  (f u - lam) * χ.value (fun i => x u i - (nearestIntegerLift (x u) i : ℝ)) *
    T u (nearestIntegerLift (x u))

theorem bufferedScalarScore_weighted {Ω : Type*} [Fintype Ω] {m : ℕ}
    (χ : PatchKernel m) (x : Ω → Fin m → ℝ) (T G : Ω → (Fin m → ℤ) → ℝ)
    (f : Ω → ℝ) (lam : ℝ) :
    (𝔼 u, G u (nearestIntegerLift (x u)) * bufferedScalarScore χ x T f lam u) =
      𝔼 u, (f u - lam) * ∑' β,
        χ.value (fun i => x u i - (β i : ℝ)) * G u β * T u β := by
  apply Finset.expect_congr rfl
  intro u _
  have h := χ.buffered_sum_eq_nearest (x u) (fun β => G u β * T u β)
  simp only [← mul_assoc] at h
  rw [h]
  dsimp only [bufferedScalarScore]
  ring

theorem buffered_model_score_transfer {Ω U I : Type*}
    [Fintype Ω] [Fintype U] [Fintype I] {m : ℕ}
    (χ : PatchKernel m) (x : Ω → Fin m → ℝ) (T G : Ω → (Fin m → ℤ) → ℝ)
    (f : Ω → ℝ) (lam : ℝ) (ψ : U → Ω)
    (e : Ω → ℂ) (J : I → Ω → ℂ) (c : I → ℂ)
    (hmodel : (fun u => (bufferedScalarScore χ x T f lam u : ℂ)) = (∑ i, c i • J i) + e)
    {M η α β S : ℝ} (hη : 0 ≤ η) (hc : (∑ i, ‖c i‖) ≤ M)
    (hatom : ∀ i, ‖(𝔼 u, (G u (nearestIntegerLift (x u)) : ℂ) * J i u) -
      (𝔼 a, J i (ψ a))‖ ≤ η)
    (heA : ‖𝔼 u, (G u (nearestIntegerLift (x u)) : ℂ) * e u‖ ≤ α)
    (heB : ‖𝔼 a, e (ψ a)‖ ≤ β)
    (hscore : S ≤ 𝔼 a, bufferedScalarScore χ x T f lam (ψ a)) :
    S - (M * η + α + β) ≤ 𝔼 u, (f u - lam) * ∑' b,
      χ.value (fun i => x u i - (b i : ℝ)) * G u b * T u b := by
  have h := finite_weighted_model_score_transfer id ψ (fun u => G u (nearestIntegerLift (x u)))
    (fun _ => 1) (bufferedScalarScore χ x T f lam) e J c hmodel hη hc
    (by simpa only [id_eq, Complex.ofReal_one, one_mul] using hatom) heA
    (by simpa only [Complex.ofReal_one, one_mul] using heB)
    (by simpa only [one_mul] using hscore)
  simpa only [id_eq, bufferedScalarScore_weighted] using h

end Erdos3

end

section

namespace Erdos3

theorem abs_bufferedScalarScore_le_one {Ω : Type*} {m : ℕ}
    (χ : PatchKernel m) (x : Ω → Fin m → ℝ) (T : Ω → (Fin m → ℤ) → ℝ)
    (f : Ω → ℝ) (lam : ℝ)
    (hf : ∀ u, f u ∈ Set.Icc (0 : ℝ) 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hT : ∀ u b, T u b ∈ Set.Icc (0 : ℝ) 1) (u : Ω) :
    |bufferedScalarScore χ x T f lam u| ≤ 1 := by
  have hdiff : |f u - lam| ≤ 1 := abs_le.mpr ⟨by linarith [(hf u).1, hlam.2],
    by linarith [(hf u).2, hlam.1]⟩
  unfold bufferedScalarScore
  rw [abs_mul, abs_mul, abs_of_nonneg (χ.nonneg _), abs_of_nonneg (hT u _).1]
  exact (mul_le_of_le_one_left (hT u _).1
    ((mul_le_of_le_one_left (χ.nonneg _) hdiff).trans (χ.le_one _))).trans (hT u _).2

theorem norm_bufferedWeightedPatchScore_le_exp
    {Ω σ : Type*} {m s d : ℕ} {w : σ ⊕ Fin m → ℕ}
    (B : WeightedParameterPatch (σ ⊕ Fin m) w s d)
    (χ : PatchKernel m) (x : Ω → Fin m → ℝ) (point : Ω → σ → ℝ)
    (f : Ω → ℝ) (lam : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (hf : ∀ u, f u ∈ Set.Icc (0 : ℝ) 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (u : Ω) :
    ‖(bufferedScalarScore χ x
      (fun u b => B.value (Sum.elim (point u) (fun i => (b i : ℝ)))) f lam u : ℂ)‖ ≤
        Real.exp p := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (abs_bufferedScalarScore_le_one χ x _ f lam hf hlam
    (fun u b => B.value_mem_Icc _) u).trans (Real.one_le_exp hp)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.BufferedScoreDiscount
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem positive_score_discount_pointwise {a b W w δ ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hlower : (1 - δ) * w ≤ W) (hupper : W ≤ (1 + δ) * w)
    (hdiscount : (1 + δ) * (1 - ε) ≤ 1 - δ) :
    (a - b) * W ≤ (1 + δ) * (a - (1 - ε) * b) * w := by
  have hpos := mul_le_mul_of_nonneg_left hupper ha
  have hneg := mul_le_mul_of_nonneg_left hlower hb
  have hbase := mul_le_mul_of_nonneg_right hdiscount (mul_nonneg hb hw)
  nlinarith

theorem positive_score_discount {Ω : Type*} [Fintype Ω]
    (a b W w : Ω → ℝ) {δ ε S : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hw : ∀ x, 0 ≤ w x)
    (hlower : ∀ x, (1 - δ) * w x ≤ W x) (hupper : ∀ x, W x ≤ (1 + δ) * w x)
    (hdiscount : (1 + δ) * (1 - ε) ≤ 1 - δ)
    (hscore : S ≤ 𝔼 x, (a x - b x) * W x) :
    S / (1 + δ) ≤ 𝔼 x, (a x - (1 - ε) * b x) * w x := by
  apply (div_le_iff₀ (by linarith : 0 < 1 + δ)).mpr
  calc
    S ≤ 𝔼 x, (a x - b x) * W x := hscore
    _ ≤ 𝔼 x, (1 + δ) * ((a x - (1 - ε) * b x) * w x) := by
      apply Finset.expect_le_expect
      intro x _
      simpa only [mul_assoc] using positive_score_discount_pointwise
        (ha x) (hb x) (hw x) (hlower x) (hupper x) hdiscount
    _ = _ := by rw [← Finset.mul_expect, mul_comm]

theorem quarter_discount_condition {ε : ℝ} (hε : 0 ≤ ε) :
    (1 + ε / 4) * (1 - ε) ≤ 1 - ε / 4 := by
  nlinarith [sq_nonneg ε]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem buffered_score_discount {Ω : Type*} [Fintype Ω] {m : ℕ}
    (χ : PatchKernel m) (x : Ω → Fin m → ℝ)
    (T W w : Ω → (Fin m → ℤ) → ℝ) (f : Ω → ℝ) {lam δ ε S : ℝ}
    (hδ : 0 ≤ δ) (hf : ∀ u, 0 ≤ f u) (hlam : 0 ≤ lam)
    (hT : ∀ u β, 0 ≤ T u β) (hw : ∀ u β, 0 ≤ w u β)
    (hlower : ∀ u β, (1 - δ) * w u β ≤ W u β)
    (hupper : ∀ u β, W u β ≤ (1 + δ) * w u β)
    (hdiscount : (1 + δ) * (1 - ε) ≤ 1 - δ)
    (hscore : S ≤ 𝔼 u, (f u - lam) * ∑' β,
      χ.value (fun i => x u i - (β i : ℝ)) * W u β * T u β) :
    S / (1 + δ) ≤ 𝔼 u, (f u - (1 - ε) * lam) * ∑' β,
      χ.value (fun i => x u i - (β i : ℝ)) * w u β * T u β := by
  let β : Ω → Fin m → ℤ := fun u => nearestIntegerLift (x u)
  let cut : Ω → ℝ := fun u => χ.value (fun i => x u i - (β u i : ℝ)) * T u (β u)
  have hcut (u) : 0 ≤ cut u := mul_nonneg (χ.nonneg _) (hT u _)
  have hsum (U : Ω → (Fin m → ℤ) → ℝ) (u) :
      (∑' b, χ.value (fun i => x u i - (b i : ℝ)) * U u b * T u b) =
        χ.value (fun i => x u i - (β u i : ℝ)) * U u (β u) * T u (β u) := by
    simpa only [mul_assoc] using χ.buffered_sum_eq_nearest (x u) (fun b => U u b * T u b)
  have hsource : S ≤ 𝔼 u, (f u * cut u - lam * cut u) * W u (β u) := by
    apply hscore.trans_eq
    apply Finset.expect_congr rfl
    intro u _
    rw [hsum W]
    dsimp only [cut]
    ring
  have h := positive_score_discount (fun u => f u * cut u) (fun u => lam * cut u)
    (fun u => W u (β u)) (fun u => w u (β u)) hδ
    (fun u => mul_nonneg (hf u) (hcut u)) (fun u => mul_nonneg hlam (hcut u))
    (fun u => hw u _) (fun u => hlower u _) (fun u => hupper u _) hdiscount hsource
  apply h.trans_eq
  apply Finset.expect_congr rfl
  intro u _
  rw [hsum w]
  dsimp only [cut]
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.UnbalancedBohrShape
noncomputable section
namespace OAI

section

namespace Erdos3.Peeling

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

def admissibleBohrShape (B : CyclicBohr.Set N) (scale : ℝ≥0) (rankExtra : ℕ)
    (minimumWidth : ℝ) (C : CyclicBohr.Set N) : Prop :=
  C.IsRankRegular ∧ C.carrier ⊆ (B.ndilate scale).carrier ∧
    C.rank ≤ B.rank + rankExtra ∧ minimumWidth ≤ C.radius

def admissibleBohrCarriers (B : CyclicBohr.Set N) (scale : ℝ≥0) (rankExtra : ℕ)
    (minimumWidth : ℝ) (A : Finset (ZMod N)) : Prop :=
  ∃ C : CyclicBohr.Set N, admissibleBohrShape B scale rankExtra minimumWidth C ∧ A = C.carrier

theorem removed_cell_has_admissible_shape
    {B : CyclicBohr.Set N} {scale : ℝ≥0} {rankExtra : ℕ} {minimumWidth K kappa : ℝ}
    {f g : ZMod N → ℝ} {cs : List (Finset (ZMod N))}
    (h : Chain B.carrier (translatedCellFamily (admissibleBohrCarriers B scale rankExtra minimumWidth))
      K kappa f g cs) {A : Finset (ZMod N)} (hA : A ∈ cs) :
    ∃ C : CyclicBohr.Set N, ∃ z : ZMod N,
      admissibleBohrShape B scale rankExtra minimumWidth C ∧ A = C.carrier.image (fun t => z + t) := by
  obtain ⟨D, ⟨C, hC, hD⟩, z, hAz⟩ := h.admissible_mem A hA
  exact ⟨C, z, hC, by simpa only [hD] using hAz⟩

theorem exists_budgeted_bohr_peeling
    (B : CyclicBohr.Set N) (scale : ℝ≥0) (rankExtra : ℕ) (minimumWidth : ℝ)
    {K kappa : ℝ} (hK : 0 < K) (hkappa : 0 < kappa) (f g : ZMod N → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ B.carrier → f x = 0) (hgsupport : ∀ x, x ∉ B.carrier → g x = 0) :
    let Shapes := admissibleBohrCarriers B scale rankExtra minimumWidth
    ∃ f' g' cs ds, Chain B.carrier (translatedCellFamily Shapes) K kappa f f' cs ∧
      Chain B.carrier (translatedCellFamily Shapes) K kappa g g' ds ∧
      cs.length + ds.length ≤ (positiveSupport f).card + (positiveSupport g).card ∧
      (∀ x, 0 ≤ f' x ∧ f' x ≤ f x) ∧ (∀ x, 0 ≤ g' x ∧ g' x ≤ g x) ∧
      (∀ x, x ∉ B.carrier → f' x = 0) ∧ (∀ x, x ∉ B.carrier → g' x = 0) ∧
      (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) *
          (potentialCost B.carrier (𝔼 x ∈ B.carrier, g x) f cs +
            potentialCost B.carrier (𝔼 x ∈ B.carrier, f' x) g ds) ≤
        ((𝔼 x ∈ B.carrier, f x) * (𝔼 x ∈ B.carrier, g x)) ^ (1 / 4 : ℝ) -
          ((𝔼 x ∈ B.carrier, f' x) * (𝔼 x ∈ B.carrier, g' x)) ^ (1 / 4 : ℝ) ∧
      coefficientCost B.carrier cs + coefficientCost B.carrier ds ≤
        ((𝔼 x ∈ B.carrier, f x) + 𝔼 x ∈ B.carrier, g x) / (K * kappa) ∧
      ((𝔼 x ∈ B.carrier, f' x) < kappa ∨ (𝔼 x ∈ B.carrier, g' x) < kappa ∨
        ((∀ C, admissibleBohrShape B scale rankExtra minimumWidth C → ∀ z,
            cellAverage C.carrier f' z ≤ K * (𝔼 x ∈ B.carrier, f' x)) ∧
         (∀ C, admissibleBohrShape B scale rankExtra minimumWidth C → ∀ z,
            cellAverage C.carrier g' z ≤ K * (𝔼 x ∈ B.carrier, g' x)))) := by
  intro Shapes
  obtain ⟨f', g', cs, ds, hF, hG, hterminal⟩ :=
    exists_terminal_pair_with_cell_caps B.carrier Shapes hK hkappa f g
  refine ⟨f', g', cs, ds, hF, hG,
    Nat.add_le_add (hF.length_le_support hK hkappa) (hG.length_le_support hK hkappa),
    hF.bounds hf, hG.bounds hg, hF.supported hf hfsupport, hG.supported hg hgsupport,
    pair_potential_budget hF hG hK hkappa hf hg hfsupport hgsupport,
    pair_coefficientCost_le hF hG hK hkappa hf hg hfsupport hgsupport, ?_⟩
  rcases hterminal with hfsmall | hgsmall | ⟨hfcap, hgcap⟩
  · exact Or.inl hfsmall
  · exact Or.inr (Or.inl hgsmall)
  · exact Or.inr (Or.inr ⟨fun C hC z => hfcap C.carrier ⟨C, hC, rfl⟩ z,
      fun C hC z => hgcap C.carrier ⟨C, hC, rfl⟩ z⟩)

end Erdos3.Peeling

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_bohr_average_square_mean
    (L A B : Finset (ZMod N)) (hL : L.Nonempty) (hA : A.Nonempty) (hB : B.Nonempty)
    (R : CyclicBohr.Set N) (hRpos : 0 < R.radius) (hRreg : R.IsRankRegular)
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L → f x = 0)
    {M beta epsilon : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hepsilon : 0 < epsilon)
    (hlarge : beta ≤ 𝔼 a ∈ A, 𝔼 b ∈ B, 𝔼 t ∈ R.carrier, correlation L f f (a - b + t)) :
    let sigma := localizedAverageScale R.rank (M ^ 2) epsilon
    ∃ C : CyclicBohr.Set N, C.frequencies = R.frequencies ∧ C.IsRankRegular ∧ 0 < C.radius ∧
      (sigma : ℝ) * R.radius / 4 ≤ C.radius ∧ C.radius ≤ sigma * R.radius / 2 ∧
      C.carrier ⊆ R.carrier ∧
      beta - epsilon ≤ (∑ x, (𝔼 c ∈ C.carrier, f (x + c)) ^ 2) / L.card := by
  intro sigma
  obtain ⟨hsigma0, hsigma, herror⟩ := localizedAverageScale_spec R.rank (sq_nonneg M) hepsilon
  change 0 < sigma at hsigma0
  change sigma ≤ _ at hsigma
  change M ^ 2 * (400 * (max R.rank 1 : ℕ) * (sigma : ℝ)) ≤ epsilon at herror
  have hsigma1 : sigma ≤ 1 := by
    apply hsigma.trans
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ 100 * (2 * max R.rank 1) by omega)
  let kappa : ℝ≥0 := sigma / 2
  have hkappa0 : 0 < kappa := by dsimp [kappa]; positivity
  have hkappa1 : kappa ≤ 1 :=
    (div_le_self hsigma0.le (by norm_num : (1 : ℝ≥0) ≤ 2)).trans hsigma1
  have hkappasum : kappa + kappa = sigma := by dsimp [kappa]; ring
  obtain ⟨C, hfreq, hreg, hlo, hhi, hsub, _⟩ :=
    R.exists_controlled_regular_subdilate hRpos kappa hkappa0 hkappa1
  have hkappaR : (0 : ℝ) < kappa := by exact_mod_cast hkappa0
  have hCpos : 0 < C.radius := (show 0 < (kappa : ℝ) * R.radius / 2 by positivity).trans_le hlo
  have hlo' : (sigma : ℝ) * R.radius / 4 ≤ C.radius := by
    have h : (kappa : ℝ) * R.radius / 2 = (sigma : ℝ) * R.radius / 4 := by
      dsimp [kappa]
      ring
    rwa [h] at hlo
  have hhi' : C.radius ≤ (sigma : ℝ) * R.radius / 2 := by
    have h : (kappa : ℝ) * R.radius = (sigma : ℝ) * R.radius / 2 := by
      dsimp [kappa]
      ring
    rwa [h] at hhi
  have hCR : C.carrier ⊆ R.carrier := by
    apply hsub.trans
    simpa only [CyclicBohr.Set.ndilate_one] using
      CyclicBohr.Set.carrier_ndilate_mono (B := R) hkappa1
  have hTV : ∀ c ∈ C.carrier, ∀ d ∈ C.carrier,
      (∑ x, |realUniformMass R.carrier (x - (c - d)) - realUniformMass R.carrier x|) ≤
        400 * (max R.rank 1 : ℕ) * (sigma : ℝ) := by
    intro c hc d hd
    have hdiff := CyclicBohr.Set.sub_mem_ndilate (hsub hc) (hsub hd)
    rw [hkappasum] at hdiff
    exact CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hRreg hsigma hdiff
  have henergy := triple_smoothed_correlation_le_square_mean L A B R.carrier C.carrier
    hL hA hB R.carrier_nonempty C.carrier_nonempty f hsupport hf hTV
  refine ⟨C, hfreq, hreg, hCpos, hlo', hhi', hCR, ?_⟩
  linarith

end Erdos3.LocalConvolution

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_bohr_average_local_second_moment
    (L : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (A B : Finset (ZMod N)) (hA : A.Nonempty) (hB : B.Nonempty)
    (R : CyclicBohr.Set N) (hRpos : 0 < R.radius) (hRreg : R.IsRankRegular)
    {kappa : ℝ≥0} (hRL : R.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M beta epsilon : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hepsilon : 0 < epsilon)
    (hlarge : beta ≤ 𝔼 a ∈ A, 𝔼 b ∈ B, 𝔼 t ∈ R.carrier, correlation L.carrier f f (a - b + t)) :
    let sigma := localizedAverageScale R.rank (M ^ 2) epsilon
    ∃ C : CyclicBohr.Set N, C.frequencies = R.frequencies ∧ C.IsRankRegular ∧ 0 < C.radius ∧
      (sigma : ℝ) * R.radius / 4 ≤ C.radius ∧ C.radius ≤ sigma * R.radius / 2 ∧
      C.carrier ⊆ R.carrier ∧
      beta - epsilon - 200 * (max L.rank 1 : ℕ) * (kappa : ℝ) * M ^ 2 ≤
        𝔼 x ∈ L.carrier, (𝔼 c ∈ C.carrier, f (x + c)) ^ 2 := by
  intro sigma
  obtain ⟨C, hfreq, hreg, hpos, hlo, hhi, hCR, henergy⟩ :=
    exists_bohr_average_square_mean L.carrier A B L.carrier_nonempty hA hB R hRpos hRreg
      f hsupport hf hepsilon hlarge
  have hlocal := square_mean_le_local_add_boundary L hL C.carrier C.carrier_nonempty
    (hCR.trans hRL) hkappa f hsupport hf
  refine ⟨C, hfreq, hreg, hpos, hlo, hhi, hCR, ?_⟩
  linarith

end Erdos3.LocalConvolution

end

section

namespace Erdos3.Peeling

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_admissible_shape_selection
    (B : CyclicBohr.Set N) (scale : ℝ≥0) (rankExtra : ℕ) (minimumWidth : ℝ) :
    ∃ shape : Finset (ZMod N) → CyclicBohr.Set N, ∀ D,
      translatedCellFamily (admissibleBohrCarriers B scale rankExtra minimumWidth) D →
        admissibleBohrShape B scale rankExtra minimumWidth (shape D) ∧
          ∃ z, D = (shape D).carrier.image (fun t => z + t) := by
  classical
  have hex : ∀ D : Finset (ZMod N), ∃ C : CyclicBohr.Set N,
      translatedCellFamily (admissibleBohrCarriers B scale rankExtra minimumWidth) D →
        admissibleBohrShape B scale rankExtra minimumWidth C ∧
          ∃ z, D = C.carrier.image (fun t => z + t) := by
    intro D
    by_cases hD : translatedCellFamily (admissibleBohrCarriers B scale rankExtra minimumWidth) D
    · obtain ⟨E, ⟨C, hC, hE⟩, z, hz⟩ := hD
      exact ⟨C, fun _ => ⟨hC, z, by simpa only [hE] using hz⟩⟩
    · exact ⟨B, fun h => False.elim (hD h)⟩
  choose shape hshape using hex
  exact ⟨shape, hshape⟩

theorem admissible_shape_translation_control
    (B : CyclicBohr.Set N) (hB : B.IsRankRegular) {scale : ℝ≥0}
    (hscale : scale ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    {rankExtra : ℕ} {minimumWidth : ℝ} (D : Finset (ZMod N)) (C : CyclicBohr.Set N)
    (hC : admissibleBohrShape B scale rankExtra minimumWidth C)
    (hD : ∃ z, D = C.carrier.image (fun t => z + t)) :
    D.Nonempty ∧ C.carrier.Nonempty ∧ ∀ t ∈ C.carrier,
      (∑ y, |realUniformMass B.carrier (y - t) - realUniformMass B.carrier y|) ≤
        400 * (max B.rank 1 : ℕ) * (scale : ℝ) := by
  refine ⟨?_, C.carrier_nonempty, ?_⟩
  · obtain ⟨z, rfl⟩ := hD
    obtain ⟨x, hx⟩ := C.carrier_nonempty
    exact ⟨z + x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  · intro t ht
    apply CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hB hscale
    simpa only [CyclicBohr.Set.mem_iff, CyclicBohr.Set.mem_carrier] using hC.2.1 ht

end Erdos3.Peeling

namespace Erdos3.CellRefinement

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_bohr_replacement_family
    (B : CyclicBohr.Set N) (hB : B.IsRankRegular) {scale : ℝ≥0}
    (hscale : scale ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    (rankExtra : ℕ) (minimumWidth : ℝ) {K kappa M : ℝ}
    (hK : 0 < K) (hkappa : 0 < kappa) (hM : 0 ≤ M)
    (a f g : ZMod N → ℝ) (ha : ∀ x, |a x| ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hfsupport : ∀ x, x ∉ B.carrier → f x = 0)
    (hgsupport : ∀ x, x ∉ B.carrier → g x = 0)
    {f' g' : ZMod N → ℝ} {cs ds : List (Finset (ZMod N))}
    (hF : Peeling.Chain B.carrier
      (Peeling.translatedCellFamily (Peeling.admissibleBohrCarriers B scale rankExtra minimumWidth))
      K kappa f f' cs)
    (hG : Peeling.Chain B.carrier
      (Peeling.translatedCellFamily (Peeling.admissibleBohrCarriers B scale rankExtra minimumWidth))
      K kappa g g' ds) :
    ∃ shape : Finset (ZMod N) → CyclicBohr.Set N,
      (∀ D, Peeling.translatedCellFamily (Peeling.admissibleBohrCarriers B scale rankExtra minimumWidth) D →
        Peeling.admissibleBohrShape B scale rankExtra minimumWidth (shape D) ∧
          ∃ z, D = (shape D).carrier.image (fun t => z + t)) ∧
      |bilinearIntegral B.carrier B.carrier a f g -
        (bilinearIntegral B.carrier B.carrier a f' g' +
          replacementIntegralSum B.carrier B.carrier (fun D => (shape D).carrier) a g f cs +
          replacementIntegralSum B.carrier B.carrier (fun D => (shape D).carrier) a f' g ds)| ≤
        (M * (400 * (max B.rank 1 : ℕ) * (scale : ℝ))) *
          (((𝔼 x ∈ B.carrier, f x) + 𝔼 x ∈ B.carrier, g x) / (K * kappa)) ∧
      (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) *
        (replacementPotentialSum B.carrier B.carrier (fun D => (shape D).carrier) g f cs +
          replacementPotentialSum B.carrier B.carrier (fun D => (shape D).carrier) f' g ds) ≤
        ((𝔼 x ∈ B.carrier, f x) * (𝔼 x ∈ B.carrier, g x)) ^ (1 / 4 : ℝ) -
          ((𝔼 x ∈ B.carrier, f' x) * (𝔼 x ∈ B.carrier, g' x)) ^ (1 / 4 : ℝ) := by
  obtain ⟨shape, hshape⟩ := Peeling.exists_admissible_shape_selection B scale rankExtra minimumWidth
  refine ⟨shape, hshape, ?_, ?_⟩
  · apply pair_replacement_integral_error_le_mass hF hG hK hkappa _ a hM
      (by positivity) ha hf hg hfsupport hgsupport
    intro D hD
    exact Peeling.admissible_shape_translation_control B hB hscale D (shape D)
      (hshape D hD).1 (hshape D hD).2
  · exact pair_replacement_potential_budget B.carrier_nonempty hF hG hK hkappa _
      (fun D _ => (shape D).carrier_nonempty) (fun x => (hf x).1) (fun x => (hg x).1)
      hfsupport hgsupport

end Erdos3.CellRefinement

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal
open CyclicCrootSisask

variable {N : ℕ} [NeZero N]

theorem exists_unbalanced_bohr_second_moment_at_scale
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    {kappa₀ : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa₀).carrier)
    (hkappa₀ : kappa₀ ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M c p H : ℝ} (hM : 0 < M) (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : 1 ≤ p) (hH : 0 ≤ H) (hcap : M ≤ Real.exp p)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hboundary : 200 * (max L.rank 1 : ℕ) * (kappa₀ : ℝ) * M ^ 2 ≤ c / 64)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier f f) q)
    (hseparation : (1 + c / 4) ^ q ≤ (c / 64) / 2 * (1 + c / 2) ^ q)
    (kappa : ℝ≥0) (hkappa0 : 0 < kappa)
    (hscale : kappa ≤ localizedAverageScale S.rank (M ^ (2 * q))
      ((1 + c) ^ q - (1 + c / 2) ^ q)) :
    let D := (3 * H + 1) * p ^ 2
    ∃ C : CyclicBohr.Set N, C.IsRankRegular ∧ 0 < C.radius ∧ C.radius ≤ 1 ∧
      C.carrier ⊆ S.carrier ∧ C.carrier ⊆ (S.ndilate kappa).carrier ∧
      (C.rank : ℝ) ≤ S.rank + almostPeriodicityWidthConstant (c / 64) * (1 + D) ^ 4 ∧
      ((kappa : ℝ) * (localizedAverageScale C.rank (M ^ 2) (c / 64) : ℝ) * S.radius / 8) *
        Real.exp (-(almostPeriodicityWidthConstant (c / 64) *
          (1 + D + Real.log (2 + S.rank)))) ≤ C.radius ∧
      1 + c / 16 ≤ 𝔼 x ∈ L.carrier, cellAverage C.carrier f x ^ 2 := by
  intro D
  have htol : 0 < c / 64 := by positivity
  have hcontrol := unbalanced_error_control hc hc1
  obtain ⟨C₀, hfreq₀, _, _, hlow₀, _, hC₀S, hC₀small, _, _, A, _, B, _, hA, hB, _, _,
      R, hRreg, hRpos, hRwidth, hRC₀, hRrank, hRlow, hlargeR⟩ :=
    exists_smoothing_of_large_correlation_at_scale L S hL hSpos hSwidth hSreg hSrank hSL hkappa₀
      f hsupport hM hc htol htol hcontrol.2.1 hp hH hcap hf q hq heven hqp hlarge hseparation kappa hkappa0 hscale
  have hRSL : R.carrier ⊆ (L.ndilate kappa₀).carrier := (hRC₀.trans hC₀S).trans hSL
  obtain ⟨C, hfreq, hCreg, hCpos, hClow, hChi, hCR, hsecond⟩ :=
    exists_bohr_average_local_second_moment L hL A B hA hB R hRpos hRreg hRSL hkappa₀
      f hsupport hf htol hlargeR
  have hCrank : C.rank = R.rank := congrArg Finset.card hfreq
  have hC₀rank : C₀.rank = S.rank := congrArg Finset.card hfreq₀
  have hsigma1 : (localizedAverageScale R.rank (M ^ 2) (c / 64) : ℝ) ≤ 1 := by
    exact_mod_cast localizedAverageScale_le_one R.rank (sq_nonneg M) htol
  have hCwidth : C.radius ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hsigma1 R.radius_nonneg
    have hnonneg := (localizedAverageScale R.rank (M ^ 2) (c / 64)).coe_nonneg
    have hRnonneg := R.radius_nonneg
    linarith
  refine ⟨C, hCreg, hCpos, hCwidth, hCR.trans (hRC₀.trans hC₀S),
    hCR.trans (hRC₀.trans hC₀small), ?_, ?_, ?_⟩
  · rw [hCrank]
    simpa only [hC₀rank] using hRrank
  · rw [hCrank]
    have hRlow' : ((kappa : ℝ) * S.radius / 2) *
        Real.exp (-(almostPeriodicityWidthConstant (c / 64) *
          (1 + D + Real.log (2 + S.rank)))) ≤ R.radius := by
      have h := mul_le_mul_of_nonneg_right hlow₀
        (Real.exp_nonneg (-(almostPeriodicityWidthConstant (c / 64) *
          (1 + D + Real.log (2 + S.rank)))))
      exact h.trans (by simpa only [hC₀rank] using hRlow)
    calc
      _ = ((localizedAverageScale R.rank (M ^ 2) (c / 64) : ℝ) / 4) *
          (((kappa : ℝ) * S.radius / 2) *
            Real.exp (-(almostPeriodicityWidthConstant (c / 64) *
              (1 + D + Real.log (2 + S.rank))))) := by ring
      _ ≤ ((localizedAverageScale R.rank (M ^ 2) (c / 64) : ℝ) / 4) * R.radius :=
        mul_le_mul_of_nonneg_left hRlow' (by positivity)
      _ = (localizedAverageScale R.rank (M ^ 2) (c / 64) : ℝ) * R.radius / 4 := by ring
      _ ≤ C.radius := hClow
  · change (1 + c / 4) * (1 - c / 64 - c / 64) - c / 64 -
      200 * (max L.rank 1 : ℕ) * (kappa₀ : ℝ) * M ^ 2 ≤
        𝔼 x ∈ L.carrier, cellAverage C.carrier f x ^ 2 at hsecond
    have hgain := hcontrol.2.2.2
    linarith

theorem exists_unbalanced_bohr_second_moment
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    {kappa₀ : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa₀).carrier)
    (hkappa₀ : kappa₀ ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M c p H : ℝ} (hM : 0 < M) (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : 1 ≤ p) (hH : 0 ≤ H) (hcap : M ≤ Real.exp p)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hboundary : 200 * (max L.rank 1 : ℕ) * (kappa₀ : ℝ) * M ^ 2 ≤ c / 64)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier f f) q)
    (hseparation : (1 + c / 4) ^ q ≤ (c / 64) / 2 * (1 + c / 2) ^ q) :
    let kappa := localizedAverageScale S.rank (M ^ (2 * q))
      ((1 + c) ^ q - (1 + c / 2) ^ q)
    let D := (3 * H + 1) * p ^ 2
    ∃ C : CyclicBohr.Set N, C.IsRankRegular ∧ 0 < C.radius ∧ C.radius ≤ 1 ∧
      C.carrier ⊆ S.carrier ∧
      (C.rank : ℝ) ≤ S.rank + almostPeriodicityWidthConstant (c / 64) * (1 + D) ^ 4 ∧
      ((kappa : ℝ) * (localizedAverageScale C.rank (M ^ 2) (c / 64) : ℝ) * S.radius / 8) *
        Real.exp (-(almostPeriodicityWidthConstant (c / 64) *
          (1 + D + Real.log (2 + S.rank)))) ≤ C.radius ∧
      1 + c / 16 ≤ 𝔼 x ∈ L.carrier, cellAverage C.carrier f x ^ 2 := by
  intro kappa D
  have hgap : 0 < (1 + c) ^ q - (1 + c / 2) ^ q := by
    have h := pow_lt_pow_left₀ (show 1 + c / 2 < 1 + c by linarith)
      (show 0 ≤ 1 + c / 2 by linarith) hq.ne'
    linarith
  obtain ⟨C, hreg, hpos, hwidth, hCS, _, hrank, hlower, hsecond⟩ :=
    exists_unbalanced_bohr_second_moment_at_scale L S hL hSpos hSwidth hSreg hSrank
      hSL hkappa₀ f hsupport hM hc hc1 hp hH hcap hf hboundary q hq heven hqp
      hlarge hseparation kappa
      (localizedAverageScale_spec S.rank (pow_nonneg hM.le _) hgap).1 le_rfl
  exact ⟨C, hreg, hpos, hwidth, hCS, hrank, hlower, hsecond⟩

end Erdos3.LocalConvolution

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem bohr_peeling_parent_bound
    (B : CyclicBohr.Set N) (hB : B.IsRankRegular) {scale : ℝ≥0}
    (hscale : scale ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    (rankExtra : ℕ) (minimumWidth : ℝ) {K kappa T rho error W : ℝ}
    (hK : 0 < K) (hkappa : 0 < kappa) (hKfactor : 2 ≤ (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ))
    (hT : 0 ≤ T) (hrho : 1 / 2 ≤ rho) (hW : 0 ≤ W)
    (a f g : ZMod N → ℝ) (origin : ZMod N) (ha : ∀ x, |a x| ≤ W)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hfsupport : ∀ x, x ∉ B.carrier → f x = 0) (hgsupport : ∀ x, x ∉ B.carrier → g x = 0)
    {f' g' : ZMod N → ℝ} {cs ds : List (Finset (ZMod N))}
    (hF : Peeling.Chain B.carrier
      (Peeling.translatedCellFamily (Peeling.admissibleBohrCarriers B scale rankExtra minimumWidth))
      K kappa f f' cs)
    (hG : Peeling.Chain B.carrier
      (Peeling.translatedCellFamily (Peeling.admissibleBohrCarriers B scale rankExtra minimumWidth))
      K kappa g g' ds)
    (hchildren : ∀ C, Peeling.admissibleBohrShape B scale rankExtra minimumWidth C →
      CellBilinearBound C.carrier a T)
    (hremainder : bilinearIntegral B.carrier B.carrier (fun r => a (origin + r)) f' g' ≤
      T * rho * ((𝔼 x ∈ B.carrier, f' x) * (𝔼 x ∈ B.carrier, g' x)) ^ (1 / 4 : ℝ) + error) :
    bilinearIntegral B.carrier B.carrier (fun r => a (origin + r)) f g ≤
      T * rho * ((𝔼 x ∈ B.carrier, f x) * (𝔼 x ∈ B.carrier, g x)) ^ (1 / 4 : ℝ) + error +
        (W * (400 * (max B.rank 1 : ℕ) * (scale : ℝ))) *
          (((𝔼 x ∈ B.carrier, f x) + 𝔼 x ∈ B.carrier, g x) / (K * kappa)) := by
  obtain ⟨shape, hshape⟩ := Peeling.exists_admissible_shape_selection B scale rankExtra minimumWidth
  apply peeling_parent_bound_of_remainder B.carrier_nonempty hF hG hK hkappa hKfactor hT hrho
    hW (by positivity) (fun D => (shape D).carrier) a origin ha hf hg hfsupport hgsupport _ hremainder
  intro D hD
  obtain ⟨hC, htranslate⟩ := hshape D hD
  obtain ⟨hDn, hCn, hTV⟩ := Peeling.admissible_shape_translation_control B hB hscale D (shape D) hC htranslate
  exact ⟨hDn, hCn, htranslate, hchildren (shape D) hC, hTV⟩

theorem bohr_parent_bound_from_capped
    (B : CyclicBohr.Set N) (hB : B.IsRankRegular) {scale : ℝ≥0}
    (hscale : scale ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    (rankExtra : ℕ) (minimumWidth : ℝ) {K kappa T rho epsilon eta W : ℝ}
    (hK : 0 < K) (hkappa : 0 < kappa) (hKfactor : 2 ≤ (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ))
    (hT : 0 ≤ T) (hrho : 1 / 2 ≤ rho) (hepsilon : 0 ≤ epsilon) (heta : 0 ≤ eta) (hW : 0 ≤ W)
    (htiny : W * kappa ^ (3 / 4 : ℝ) ≤ epsilon)
    (a f g : ZMod N → ℝ) (origin : ZMod N) (ha : ∀ x, |a x| ≤ W)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hfsupport : ∀ x, x ∉ B.carrier → f x = 0) (hgsupport : ∀ x, x ∉ B.carrier → g x = 0)
    (hchildren : ∀ C, Peeling.admissibleBohrShape B scale rankExtra minimumWidth C →
      CellBilinearBound C.carrier a T)
    (hcapped : ∀ f' g' : ZMod N → ℝ,
      (∀ x, 0 ≤ f' x ∧ f' x ≤ 1) → (∀ x, 0 ≤ g' x ∧ g' x ≤ 1) →
      (∀ x, x ∉ B.carrier → f' x = 0) → (∀ x, x ∉ B.carrier → g' x = 0) →
      kappa ≤ (𝔼 x ∈ B.carrier, f' x) → kappa ≤ (𝔼 x ∈ B.carrier, g' x) →
      (∀ C, Peeling.admissibleBohrShape B scale rankExtra minimumWidth C → ∀ z,
        cellAverage C.carrier f' z ≤ K * (𝔼 x ∈ B.carrier, f' x)) →
      (∀ C, Peeling.admissibleBohrShape B scale rankExtra minimumWidth C → ∀ z,
        cellAverage C.carrier g' z ≤ K * (𝔼 x ∈ B.carrier, g' x)) →
      bilinearIntegral B.carrier B.carrier (fun r => a (origin + r)) f' g' ≤
        (T * rho + epsilon) * ((𝔼 x ∈ B.carrier, f' x) * (𝔼 x ∈ B.carrier, g' x)) ^ (1 / 4 : ℝ) + eta) :
    bilinearIntegral B.carrier B.carrier (fun r => a (origin + r)) f g ≤
      (T * rho + epsilon) * ((𝔼 x ∈ B.carrier, f x) * (𝔼 x ∈ B.carrier, g x)) ^ (1 / 4 : ℝ) + eta +
        (W * (400 * (max B.rank 1 : ℕ) * (scale : ℝ))) *
          (((𝔼 x ∈ B.carrier, f x) + 𝔼 x ∈ B.carrier, g x) / (K * kappa)) := by
  obtain ⟨f', g', cs, ds, hF, hG, _, hfb, hgb, hfs, hgs, _, _, hterminal⟩ :=
    Peeling.exists_budgeted_bohr_peeling B scale rankExtra minimumWidth hK hkappa f g
      (fun x => (hf x).1) (fun x => (hg x).1) hfsupport hgsupport
  have hf' : ∀ x, 0 ≤ f' x ∧ f' x ≤ 1 := fun x => ⟨(hfb x).1, (hfb x).2.trans (hf x).2⟩
  have hg' : ∀ x, 0 ≤ g' x ∧ g' x ≤ 1 := fun x => ⟨(hgb x).1, (hgb x).2.trans (hg x).2⟩
  have hPhi := quarter_cell_potential_mono B.carrier f f' g g' (fun x => (hfb x).1)
    (fun x => (hgb x).1) (fun x => (hfb x).2) (fun x => (hgb x).2)
  have hPhi0 : 0 ≤ ((𝔼 x ∈ B.carrier, f' x) * (𝔼 x ∈ B.carrier, g' x)) ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg (Finset.expect_nonneg (fun x _ => (hf' x).1))
      (Finset.expect_nonneg (fun x _ => (hg' x).1))) _
  have hrem : bilinearIntegral B.carrier B.carrier (fun r => a (origin + r)) f' g' ≤
      (T * rho + epsilon) * ((𝔼 x ∈ B.carrier, f' x) * (𝔼 x ∈ B.carrier, g' x)) ^ (1 / 4 : ℝ) + eta := by
    by_cases hsmall : min (𝔼 x ∈ B.carrier, f' x) (𝔼 x ∈ B.carrier, g' x) < kappa
    · have h := tiny_cell_integral_le B.carrier B.carrier_nonempty a f' g' origin hW
        (fun x => (le_abs_self (a x)).trans (ha x)) hf' hg' hsmall
      have hcoef := mul_nonneg hT (show 0 ≤ rho by linarith)
      have ht := mul_le_mul_of_nonneg_right htiny hPhi0
      nlinarith only [h, ht, mul_nonneg hcoef hPhi0, heta]
    · have hlower := le_min_iff.mp (le_of_not_gt hsmall)
      rcases hterminal with hsmallF | hsmallG | ⟨hcapF, hcapG⟩
      · exact False.elim (hsmall (min_lt_iff.mpr (Or.inl hsmallF)))
      · exact False.elim (hsmall (min_lt_iff.mpr (Or.inr hsmallG)))
      · exact hcapped f' g' hf' hg' hfs hgs hlower.1 hlower.2 hcapF hcapG
  have hrem' : bilinearIntegral B.carrier B.carrier (fun r => a (origin + r)) f' g' ≤
      T * rho * ((𝔼 x ∈ B.carrier, f' x) * (𝔼 x ∈ B.carrier, g' x)) ^ (1 / 4 : ℝ) +
        (epsilon * ((𝔼 x ∈ B.carrier, f x) * (𝔼 x ∈ B.carrier, g x)) ^ (1 / 4 : ℝ) + eta) := by
    have h := mul_le_mul_of_nonneg_left hPhi hepsilon
    nlinarith only [hrem, h]
  have h := bohr_peeling_parent_bound B hB hscale rankExtra minimumWidth hK hkappa hKfactor
    hT hrho hW a f g origin ha hf hg hfsupport hgsupport hF hG hchildren hrem'
  nlinarith only [h]

end Erdos3.CellRefinement

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal
open CyclicCrootSisask

variable {N : ℕ} [NeZero N]

noncomputable def unbalancedRankExtra (c p H : ℝ) : ℕ :=
  ⌈almostPeriodicityWidthConstant (c / 64) * (1 + (3 * H + 1) * p ^ 2) ^ 4⌉₊

noncomputable def unbalancedMinimumWidth (S : CyclicBohr.Set N) (M c p H : ℝ) (q : ℕ) : ℝ :=
  (localizedAverageScale S.rank (M ^ (2 * q)) ((1 + c) ^ q - (1 + c / 2) ^ q) : ℝ) *
    (localizedAverageScale (S.rank + unbalancedRankExtra c p H) (M ^ 2) (c / 64) : ℝ) *
    S.radius / 8 * Real.exp (-(almostPeriodicityWidthConstant (c / 64) *
      (1 + (3 * H + 1) * p ^ 2 + Real.log (2 + S.rank))))

theorem unbalancedMinimumWidth_pos (S : CyclicBohr.Set N) (hS : 0 < S.radius)
    {M c p H : ℝ} (hM : 0 ≤ M) (hc : 0 < c) {q : ℕ} (hq : 0 < q) :
    0 < unbalancedMinimumWidth S M c p H q := by
  have hgap : 0 < (1 + c) ^ q - (1 + c / 2) ^ q := by
    have h := pow_lt_pow_left₀ (show 1 + c / 2 < 1 + c by linarith)
      (show 0 ≤ 1 + c / 2 by linarith) hq.ne'
    linarith
  have hκ := (localizedAverageScale_spec S.rank (pow_nonneg hM (2 * q)) hgap).1
  have hσ := (localizedAverageScale_spec (S.rank + unbalancedRankExtra c p H)
    (sq_nonneg M) (show 0 < c / 64 by positivity)).1
  have hκR : (0 : ℝ) < localizedAverageScale S.rank (M ^ (2 * q))
      ((1 + c) ^ q - (1 + c / 2) ^ q) := by exact_mod_cast hκ
  have hσR : (0 : ℝ) < localizedAverageScale (S.rank + unbalancedRankExtra c p H)
      (M ^ 2) (c / 64) := by exact_mod_cast hσ
  unfold unbalancedMinimumWidth
  positivity

theorem exists_unbalanced_admissible_shape
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    {kappa₀ : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa₀).carrier)
    (hkappa₀ : kappa₀ ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M c p H : ℝ} (hM : 0 < M) (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : 1 ≤ p) (hH : 0 ≤ H) (hcap : M ≤ Real.exp p)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hboundary : 200 * (max L.rank 1 : ℕ) * (kappa₀ : ℝ) * M ^ 2 ≤ c / 64)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier f f) q)
    (hseparation : (1 + c / 4) ^ q ≤ (c / 64) / 2 * (1 + c / 2) ^ q) :
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape S 1 (unbalancedRankExtra c p H)
        (unbalancedMinimumWidth S M c p H q) C ∧
      0 < C.radius ∧ C.radius ≤ 1 ∧
      1 + c / 16 ≤ 𝔼 x ∈ L.carrier, cellAverage C.carrier f x ^ 2 := by
  obtain ⟨C, hCreg, hCpos, hCwidth, hCS, hrank, hwidth, hsecond⟩ :=
    exists_unbalanced_bohr_second_moment L S hL hSpos hSwidth hSreg hSrank hSL hkappa₀
      f hsupport hM hc hc1 hp hH hcap hf hboundary q hq heven hqp hlarge hseparation
  have hbound : C.rank ≤ S.rank + unbalancedRankExtra c p H := by
    have hceil := Nat.le_ceil
      (almostPeriodicityWidthConstant (c / 64) * (1 + (3 * H + 1) * p ^ 2) ^ 4)
    have hreal : (C.rank : ℝ) ≤ (S.rank : ℝ) + (unbalancedRankExtra c p H : ℝ) :=
      hrank.trans (add_le_add le_rfl hceil)
    exact_mod_cast hreal
  have hσ := localizedAverageScale_antitone_rank (sq_nonneg M)
    (show 0 ≤ c / 64 by positivity) hbound
  have hσR : (localizedAverageScale (S.rank + unbalancedRankExtra c p H) (M ^ 2) (c / 64) : ℝ) ≤
      (localizedAverageScale C.rank (M ^ 2) (c / 64) : ℝ) := by exact_mod_cast hσ
  refine ⟨C, ⟨hCreg, ?_, hbound, ?_⟩, hCpos, hCwidth, hsecond⟩
  · simpa only [CyclicBohr.Set.ndilate_one] using hCS
  · apply le_trans _ hwidth
    unfold unbalancedMinimumWidth
    gcongr

end Erdos3.LocalConvolution

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.UnbalancedWidthBudget
noncomputable section
namespace OAI

section

namespace Erdos3.LocalConvolution

open CyclicCrootSisask

theorem unbalanced_power_gap {c : ℝ} (hc : 0 < c) {q : ℕ} (hq : 0 < q) :
    c / 2 ≤ (1 + c) ^ q - (1 + c / 2) ^ q := by
  have h : ∀ n : ℕ, c / 2 ≤ (1 + c) ^ (n + 1) - (1 + c / 2) ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num; linarith
    | succ n ih =>
      have hd : 0 ≤ (1 + c) ^ (n + 1) - (1 + c / 2) ^ (n + 1) := by linarith
      have hb : 0 ≤ (1 + c / 2) ^ (n + 1) := pow_nonneg (by linarith) _
      have hmul := mul_nonneg hc.le hd
      have hmul' := mul_nonneg hc.le hb
      change c / 2 ≤ (1 + c) ^ ((n + 1) + 1) - (1 + c / 2) ^ ((n + 1) + 1)
      rw [pow_succ (1 + c) (n + 1), pow_succ (1 + c / 2) (n + 1)]
      nlinarith
  cases q with
  | zero => omega
  | succ n => exact h n

noncomputable def unbalancedErrorBudget (c : ℝ) : ℝ := -Real.log (c / 32)

theorem unbalancedErrorBudget_spec {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    0 ≤ unbalancedErrorBudget c ∧ Real.exp (-unbalancedErrorBudget c) / 2 = c / 64 := by
  constructor
  · unfold unbalancedErrorBudget
    apply neg_nonneg.mpr
    exact Real.log_nonpos (by positivity) (by linarith)
  · unfold unbalancedErrorBudget
    rw [neg_neg, Real.exp_log (by positivity)]
    ring

noncomputable def unbalancedWidthLoss (rank : ℕ) (c p H : ℝ) : ℝ :=
  ((rank : ℝ) + 2 * H * p ^ 2 + unbalancedErrorBudget c + 1600) +
    (((rank + unbalancedRankExtra c p H : ℕ) : ℝ) + 2 * p + unbalancedErrorBudget c + 1600) +
    8 + almostPeriodicityWidthConstant (c / 64) *
      (1 + (3 * H + 1) * p ^ 2 + Real.log (2 + rank))

theorem unbalancedMinimumWidth_exp_lower {N : ℕ} [NeZero N]
    (S : CyclicBohr.Set N) {M c p H : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hcap : M ≤ Real.exp p) {q : ℕ} (hq : 0 < q) (hqp : (q : ℝ) ≤ H * p) :
    S.radius * Real.exp (-unbalancedWidthLoss S.rank c p H) ≤
      unbalancedMinimumWidth S M c p H q := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨hE, hEeq⟩ := unbalancedErrorBudget_spec hc hc1
  have hMpow : M ^ (2 * q) ≤ Real.exp (2 * H * p ^ 2) := by
    calc
      _ ≤ (Real.exp p) ^ (2 * q) := pow_le_pow_left₀ hM hcap _
      _ = Real.exp (((2 * q : ℕ) : ℝ) * p) := by rw [Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hqp hp0]
  have hMtwo : M ^ 2 ≤ Real.exp (2 * p) := by
    calc
      _ ≤ (Real.exp p) ^ 2 := pow_le_pow_left₀ hM hcap _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have heps : Real.exp (-unbalancedErrorBudget c) / 2 ≤
      (1 + c) ^ q - (1 + c / 2) ^ q := by
    rw [hEeq]
    exact (show c / 64 ≤ c / 2 by linarith).trans (unbalanced_power_gap hc hq)
  have hκ := localizedAverageScale_exp_lower_of_error S.rank (pow_nonneg hM (2 * q))
    hMpow (by positivity : 0 ≤ 2 * H * p ^ 2) hE heps
  have hσ := localizedAverageScale_exp_lower_of_error (S.rank + unbalancedRankExtra c p H)
    (sq_nonneg M) hMtwo (by positivity : 0 ≤ 2 * p) hE hEeq.le
  have h8 : Real.exp (-8 : ℝ) ≤ 1 / 8 := by
    have h : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp 8]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) h
  let a := (S.rank : ℝ) + 2 * H * p ^ 2 + unbalancedErrorBudget c + 1600
  let b := ((S.rank + unbalancedRankExtra c p H : ℕ) : ℝ) + 2 * p + unbalancedErrorBudget c + 1600
  let t := almostPeriodicityWidthConstant (c / 64) *
    (1 + (3 * H + 1) * p ^ 2 + Real.log (2 + S.rank))
  have hSnonneg := S.radius_nonneg
  have hexp : Real.exp (-(a + b + 8 + t)) =
      Real.exp (-a) * Real.exp (-b) * Real.exp (-8) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  change S.radius * Real.exp (-(a + b + 8 + t)) ≤ _
  calc
    _ = Real.exp (-a) * Real.exp (-b) * S.radius * Real.exp (-8) * Real.exp (-t) := by
      rw [hexp]
      ring
    _ ≤ (localizedAverageScale S.rank (M ^ (2 * q)) ((1 + c) ^ q - (1 + c / 2) ^ q) : ℝ) *
        (localizedAverageScale (S.rank + unbalancedRankExtra c p H) (M ^ 2) (c / 64) : ℝ) *
        S.radius * (1 / 8) * Real.exp (-t) := by gcongr
    _ = _ := by unfold unbalancedMinimumWidth; dsimp only [t]; ring

end Erdos3.LocalConvolution

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinatedMatchingScale
noncomputable section
namespace OAI

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped NNReal

noncomputable def coordinatedMatchingScale (rank : ℕ) (M delta c : ℝ)
    (kappa : ℝ≥0) : ℝ≥0 :=
  min (kappa / 2) (min (controlledLocalMomentScale rank M delta)
    (localizedAverageScale rank (M ^ 2) (c / 32) / 2))

theorem coordinatedMatchingScale_spec (rank : ℕ) {M delta c : ℝ} {kappa : ℝ≥0}
    (hM : 0 ≤ M) (hdelta : 0 < delta) (hc : 0 < c) (hkappa : 0 < kappa) :
    0 < coordinatedMatchingScale rank M delta c kappa ∧
      coordinatedMatchingScale rank M delta c kappa ≤ kappa / 2 ∧
      coordinatedMatchingScale rank M delta c kappa ≤ controlledLocalMomentScale rank M delta ∧
      coordinatedMatchingScale rank M delta c kappa + coordinatedMatchingScale rank M delta c kappa ≤
        1 / (100 * (2 * max rank 1 : ℕ) : ℝ≥0) ∧
      M ^ 2 * (400 * (max rank 1 : ℕ) *
        ((coordinatedMatchingScale rank M delta c kappa + coordinatedMatchingScale rank M delta c kappa : ℝ≥0) : ℝ)) ≤
          c / 32 := by
  obtain ⟨hmoment, _, _⟩ := controlledLocalMomentScale_spec rank hM hdelta
  obtain ⟨hboundary, hsmall, herror⟩ := localizedAverageScale_spec rank (sq_nonneg M)
    (show 0 < c / 32 by positivity)
  have hleft : coordinatedMatchingScale rank M delta c kappa ≤ kappa / 2 := min_le_left _ _
  have hmomentBound : coordinatedMatchingScale rank M delta c kappa ≤
      controlledLocalMomentScale rank M delta := (min_le_right _ _).trans (min_le_left _ _)
  have hboundaryBound : coordinatedMatchingScale rank M delta c kappa ≤
      localizedAverageScale rank (M ^ 2) (c / 32) / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsum : coordinatedMatchingScale rank M delta c kappa + coordinatedMatchingScale rank M delta c kappa ≤
      localizedAverageScale rank (M ^ 2) (c / 32) := by
    simpa only [add_halves] using add_le_add hboundaryBound hboundaryBound
  refine ⟨lt_min (div_pos hkappa (by norm_num)) (lt_min hmoment (div_pos hboundary (by norm_num))),
    hleft, hmomentBound, hsum.trans hsmall, ?_⟩
  have hsumR : ((coordinatedMatchingScale rank M delta c kappa + coordinatedMatchingScale rank M delta c kappa : ℝ≥0) : ℝ) ≤
      localizedAverageScale rank (M ^ 2) (c / 32) := by exact_mod_cast hsum
  apply le_trans _ herror
  gcongr

noncomputable def coordinatedMatchingScaleLoss (rank : ℕ) (P K delta c : ℝ) : ℝ :=
  K + rank + 2 * P + localMomentErrorBudget delta + unbalancedErrorBudget c + 1604

theorem coordinatedMatchingScale_exp_lower (rank : ℕ)
    {M P K delta c : ℝ} {kappa : ℝ≥0}
    (hM : 0 ≤ M) (hcap : M ≤ Real.exp P) (hP : 0 ≤ P) (hK : 0 ≤ K)
    (hdelta : 0 < delta) (hc : 0 < c) (hc1 : c ≤ 1)
    (hkappa : Real.exp (-K) ≤ (kappa : ℝ)) :
    Real.exp (-coordinatedMatchingScaleLoss rank P K delta c) ≤
      (coordinatedMatchingScale rank M delta c kappa : ℝ) := by
  have hEd := (localMomentErrorBudget_spec hdelta).1
  obtain ⟨hEc, hEceq⟩ := unbalancedErrorBudget_spec hc hc1
  have hmoment := controlledLocalMomentScale_exp_lower rank hM hcap hP hdelta
  have hMtwo : M ^ 2 ≤ Real.exp (2 * P) := by
    calc
      _ ≤ (Real.exp P) ^ 2 := pow_le_pow_left₀ hM hcap 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hboundary := localizedAverageScale_exp_lower_of_error rank (sq_nonneg M) hMtwo
    (show 0 ≤ 2 * P by positivity) hEc
    (show Real.exp (-unbalancedErrorBudget c) / 2 ≤ c / 32 by rw [hEceq]; linarith)
  have htwo : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    have h : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) h
  have hhalf {a : ℝ} {r : ℝ≥0} (ha : Real.exp (-a) ≤ (r : ℝ)) :
      Real.exp (-(a + 2)) ≤ ((r / 2 : ℝ≥0) : ℝ) := by
    calc
      _ = Real.exp (-a) * Real.exp (-2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ (r : ℝ) * (1 / 2) := mul_le_mul ha htwo (Real.exp_nonneg _) r.coe_nonneg
      _ = _ := by change _ = (r : ℝ) / 2; ring
  have hrank : (0 : ℝ) ≤ rank := Nat.cast_nonneg rank
  have houter : Real.exp (-coordinatedMatchingScaleLoss rank P K delta c) ≤
      ((kappa / 2 : ℝ≥0) : ℝ) := by
    apply le_trans _ (hhalf hkappa)
    apply Real.exp_le_exp.mpr
    unfold coordinatedMatchingScaleLoss
    linarith
  have hmom : Real.exp (-coordinatedMatchingScaleLoss rank P K delta c) ≤
      (controlledLocalMomentScale rank M delta : ℝ) := by
    apply le_trans _ hmoment
    apply Real.exp_le_exp.mpr
    unfold coordinatedMatchingScaleLoss
    linarith
  have hbound : Real.exp (-coordinatedMatchingScaleLoss rank P K delta c) ≤
      ((localizedAverageScale rank (M ^ 2) (c / 32) / 2 : ℝ≥0) : ℝ) := by
    apply le_trans _ (hhalf hboundary)
    apply Real.exp_le_exp.mpr
    unfold coordinatedMatchingScaleLoss
    linarith
  change _ ≤ min ((kappa / 2 : ℝ≥0) : ℝ)
    (min (controlledLocalMomentScale rank M delta : ℝ)
      ((localizedAverageScale rank (M ^ 2) (c / 32) / 2 : ℝ≥0) : ℝ))
  exact le_min houter (le_min hmom hbound)

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CoordinatedBohrMatching
noncomputable section
namespace OAI

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

noncomputable def matchingWidthLoss (rank : ℕ) (P K delta c : ℝ) : ℝ :=
  K + coordinatedMatchingScaleLoss rank P K delta c + 12

theorem matchingWidthLoss_nonneg (rank : ℕ) {P K delta c : ℝ}
    (hP : 0 ≤ P) (hK : 0 ≤ K) (hdelta : 0 < delta) (hc : 0 < c) (hc1 : c ≤ 1) :
    0 ≤ matchingWidthLoss rank P K delta c := by
  have hEd := (localMomentErrorBudget_spec hdelta).1
  have hEc := (unbalancedErrorBudget_spec hc hc1).1
  unfold matchingWidthLoss coordinatedMatchingScaleLoss
  positivity

variable {N : ℕ} [NeZero N]

theorem exists_coordinated_bohr_matching
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular)
    {W epsilon M P K delta c : ℝ} (hW : 0 ≤ W) (hepsilon : 0 < epsilon)
    (hM : 0 ≤ M) (hcap : M ≤ Real.exp P) (hP : 0 ≤ P) (hK : 0 ≤ K)
    (hdelta : 0 < delta) (hc : 0 < c) (hc1 : c ≤ 1)
    (kappa : ℝ≥0) (hkappa : kappa ≤ localizedAverageScale B.rank W (epsilon / 4))
    (hkappaLog : Real.exp (-K) ≤ (kappa : ℝ)) :
    let tau := coordinatedMatchingScale B.rank M delta c kappa
    ∃ L S : CyclicBohr.Set N,
      L.frequencies = B.frequencies ∧ S.frequencies = L.frequencies ∧
      L.IsRankRegular ∧ S.IsRankRegular ∧ 0 < L.radius ∧ 0 < S.radius ∧
      L.radius ≤ B.radius / 3 ∧ S.radius ≤ L.radius ∧
      B.radius * Real.exp (-(K + 6)) ≤ L.radius ∧
      B.radius * Real.exp (-matchingWidthLoss B.rank P K delta c) ≤ S.radius ∧
      L.carrier ⊆ (B.ndilate (kappa / 3)).carrier ∧
      S.carrier ⊆ (L.ndilate tau).carrier ∧
      S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M delta)).carrier ∧
      tau + tau ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0) ∧
      M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((tau + tau : ℝ≥0) : ℝ)) ≤ c / 32 ∧
      ∀ a f g : ZMod N → ℝ, (∀ x, |a x| ≤ W) →
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        |bilinearIntegral B.carrier B.carrier a f g -
          parentTruncatedIntegral B.carrier B.carrier L.carrier S.carrier a f g| ≤ epsilon := by
  intro tau
  have hkappa0 : 0 < kappa := by
    exact_mod_cast (Real.exp_pos (-K)).trans_le hkappaLog
  obtain ⟨htau0, htau, hmoment, hsmall, herror⟩ :=
    coordinatedMatchingScale_spec B.rank hM hdelta hc hkappa0
  obtain ⟨L, S, hLfreq, hSfreq, hLreg, hSreg, hLpos, hSpos,
      hLlo, hLhi, hSlo, hShi, hLB, hSL, hcompare⟩ :=
    exists_bohr_matching_scales_with_scales B hBpos hB hW hepsilon kappa tau
      hkappa0 hkappa htau0 htau
  have hLrank : L.rank = B.rank := congrArg Finset.card hLfreq
  have hkappa1 : kappa ≤ 1 := hkappa.trans
    (localizedAverageScale_le_one B.rank hW (show 0 < epsilon / 4 by positivity))
  have htau1 : tau ≤ 1 := htau.trans
    ((div_le_self (by positivity) (by norm_num)).trans hkappa1)
  have hkappa1R : (kappa : ℝ) ≤ 1 := by exact_mod_cast hkappa1
  have htau1R : (tau : ℝ) ≤ 1 := by exact_mod_cast htau1
  have hLwidth : L.radius ≤ B.radius / 3 := by
    have h := mul_le_mul_of_nonneg_right hkappa1R B.radius_nonneg
    linarith
  have hSwidth : S.radius ≤ L.radius :=
    hShi.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right htau1R L.radius_nonneg)
  have h6 : Real.exp (-6 : ℝ) ≤ 1 / 6 := by
    have h : (6 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp 6]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) h
  have h12 : Real.exp (-12 : ℝ) ≤ 1 / 12 := by
    have h : (12 : ℝ) ≤ Real.exp 12 := by linarith [Real.add_one_le_exp 12]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) h
  have htauLog := coordinatedMatchingScale_exp_lower B.rank hM hcap hP hK hdelta hc hc1 hkappaLog
  have hBnonneg := B.radius_nonneg
  have hLlower : B.radius * Real.exp (-(K + 6)) ≤ L.radius := by
    calc
      _ = Real.exp (-K) * B.radius * Real.exp (-6) := by
        rw [neg_add, Real.exp_add]
        ring
      _ ≤ (kappa : ℝ) * B.radius * (1 / 6) := by gcongr
      _ = (kappa : ℝ) * B.radius / 6 := by ring
      _ ≤ _ := hLlo
  have hSlower : B.radius * Real.exp (-matchingWidthLoss B.rank P K delta c) ≤ S.radius := by
    calc
      _ = Real.exp (-K) * Real.exp (-coordinatedMatchingScaleLoss B.rank P K delta c) *
          B.radius * Real.exp (-12) := by
        unfold matchingWidthLoss
        rw [neg_add, Real.exp_add, neg_add, Real.exp_add]
        ring
      _ ≤ (kappa : ℝ) * (tau : ℝ) * B.radius * (1 / 12) := by gcongr
      _ = (kappa : ℝ) * (tau : ℝ) * B.radius / 12 := by ring
      _ ≤ _ := hSlo
  refine ⟨L, S, hLfreq, hSfreq.trans hLfreq.symm, hLreg, hSreg, hLpos, hSpos,
    hLwidth, hSwidth, hLlower, hSlower, hLB, hSL, ?_, ?_, ?_, hcompare⟩
  · apply hSL.trans
    apply CyclicBohr.Set.carrier_ndilate_mono
    simpa only [hLrank] using hmoment
  · simpa only [hLrank] using hsmall
  · simpa only [hLrank] using herror

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.UnbalancedPolynomialBudget
noncomputable section
namespace OAI

section

namespace Erdos3.LocalConvolution

open CyclicCrootSisask

theorem unbalancedRankExtra_le {c p H : ℝ} (hc : 0 < c) :
    (unbalancedRankExtra c p H : ℝ) ≤
      almostPeriodicityWidthConstant (c / 64) * (1 + (3 * H + 1) * p ^ 2) ^ 4 + 1 := by
  have hK := (almostPeriodicityWidthConstant_pos (show 0 < c / 64 by positivity)).le
  unfold unbalancedRankExtra
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem unbalancedWidthLoss_nonneg (rank : ℕ) {c p H : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hp : 0 ≤ p) (hH : 0 ≤ H) :
    0 ≤ unbalancedWidthLoss rank c p H := by
  have hK := (almostPeriodicityWidthConstant_pos (show 0 < c / 64 by positivity)).le
  have hE := (unbalancedErrorBudget_spec hc hc1).1
  have hlog : 0 ≤ Real.log (2 + (rank : ℝ)) :=
    Real.log_nonneg (by have hr : (0 : ℝ) ≤ (rank : ℝ) := Nat.cast_nonneg rank; linarith)
  unfold unbalancedWidthLoss
  positivity

theorem unbalancedWidthLoss_le_polynomial (rank : ℕ) {c p H : ℝ} (hc : 0 < c) :
    unbalancedWidthLoss rank c p H ≤
      2 * (rank : ℝ) +
        almostPeriodicityWidthConstant (c / 64) * (1 + (3 * H + 1) * p ^ 2) ^ 4 +
        2 * H * p ^ 2 + 2 * p + 2 * unbalancedErrorBudget c + 3209 +
        almostPeriodicityWidthConstant (c / 64) * (3 + (3 * H + 1) * p ^ 2 + rank) := by
  have hK := (almostPeriodicityWidthConstant_pos (show 0 < c / 64 by positivity)).le
  have hR := unbalancedRankExtra_le (p := p) (H := H) hc
  have hlog : Real.log (2 + (rank : ℝ)) ≤ (rank : ℝ) + 2 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + (rank : ℝ))
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog hK
  unfold unbalancedWidthLoss
  push_cast
  nlinarith

end Erdos3.LocalConvolution

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ParentControlledMatching
noncomputable section
namespace OAI

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

theorem matchingWidthLoss_outer (rank : ℕ) (P A E T delta c : ℝ) :
    matchingWidthLoss rank P (outerMatchingScaleLoss rank A E T) delta c =
      2 * T + 3 * rank + 2 * A + 2 * E + 2 * P +
        localMomentErrorBudget delta + unbalancedErrorBudget c + 4820 := by
  unfold matchingWidthLoss coordinatedMatchingScaleLoss outerMatchingScaleLoss
  ring

variable {N : ℕ} [NeZero N]

theorem exists_parent_controlled_matching
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular)
    {W A E M P T delta c : ℝ} {scale : ℝ≥0}
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp A) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hM : 0 ≤ M) (hMcap : M ≤ Real.exp P) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hdelta : 0 < delta) (hc : 0 < c) (hc1 : c ≤ 1)
    (hscale : Real.exp (-T) ≤ (scale : ℝ)) :
    let kappa := outerMatchingScale B.rank W (Real.exp (-E)) scale
    let tau := coordinatedMatchingScale B.rank M delta c kappa
    let K := outerMatchingScaleLoss B.rank A E T
    ∃ L S : CyclicBohr.Set N,
      L.frequencies = B.frequencies ∧ S.frequencies = L.frequencies ∧
      L.IsRankRegular ∧ S.IsRankRegular ∧ 0 < L.radius ∧ 0 < S.radius ∧
      L.radius ≤ B.radius / 3 ∧ S.radius ≤ L.radius ∧
      B.radius * Real.exp (-(K + 6)) ≤ L.radius ∧
      B.radius * Real.exp (-matchingWidthLoss B.rank P K delta c) ≤ S.radius ∧
      L.carrier ⊆ (B.ndilate scale).carrier ∧
      S.carrier ⊆ (L.ndilate tau).carrier ∧
      S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M delta)).carrier ∧
      tau + tau ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0) ∧
      M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((tau + tau : ℝ≥0) : ℝ)) ≤ c / 32 ∧
      ∀ a f g : ZMod N → ℝ, (∀ x, |a x| ≤ W) →
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        |bilinearIntegral B.carrier B.carrier a f g -
          parentTruncatedIntegral B.carrier B.carrier L.carrier S.carrier a f g| ≤ Real.exp (-E) := by
  intro kappa tau K
  have hscale0 : 0 < scale := by exact_mod_cast (Real.exp_pos (-T)).trans_le hscale
  obtain ⟨_, hkappaScale, hkappa⟩ := outerMatchingScale_spec B.rank hW (Real.exp_pos (-E)) hscale0
  have hkappaLog := outerMatchingScale_exp_lower B.rank hW hWcap hA hE hT hscale
  have hK : 0 ≤ K := outerMatchingScaleLoss_nonneg B.rank hA hE hT
  obtain ⟨L, S, hLfreq, hSfreq, hLreg, hSreg, hLpos, hSpos, hLwidth, hSwidth,
      hLlower, hSlower, hLB, hSL, hmoment, hsmall, herror, hcompare⟩ :=
    exists_coordinated_bohr_matching B hBpos hB hW (Real.exp_pos (-E)) hM hMcap hP hK
      hdelta hc hc1 kappa hkappa hkappaLog
  refine ⟨L, S, hLfreq, hSfreq, hLreg, hSreg, hLpos, hSpos, hLwidth, hSwidth,
    hLlower, hSlower, ?_, hSL, hmoment, hsmall, herror, hcompare⟩
  apply hLB.trans
  apply CyclicBohr.Set.carrier_ndilate_mono
  exact (div_le_self (show 0 ≤ kappa by positivity) (by norm_num : (1 : ℝ≥0) ≤ 3)).trans hkappaScale

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RefinementMatchingGeometry
noncomputable section
namespace OAI

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_unbalanced_matched_contraction
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    {kappa : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f g : ZMod N → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ L.carrier → f x = 0)
    (hgsupport : ∀ x, x ∉ L.carrier → g x = 0)
    {u v M K c p H : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hmeanf : (𝔼 x ∈ L.carrier, f x) ≤ u) (hmeang : (𝔼 x ∈ L.carrier, g x) ≤ v)
    (hM : 0 < M) (hc : 0 < c) (hc1 : c ≤ 1) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hMcap : M ≤ Real.exp p) (hcapf : ∀ x, f x / u ≤ M) (hcapg : ∀ x, g x / v ≤ M)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ c / 32)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (h : ZMod N → ℝ) (hchoice : h = (fun x => f x / u) ∨ h = (fun x => g x / v))
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier h h) q)
    (hseparation : (1 + c / 4) ^ q ≤ (c / 64) / 2 * (1 + c / 2) ^ q)
    (hcells : ∀ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape S 1 (unbalancedRankExtra c p H)
        (unbalancedMinimumWidth S M c p H q) C →
      (∀ x, cellAverage C.carrier f x / u ≤ K) ∧
        (∀ x, cellAverage C.carrier g x / v ≤ K)) :
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape S 1 (unbalancedRankExtra c p H)
        (unbalancedMinimumWidth S M c p H q) C ∧
      0 < C.radius ∧ C.radius ≤ 1 ∧
      let rho := 1 - c / (128 * (1 + Real.sqrt K) ^ 2)
      3 / 4 ≤ rho ∧ rho < 1 ∧
        (𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
          (matchedFirstCell C.carrier f z * matchedSecondCell C.carrier g z) ^ (1 / 4 : ℝ)) ≤
          rho * (u * v) ^ (1 / 4 : ℝ) := by
  have hkappa₀ : kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0) :=
    le_trans le_self_add hkappa
  have hboundary : 200 * (max L.rank 1 : ℕ) * (kappa : ℝ) * M ^ 2 ≤ c / 64 := by
    have heq : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) =
        4 * (200 * (max L.rank 1 : ℕ) * (kappa : ℝ) * M ^ 2) := by
      rw [NNReal.coe_add]
      ring
    rw [heq] at herror
    linarith
  have hdata : (∀ x, x ∉ L.carrier → h x = 0) ∧ (∀ x, 0 ≤ h x ∧ h x ≤ M) := by
    rcases hchoice with rfl | rfl
    · exact ⟨fun x hx => by dsimp only; rw [hfsupport x hx, zero_div],
        fun x => ⟨div_nonneg (hf x) hu.le, hcapf x⟩⟩
    · exact ⟨fun x hx => by dsimp only; rw [hgsupport x hx, zero_div],
        fun x => ⟨div_nonneg (hg x) hv.le, hcapg x⟩⟩
  obtain ⟨C, hshape, hCpos, hCwidth, hsecond⟩ :=
    exists_unbalanced_admissible_shape L S hL hSpos hSwidth hSreg hSrank hSL hkappa₀
      h hdata.1 hM hc hc1 hp hH hMcap hdata.2 hboundary q hq heven hqp hlarge hseparation
  have hsecond' :
      (1 + c / 16 ≤ 𝔼 x ∈ L.carrier, cellAverage C.carrier (fun y => f y / u) x ^ 2) ∨
      (1 + c / 16 ≤ 𝔼 x ∈ L.carrier, cellAverage C.carrier (fun y => g y / v) x ^ 2) := by
    rcases hchoice with hchoice | hchoice
    · exact Or.inl (by simpa only [hchoice] using hsecond)
    · exact Or.inr (by simpa only [hchoice] using hsecond)
  have hcontraction := bohr_matched_potential_contraction L hL S.carrier C.carrier
    S.carrier_nonempty C.carrier_nonempty hSL hkappa f g hf hg hfsupport hgsupport
    hu hv (show 0 < c / 16 by positivity) (show c / 16 ≤ 1 by linarith)
    hmeanf hmeang hcapg (hcells C hshape).1 (hcells C hshape).2
    (by convert herror using 1; ring) hsecond'
  refine ⟨C, hshape, hCpos, hCwidth, ?_⟩
  have heq : c / 16 / (8 * (1 + Real.sqrt K) ^ 2) =
      c / (128 * (1 + Real.sqrt K) ^ 2) := by
    rw [div_div]
    congr 1
    ring
  simpa only [heq] using hcontraction

end Erdos3.LocalConvolution

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal
open CyclicCrootSisask

variable {N : ℕ} [NeZero N]

theorem exists_small_scale_unbalanced_shape
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    {kappa₀ : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa₀).carrier)
    (hkappa₀ : kappa₀ ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M c p H : ℝ} (hM : 0 < M) (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : 1 ≤ p) (hH : 0 ≤ H) (hcap : M ≤ Real.exp p)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hboundary : 200 * (max L.rank 1 : ℕ) * (kappa₀ : ℝ) * M ^ 2 ≤ c / 64)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier f f) q)
    (hseparation : (1 + c / 4) ^ q ≤ (c / 64) / 2 * (1 + c / 2) ^ q)
    (zeta : ℝ≥0) (hzeta : 0 < zeta) (hzeta1 : zeta ≤ 1) :
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape S zeta (unbalancedRankExtra c p H)
        ((zeta : ℝ) * S.radius * Real.exp (-unbalancedWidthLoss S.rank c p H)) C ∧
      0 < C.radius ∧ C.radius ≤ 1 ∧
      1 + c / 16 ≤ 𝔼 x ∈ L.carrier, cellAverage C.carrier f x ^ 2 := by
  let kappa := localizedAverageScale S.rank (M ^ (2 * q))
    ((1 + c) ^ q - (1 + c / 2) ^ q)
  have hgap : 0 < (1 + c) ^ q - (1 + c / 2) ^ q :=
    lt_of_lt_of_le (by positivity : 0 < c / 2) (unbalanced_power_gap hc hq)
  have hkappa : 0 < kappa := (localizedAverageScale_spec S.rank
    (pow_nonneg hM.le _) hgap).1
  have hkappa1 : kappa ≤ 1 := localizedAverageScale_le_one S.rank
    (pow_nonneg hM.le _) hgap
  have hscale : zeta * kappa ≤ kappa := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hzeta1 (show 0 ≤ kappa by positivity)
  have hsmall : zeta * kappa ≤ zeta := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hkappa1 (show 0 ≤ zeta by positivity)
  obtain ⟨C, hCreg, hCpos, hCwidth, _, hCS, hrank, hwidth, hsecond⟩ :=
    exists_unbalanced_bohr_second_moment_at_scale L S hL hSpos hSwidth hSreg hSrank
      hSL hkappa₀ f hsupport hM hc hc1 hp hH hcap hf hboundary q hq heven hqp
      hlarge hseparation (zeta * kappa) (mul_pos hzeta hkappa) hscale
  have hbound : C.rank ≤ S.rank + unbalancedRankExtra c p H := by
    have hceil := Nat.le_ceil
      (almostPeriodicityWidthConstant (c / 64) * (1 + (3 * H + 1) * p ^ 2) ^ 4)
    have hreal : (C.rank : ℝ) ≤ (S.rank : ℝ) + (unbalancedRankExtra c p H : ℝ) :=
      hrank.trans (add_le_add le_rfl hceil)
    exact_mod_cast hreal
  have hσ := localizedAverageScale_antitone_rank (sq_nonneg M)
    (show 0 ≤ c / 64 by positivity) hbound
  have hσR : (localizedAverageScale (S.rank + unbalancedRankExtra c p H) (M ^ 2) (c / 64) : ℝ) ≤
      (localizedAverageScale C.rank (M ^ 2) (c / 64) : ℝ) := by exact_mod_cast hσ
  have hminimum : (zeta : ℝ) * unbalancedMinimumWidth S M c p H q ≤ C.radius := by
    apply le_trans _ hwidth
    rw [NNReal.coe_mul]
    unfold unbalancedMinimumWidth
    dsimp only [kappa]
    calc
      _ = ((zeta : ℝ) * (localizedAverageScale S.rank (M ^ (2 * q))
          ((1 + c) ^ q - (1 + c / 2) ^ q) : ℝ)) *
          (localizedAverageScale (S.rank + unbalancedRankExtra c p H) (M ^ 2) (c / 64) : ℝ) *
          S.radius / 8 * Real.exp (-(almostPeriodicityWidthConstant (c / 64) *
            (1 + (3 * H + 1) * p ^ 2 + Real.log (2 + S.rank)))) := by ring
      _ ≤ _ := by gcongr
  refine ⟨C, ⟨hCreg, hCS.trans (CyclicBohr.Set.carrier_ndilate_mono hsmall),
    hbound, ?_⟩, hCpos, hCwidth, hsecond⟩
  have h := mul_le_mul_of_nonneg_left
    (unbalancedMinimumWidth_exp_lower S hM.le hc hc1 hp hH hcap hq hqp) zeta.coe_nonneg
  simpa only [← mul_assoc] using h.trans hminimum

end Erdos3.LocalConvolution

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_small_scale_unbalanced_contraction
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    {kappa : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f g : ZMod N → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ L.carrier → f x = 0)
    (hgsupport : ∀ x, x ∉ L.carrier → g x = 0)
    {u v M K c p H : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hmeanf : (𝔼 x ∈ L.carrier, f x) ≤ u) (hmeang : (𝔼 x ∈ L.carrier, g x) ≤ v)
    (hM : 0 < M) (hc : 0 < c) (hc1 : c ≤ 1) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hMcap : M ≤ Real.exp p) (hcapf : ∀ x, f x / u ≤ M) (hcapg : ∀ x, g x / v ≤ M)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ c / 32)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (h : ZMod N → ℝ) (hchoice : h = (fun x => f x / u) ∨ h = (fun x => g x / v))
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier h h) q)
    (hseparation : (1 + c / 4) ^ q ≤ (c / 64) / 2 * (1 + c / 2) ^ q)
    (zeta : ℝ≥0) (hzeta : 0 < zeta) (hzeta1 : zeta ≤ 1)
    (hcells : ∀ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape S zeta (unbalancedRankExtra c p H)
        ((zeta : ℝ) * S.radius * Real.exp (-unbalancedWidthLoss S.rank c p H)) C →
      (∀ x, cellAverage C.carrier f x / u ≤ K) ∧
        (∀ x, cellAverage C.carrier g x / v ≤ K)) :
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape S zeta (unbalancedRankExtra c p H)
        ((zeta : ℝ) * S.radius * Real.exp (-unbalancedWidthLoss S.rank c p H)) C ∧
      0 < C.radius ∧ C.radius ≤ 1 ∧
      let rho := 1 - c / (128 * (1 + Real.sqrt K) ^ 2)
      3 / 4 ≤ rho ∧ rho < 1 ∧
        (𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
          (matchedFirstCell C.carrier f z * matchedSecondCell C.carrier g z) ^ (1 / 4 : ℝ)) ≤
          rho * (u * v) ^ (1 / 4 : ℝ) := by
  have hkappa₀ : kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0) :=
    le_trans le_self_add hkappa
  have hboundary : 200 * (max L.rank 1 : ℕ) * (kappa : ℝ) * M ^ 2 ≤ c / 64 := by
    have heq : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) =
        4 * (200 * (max L.rank 1 : ℕ) * (kappa : ℝ) * M ^ 2) := by
      rw [NNReal.coe_add]
      ring
    rw [heq] at herror
    linarith
  have hdata : (∀ x, x ∉ L.carrier → h x = 0) ∧ (∀ x, 0 ≤ h x ∧ h x ≤ M) := by
    rcases hchoice with rfl | rfl
    · exact ⟨fun x hx => by dsimp only; rw [hfsupport x hx, zero_div],
        fun x => ⟨div_nonneg (hf x) hu.le, hcapf x⟩⟩
    · exact ⟨fun x hx => by dsimp only; rw [hgsupport x hx, zero_div],
        fun x => ⟨div_nonneg (hg x) hv.le, hcapg x⟩⟩
  obtain ⟨C, hshape, hCpos, hCwidth, hsecond⟩ :=
    exists_small_scale_unbalanced_shape L S hL hSpos hSwidth hSreg hSrank hSL hkappa₀
      h hdata.1 hM hc hc1 hp hH hMcap hdata.2 hboundary q hq heven hqp hlarge hseparation
      zeta hzeta hzeta1
  have hsecond' :
      (1 + c / 16 ≤ 𝔼 x ∈ L.carrier, cellAverage C.carrier (fun y => f y / u) x ^ 2) ∨
      (1 + c / 16 ≤ 𝔼 x ∈ L.carrier, cellAverage C.carrier (fun y => g y / v) x ^ 2) := by
    rcases hchoice with hchoice | hchoice
    · exact Or.inl (by simpa only [hchoice] using hsecond)
    · exact Or.inr (by simpa only [hchoice] using hsecond)
  have hcontraction := bohr_matched_potential_contraction L hL S.carrier C.carrier
    S.carrier_nonempty C.carrier_nonempty hSL hkappa f g hf hg hfsupport hgsupport
    hu hv (show 0 < c / 16 by positivity) (show c / 16 ≤ 1 by linarith)
    hmeanf hmeang hcapg (hcells C hshape).1 (hcells C hshape).2
    (by convert herror using 1; ring) hsecond'
  refine ⟨C, hshape, hCpos, hCwidth, ?_⟩
  have heq : c / 16 / (8 * (1 + Real.sqrt K) ^ 2) =
      c / (128 * (1 + Real.sqrt K) ^ 2) := by
    rw [div_div]
    congr 1
    ring
  simpa only [heq] using hcontraction

end Erdos3.LocalConvolution

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem unbalanced_shape_to_uniform
    (S C : CyclicBohr.Set N) {M c p H : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hcap : M ≤ Real.exp p) {q : ℕ} (hq : 0 < q) (hqp : (q : ℝ) ≤ H * p)
    (hshape : Peeling.admissibleBohrShape S 1 (unbalancedRankExtra c p H)
      (unbalancedMinimumWidth S M c p H q) C) :
    Peeling.admissibleBohrShape S 1 (unbalancedRankExtra c p H)
      (S.radius * Real.exp (-unbalancedWidthLoss S.rank c p H)) C :=
  ⟨hshape.1, hshape.2.1, hshape.2.2.1,
    (unbalancedMinimumWidth_exp_lower S hM hc hc1 hp hH hcap hq hqp).trans hshape.2.2.2⟩

theorem exists_uniform_unbalanced_matched_contraction
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    {kappa : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f g : ZMod N → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ L.carrier → f x = 0)
    (hgsupport : ∀ x, x ∉ L.carrier → g x = 0)
    {u v M K c p H : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hmeanf : (𝔼 x ∈ L.carrier, f x) ≤ u) (hmeang : (𝔼 x ∈ L.carrier, g x) ≤ v)
    (hM : 0 < M) (hc : 0 < c) (hc1 : c ≤ 1) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hMcap : M ≤ Real.exp p) (hcapf : ∀ x, f x / u ≤ M) (hcapg : ∀ x, g x / v ≤ M)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ c / 32)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (h : ZMod N → ℝ) (hchoice : h = (fun x => f x / u) ∨ h = (fun x => g x / v))
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier h h) q)
    (hseparation : (1 + c / 4) ^ q ≤ (c / 64) / 2 * (1 + c / 2) ^ q)
    (hcells : ∀ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape S 1 (unbalancedRankExtra c p H)
        (S.radius * Real.exp (-unbalancedWidthLoss S.rank c p H)) C →
      (∀ x, cellAverage C.carrier f x / u ≤ K) ∧
        (∀ x, cellAverage C.carrier g x / v ≤ K)) :
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape S 1 (unbalancedRankExtra c p H)
        (S.radius * Real.exp (-unbalancedWidthLoss S.rank c p H)) C ∧
      0 < C.radius ∧ C.radius ≤ 1 ∧
      let rho := 1 - c / (128 * (1 + Real.sqrt K) ^ 2)
      3 / 4 ≤ rho ∧ rho < 1 ∧
        (𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
          (matchedFirstCell C.carrier f z * matchedSecondCell C.carrier g z) ^ (1 / 4 : ℝ)) ≤
          rho * (u * v) ^ (1 / 4 : ℝ) := by
  have hconvert (C : CyclicBohr.Set N) :=
    unbalanced_shape_to_uniform S C hM.le hc hc1 hp hH hMcap hq hqp
  obtain ⟨C, hshape, hCpos, hCwidth, hcontraction⟩ :=
    exists_unbalanced_matched_contraction L S hL hSpos hSwidth hSreg hSrank hSL hkappa
      f g hf hg hfsupport hgsupport hu hv hmeanf hmeang hM hc hc1 hp hH hMcap hcapf hcapg
      herror q hq heven hqp h hchoice hlarge hseparation
      (fun C hC => hcells C (hconvert C hC))
  exact ⟨C, hconvert C hshape, hCpos, hCwidth, hcontraction⟩

end Erdos3.LocalConvolution

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

noncomputable def unbalancedReturnWidthLoss (rank : ℕ) (c p H A E : ℝ) : ℝ :=
  (rank : ℝ) + A + E + 1602 + unbalancedWidthLoss rank c p H

theorem unbalanced_return_width_lower {N : ℕ} [NeZero N]
    (S : CyclicBohr.Set N) (c p H : ℝ) {W A E : ℝ}
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp A) (hA : 0 ≤ A) (hE : 0 ≤ E) :
    S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H A E) ≤
      (CellRefinement.independentReturnScale S.rank W (Real.exp (-E)) : ℝ) * S.radius *
        Real.exp (-unbalancedWidthLoss S.rank c p H) := by
  have h := CellRefinement.independentReturnScale_exp_lower S.rank hW hWcap hA hE
  calc
    _ = Real.exp (-((S.rank : ℝ) + A + E + 1602)) * S.radius *
        Real.exp (-unbalancedWidthLoss S.rank c p H) := by
      unfold unbalancedReturnWidthLoss
      rw [neg_add, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h S.radius_nonneg) (Real.exp_nonneg _)

variable {N : ℕ} [NeZero N]

theorem exists_unbalanced_independent_refinement
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    (hfreq : S.frequencies = L.frequencies) (hwidth : S.radius ≤ L.radius)
    {kappa : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f g : ZMod N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hfsupport : ∀ x, x ∉ L.carrier → f x = 0)
    (hgsupport : ∀ x, x ∉ L.carrier → g x = 0)
    {u v M K c p H : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hmeanf : (𝔼 x ∈ L.carrier, f x) ≤ u) (hmeang : (𝔼 x ∈ L.carrier, g x) ≤ v)
    (hM : 0 < M) (hc : 0 < c) (hc1 : c ≤ 1) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hMcap : M ≤ Real.exp p) (hcapf : ∀ x, f x / u ≤ M) (hcapg : ∀ x, g x / v ≤ M)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ c / 32)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (h : ZMod N → ℝ) (hchoice : h = (fun x => f x / u) ∨ h = (fun x => g x / v))
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier h h) q)
    (hseparation : (1 + c / 4) ^ q ≤ (c / 64) / 2 * (1 + c / 2) ^ q)
    {W A E : ℝ} (hW : 0 ≤ W) (hWcap : W ≤ Real.exp A) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hcells : ∀ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape S (CellRefinement.independentReturnScale S.rank W (Real.exp (-E))) (unbalancedRankExtra c p H)
        (S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H A E)) C →
      (∀ x, cellAverage C.carrier f x / u ≤ K) ∧
        (∀ x, cellAverage C.carrier g x / v ≤ K)) :
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape S (CellRefinement.independentReturnScale S.rank W (Real.exp (-E))) (unbalancedRankExtra c p H)
        (S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H A E)) C ∧
      0 < C.radius ∧ C.radius ≤ 1 ∧
      (let rho := 1 - c / (128 * (1 + Real.sqrt K) ^ 2)
      3 / 4 ≤ rho ∧ rho < 1 ∧
        (𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
          (matchedFirstCell C.carrier f z * matchedSecondCell C.carrier g z) ^ (1 / 4 : ℝ)) ≤
          rho * (u * v) ^ (1 / 4 : ℝ)) ∧
      ∀ a : ZMod N → ℝ, (∀ x, |a x| ≤ W) →
        |(𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
            CellRefinement.bilinearIntegral (C.carrier.image (fun t => z.1 + t))
              (C.carrier.image (fun t => (-z.1 + z.2.1 + z.2.2) + t)) a f g) -
          CellRefinement.matchedIntegral L.carrier S.carrier a f g| ≤ Real.exp (-E) := by
  let zeta := CellRefinement.independentReturnScale S.rank W (Real.exp (-E))
  obtain ⟨hzeta, hzeta1, _, _⟩ := CellRefinement.independentReturnScale_spec S.rank hW
    (Real.exp_pos (-E))
  have hconvert (C : CyclicBohr.Set N)
      (hshape : Peeling.admissibleBohrShape S zeta (unbalancedRankExtra c p H)
        ((zeta : ℝ) * S.radius * Real.exp (-unbalancedWidthLoss S.rank c p H)) C) :
      Peeling.admissibleBohrShape S zeta (unbalancedRankExtra c p H)
        (S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H A E)) C :=
    ⟨hshape.1, hshape.2.1, hshape.2.2.1,
      (unbalanced_return_width_lower S c p H hW hWcap hA hE).trans hshape.2.2.2⟩
  obtain ⟨C, hshape, hCpos, hCwidth, hcontraction⟩ :=
    exists_small_scale_unbalanced_contraction L S hL hSpos hSwidth hSreg hSrank hSL hkappa
      f g (fun x => (hf x).1) (fun x => (hg x).1) hfsupport hgsupport hu hv hmeanf hmeang
      hM hc hc1 hp hH hMcap hcapf hcapg herror q hq heven hqp h hchoice hlarge hseparation
      zeta hzeta hzeta1 (fun C hC => hcells C (hconvert C hC))
  refine ⟨C, hconvert C hshape, hCpos, hCwidth, hcontraction, ?_⟩
  intro a ha
  exact CellRefinement.bohr_matched_independent_at_return_scale L S hL hSreg hfreq hwidth
    C.carrier C.carrier_nonempty a f g hW (Real.exp_pos (-E)) hshape.2.1 ha hf hg

end Erdos3.LocalConvolution

end

section

namespace Erdos3.Peeling

open scoped NNReal

variable {N : ℕ} [NeZero N]

theorem admissibleBohrShape_transfer
    {B S C : CyclicBohr.Set N} {scaleB scaleS : ℝ≥0}
    {extraB extraS : ℕ} {widthB widthS : ℝ}
    (hsub : (S.ndilate scaleS).carrier ⊆ (B.ndilate scaleB).carrier)
    (hrank : S.rank + extraS ≤ B.rank + extraB) (hwidth : widthB ≤ widthS)
    (hC : admissibleBohrShape S scaleS extraS widthS C) :
    admissibleBohrShape B scaleB extraB widthB C :=
  ⟨hC.1, hC.2.1.trans hsub, hC.2.2.1.trans hrank, hwidth.trans hC.2.2.2⟩

theorem uniform_unbalanced_shape_in_parent
    {B S C : CyclicBohr.Set N} {scale : ℝ≥0} {extra : ℕ} {minimumWidth c p H : ℝ}
    (hsub : S.carrier ⊆ (B.ndilate scale).carrier)
    (hrank : S.rank + LocalConvolution.unbalancedRankExtra c p H ≤ B.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-LocalConvolution.unbalancedWidthLoss S.rank c p H))
    (hC : admissibleBohrShape S 1 (LocalConvolution.unbalancedRankExtra c p H)
      (S.radius * Real.exp (-LocalConvolution.unbalancedWidthLoss S.rank c p H)) C) :
    admissibleBohrShape B scale extra minimumWidth C :=
  admissibleBohrShape_transfer
    (by simpa only [CyclicBohr.Set.ndilate_one] using hsub) hrank hwidth hC

theorem normalized_local_caps_from_parent
    {B S : CyclicBohr.Set N} {scale : ℝ≥0} {extra : ℕ} {minimumWidth c p H : ℝ}
    (hsub : S.carrier ⊆ (B.ndilate scale).carrier)
    (hrank : S.rank + LocalConvolution.unbalancedRankExtra c p H ≤ B.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-LocalConvolution.unbalancedWidthLoss S.rank c p H))
    (f F : ZMod N → ℝ) (x : ZMod N) (hF : ∀ r, F r ≤ f (x + r))
    {u u₀ c₀ K : ℝ} (hu : 0 < u) (hc₀ : 0 < c₀) (hK : 0 ≤ K) (hlower : c₀ * u ≤ u₀)
    (hparent : ∀ C, admissibleBohrShape B scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier f z ≤ K * u) :
    ∀ C, admissibleBohrShape S 1 (LocalConvolution.unbalancedRankExtra c p H)
      (S.radius * Real.exp (-LocalConvolution.unbalancedWidthLoss S.rank c p H)) C →
      ∀ z, cellAverage C.carrier F z / u₀ ≤ K / c₀ := by
  intro C hC z
  exact normalized_local_cell_cap C.carrier f F x hF hu hc₀ hK hlower
    (hparent C (uniform_unbalanced_shape_in_parent hsub hrank hwidth hC)) z

end Erdos3.Peeling

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_parent_unbalanced_contraction
    (B L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    {kappa scale : ℝ≥0} {extra : ℕ} {minimumWidth c p H : ℝ}
    (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hSB : S.carrier ⊆ (B.ndilate scale).carrier)
    (hrank : S.rank + unbalancedRankExtra c p H ≤ B.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-unbalancedWidthLoss S.rank c p H))
    (F G f g : ZMod N → ℝ) (x y : ZMod N)
    (hdomf : ∀ r, f r ≤ F (x + r)) (hdomg : ∀ r, g r ≤ G (y + r))
    (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r)
    (hfsupport : ∀ r, r ∉ L.carrier → f r = 0)
    (hgsupport : ∀ r, r ∉ L.carrier → g r = 0)
    {U V u v M K c₀ : ℝ} (hU : 0 < U) (hV : 0 < V) (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (hlowerf : c₀ * U ≤ u) (hlowerg : c₀ * V ≤ v)
    (hmeanf : (𝔼 r ∈ L.carrier, f r) ≤ u) (hmeang : (𝔼 r ∈ L.carrier, g r) ≤ v)
    (hparentF : ∀ C, Peeling.admissibleBohrShape B scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier F z ≤ K * U)
    (hparentG : ∀ C, Peeling.admissibleBohrShape B scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier G z ≤ K * V)
    (hM : 0 < M) (hc : 0 < c) (hc1 : c ≤ 1) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hMcap : M ≤ Real.exp p) (hcapf : ∀ r, f r / u ≤ M) (hcapg : ∀ r, g r / v ≤ M)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ c / 32)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (h : ZMod N → ℝ) (hchoice : h = (fun r => f r / u) ∨ h = (fun r => g r / v))
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier h h) q)
    (hseparation : (1 + c / 4) ^ q ≤ (c / 64) / 2 * (1 + c / 2) ^ q) :
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape B scale extra minimumWidth C ∧
      Peeling.admissibleBohrShape S 1 (unbalancedRankExtra c p H)
        (S.radius * Real.exp (-unbalancedWidthLoss S.rank c p H)) C ∧
      0 < C.radius ∧ C.radius ≤ 1 ∧
      let rho := 1 - c / (128 * (1 + Real.sqrt (K / c₀)) ^ 2)
      3 / 4 ≤ rho ∧ rho < 1 ∧
        (𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
          (matchedFirstCell C.carrier f z * matchedSecondCell C.carrier g z) ^ (1 / 4 : ℝ)) ≤
          rho * (u * v) ^ (1 / 4 : ℝ) := by
  have hu : 0 < u := (mul_pos hc₀ hU).trans_le hlowerf
  have hv : 0 < v := (mul_pos hc₀ hV).trans_le hlowerg
  have hcellsf := Peeling.normalized_local_caps_from_parent hSB hrank hwidth
    F f x hdomf hU hc₀ hK hlowerf hparentF
  have hcellsg := Peeling.normalized_local_caps_from_parent hSB hrank hwidth
    G g y hdomg hV hc₀ hK hlowerg hparentG
  obtain ⟨C, hshape, hCpos, hCwidth, hcontraction⟩ :=
    exists_uniform_unbalanced_matched_contraction L S hL hSpos hSwidth hSreg hSrank hSL hkappa
      f g hf hg hfsupport hgsupport hu hv hmeanf hmeang hM hc hc1 hp hH hMcap hcapf hcapg
      herror q hq heven hqp h hchoice hlarge hseparation
      (fun C hC => ⟨hcellsf C hC, hcellsg C hC⟩)
  exact ⟨C, Peeling.uniform_unbalanced_shape_in_parent hSB hrank hwidth hshape,
    hshape, hCpos, hCwidth, hcontraction⟩

end Erdos3.LocalConvolution

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_parent_unbalanced_independent_refinement
    (B L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    (hfreq : S.frequencies = L.frequencies) (hlocalWidth : S.radius ≤ L.radius)
    {kappa scale : ℝ≥0} {extra : ℕ} {minimumWidth c p H W A E : ℝ}
    (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hSB : S.carrier ⊆ (B.ndilate scale).carrier)
    (hrank : S.rank + unbalancedRankExtra c p H ≤ B.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H A E))
    (F G f g : ZMod N → ℝ) (x y : ZMod N)
    (hdomf : ∀ r, f r ≤ F (x + r)) (hdomg : ∀ r, g r ≤ G (y + r))
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1)
    (hfsupport : ∀ r, r ∉ L.carrier → f r = 0)
    (hgsupport : ∀ r, r ∉ L.carrier → g r = 0)
    {U V u v M K c₀ : ℝ} (hU : 0 < U) (hV : 0 < V) (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (hlowerf : c₀ * U ≤ u) (hlowerg : c₀ * V ≤ v)
    (hmeanf : (𝔼 r ∈ L.carrier, f r) ≤ u) (hmeang : (𝔼 r ∈ L.carrier, g r) ≤ v)
    (hparentF : ∀ C, Peeling.admissibleBohrShape B scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier F z ≤ K * U)
    (hparentG : ∀ C, Peeling.admissibleBohrShape B scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier G z ≤ K * V)
    (hM : 0 < M) (hc : 0 < c) (hc1 : c ≤ 1) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hMcap : M ≤ Real.exp p) (hcapf : ∀ r, f r / u ≤ M) (hcapg : ∀ r, g r / v ≤ M)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ c / 32)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (h : ZMod N → ℝ) (hchoice : h = (fun r => f r / u) ∨ h = (fun r => g r / v))
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier h h) q)
    (hseparation : (1 + c / 4) ^ q ≤ (c / 64) / 2 * (1 + c / 2) ^ q)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp A) (hA : 0 ≤ A) (hE : 0 ≤ E) :
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape B scale extra minimumWidth C ∧
      Peeling.admissibleBohrShape S
        (CellRefinement.independentReturnScale S.rank W (Real.exp (-E))) (unbalancedRankExtra c p H)
        (S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H A E)) C ∧
      0 < C.radius ∧ C.radius ≤ 1 ∧
      (let rho := 1 - c / (128 * (1 + Real.sqrt (K / c₀)) ^ 2)
      3 / 4 ≤ rho ∧ rho < 1 ∧
        (𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
          (matchedFirstCell C.carrier f z * matchedSecondCell C.carrier g z) ^ (1 / 4 : ℝ)) ≤
          rho * (u * v) ^ (1 / 4 : ℝ)) ∧
      ∀ a : ZMod N → ℝ, (∀ r, |a r| ≤ W) →
        |(𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
            CellRefinement.bilinearIntegral (C.carrier.image (fun t => z.1 + t))
              (C.carrier.image (fun t => (-z.1 + z.2.1 + z.2.2) + t)) a f g) -
          CellRefinement.matchedIntegral L.carrier S.carrier a f g| ≤ Real.exp (-E) := by
  have hu : 0 < u := (mul_pos hc₀ hU).trans_le hlowerf
  have hv : 0 < v := (mul_pos hc₀ hV).trans_le hlowerg
  let zeta := CellRefinement.independentReturnScale S.rank W (Real.exp (-E))
  have hzeta1 : zeta ≤ 1 :=
    (CellRefinement.independentReturnScale_spec S.rank hW (Real.exp_pos (-E))).2.1
  have hsub : (S.ndilate zeta).carrier ⊆ (B.ndilate scale).carrier := by
    have h := CyclicBohr.Set.carrier_ndilate_mono (B := S) hzeta1
    rw [CyclicBohr.Set.ndilate_one] at h
    exact h.trans hSB
  have hconvert (C : CyclicBohr.Set N)
      (hC : Peeling.admissibleBohrShape S zeta (unbalancedRankExtra c p H)
        (S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H A E)) C) :
      Peeling.admissibleBohrShape B scale extra minimumWidth C :=
    Peeling.admissibleBohrShape_transfer hsub hrank hwidth hC
  have hcells (C : CyclicBohr.Set N)
      (hC : Peeling.admissibleBohrShape S zeta (unbalancedRankExtra c p H)
        (S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H A E)) C) :
      (∀ r, cellAverage C.carrier f r / u ≤ K / c₀) ∧
        (∀ r, cellAverage C.carrier g r / v ≤ K / c₀) := by
    exact ⟨fun r => normalized_local_cell_cap C.carrier F f x hdomf hU hc₀ hK hlowerf
        (hparentF C (hconvert C hC)) r,
      fun r => normalized_local_cell_cap C.carrier G g y hdomg hV hc₀ hK hlowerg
        (hparentG C (hconvert C hC)) r⟩
  obtain ⟨C, hshape, hCpos, hCwidth, hcontraction, hintegral⟩ :=
    exists_unbalanced_independent_refinement L S hL hSpos hSwidth hSreg hSrank hfreq hlocalWidth
      hSL hkappa f g hf hg hfsupport hgsupport hu hv hmeanf hmeang hM hc hc1 hp hH
      hMcap hcapf hcapg herror q hq heven hqp h hchoice hlarge hseparation hW hWcap hA hE hcells
  exact ⟨C, hconvert C hshape, hshape, hCpos, hCwidth, hcontraction, hintegral⟩

end Erdos3.LocalConvolution

end

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

noncomputable def refinementMatchingWidthLoss (rank : ℕ) (p H Q E J T delta : ℝ) : ℝ :=
  matchingWidthLoss rank p (outerMatchingScaleLoss rank Q E T) delta (localMomentGain delta) +
    unbalancedReturnWidthLoss rank (localMomentGain delta) p H Q J

variable {N : ℕ} [NeZero N]

theorem exists_refinement_matching_geometry
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular)
    (hBwidth : B.radius ≤ 2) (hBrank : 1 ≤ B.rank)
    {W Q E M p H J T R delta : ℝ} {scale : ℝ≥0}
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (hM : 0 ≤ M) (hMcap : M ≤ Real.exp p) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hJ : 0 ≤ J) (hT : 0 ≤ T) (hR : 0 ≤ R) (hdelta : 0 < delta)
    (hBwide : Real.exp (-R) ≤ B.radius) (hscale : Real.exp (-T) ≤ (scale : ℝ)) :
    let c := localMomentGain delta
    let kappa := outerMatchingScale B.rank W (Real.exp (-E)) scale
    let tau := coordinatedMatchingScale B.rank M delta c kappa
    let D := matchingWidthLoss B.rank p (outerMatchingScaleLoss B.rank Q E T) delta c
    let w := B.radius * Real.exp (-refinementMatchingWidthLoss B.rank p H Q E J T delta)
    0 ≤ R + D ∧ ∃ L S : CyclicBohr.Set N,
      L.frequencies = B.frequencies ∧ S.frequencies = L.frequencies ∧
      L.IsRankRegular ∧ S.IsRankRegular ∧ 0 < L.radius ∧ 0 < S.radius ∧
      S.radius ≤ L.radius ∧ S.radius ≤ 1 ∧ 1 ≤ S.rank ∧
      Peeling.admissibleBohrShape B scale (unbalancedRankExtra c p H) w L ∧
      S.carrier ⊆ (B.ndilate scale).carrier ∧
      S.rank + unbalancedRankExtra c p H ≤ B.rank + unbalancedRankExtra c p H ∧
      w ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H Q J) ∧
      Real.exp (-(R + D)) ≤ S.radius ∧
      S.carrier ⊆ (L.ndilate tau).carrier ∧
      S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M delta)).carrier ∧
      tau + tau ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0) ∧
      M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((tau + tau : ℝ≥0) : ℝ)) ≤ c / 32 ∧
      ∀ a f g : ZMod N → ℝ, (∀ x, |a x| ≤ W) →
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        |bilinearIntegral B.carrier B.carrier a f g -
          parentTruncatedIntegral B.carrier B.carrier L.carrier S.carrier a f g| ≤ Real.exp (-E) := by
  intro c kappa tau D w
  have hc : 0 < c := localMomentGain_pos delta
  have hc1 : c ≤ 1 := (localMomentGain_le_half delta).trans (by norm_num)
  have hp0 : 0 ≤ p := by linarith
  have hK := outerMatchingScaleLoss_nonneg B.rank hQ hE hT
  have hD : 0 ≤ D := matchingWidthLoss_nonneg B.rank hp0 hK hdelta hc hc1
  refine ⟨add_nonneg hR hD, ?_⟩
  obtain ⟨L, S, hLfreq, hSfreq, hLreg, hSreg, hLpos, hSpos,
      hLwidth, hSwidth, hLlower, hSlower, hLB, hSL, hmoment, hsmall, herror, hcompare⟩ :=
    exists_parent_controlled_matching B hBpos hB hW hWcap hQ hE hM hMcap hp0 hT
      hdelta hc hc1 hscale
  have hLrank : L.rank = B.rank := congrArg Finset.card hLfreq
  have hSrank : S.rank = B.rank := congrArg Finset.card (hSfreq.trans hLfreq)
  have hSLbase : S.carrier ⊆ L.carrier := by
    apply CyclicBohr.Set.carrier_mono
    · rw [hSfreq]
    · exact hSwidth
  have hU : 0 ≤ unbalancedReturnWidthLoss B.rank c p H Q J := by
    have h := unbalancedWidthLoss_nonneg B.rank hc hc1 hp0 hH
    unfold unbalancedReturnWidthLoss
    positivity
  have hDlarge : outerMatchingScaleLoss B.rank Q E T + 6 ≤ D := by
    have hEd := (localMomentErrorBudget_spec hdelta).1
    have hEc := (unbalancedErrorBudget_spec hc hc1).1
    have hrank : (0 : ℝ) ≤ B.rank := Nat.cast_nonneg B.rank
    change _ ≤ matchingWidthLoss B.rank p (outerMatchingScaleLoss B.rank Q E T) delta c
    unfold matchingWidthLoss coordinatedMatchingScaleLoss
    linarith
  have hLminimum : w ≤ L.radius := by
    apply le_trans _ hLlower
    apply mul_le_mul_of_nonneg_left _ B.radius_nonneg
    apply Real.exp_le_exp.mpr
    change -(D + unbalancedReturnWidthLoss B.rank c p H Q J) ≤
      -(outerMatchingScaleLoss B.rank Q E T + 6)
    linarith
  have hsuccessorWidth : w ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H Q J) := by
    rw [hSrank]
    calc
      _ = (B.radius * Real.exp (-D)) * Real.exp (-unbalancedReturnWidthLoss B.rank c p H Q J) := by
        change B.radius * Real.exp (-(D + unbalancedReturnWidthLoss B.rank c p H Q J)) = _
        rw [neg_add, Real.exp_add, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hSlower (Real.exp_nonneg _)
  have hSwide : Real.exp (-(R + D)) ≤ S.radius := by
    calc
      _ = Real.exp (-R) * Real.exp (-D) := by rw [neg_add, Real.exp_add]
      _ ≤ B.radius * Real.exp (-D) := mul_le_mul_of_nonneg_right hBwide (Real.exp_nonneg _)
      _ ≤ _ := hSlower
  refine ⟨L, S, hLfreq, hSfreq, hLreg, hSreg, hLpos, hSpos, hSwidth,
    hSwidth.trans (by linarith), ?_, ⟨hLreg, hLB, ?_, hLminimum⟩,
    hSLbase.trans hLB, ?_, hsuccessorWidth, hSwide, hSL, hmoment, hsmall, herror, hcompare⟩
  · simpa only [hSrank] using hBrank
  · rw [hLrank]
    omega
  · rw [hSrank]

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ReturnShapeWidthBudget
noncomputable section
namespace OAI

section

namespace Erdos3.LocalConvolution

open CyclicCrootSisask

theorem two_le_unbalancedWidthLoss (rank : ℕ) {c p H : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hp : 0 ≤ p) (hH : 0 ≤ H) :
    2 ≤ unbalancedWidthLoss rank c p H := by
  have hE := (unbalancedErrorBudget_spec hc hc1).1
  have hK := (almostPeriodicityWidthConstant_pos (show 0 < c / 64 by positivity)).le
  have hlog : 0 ≤ Real.log (2 + (rank : ℝ)) :=
    Real.log_nonneg (by have hrank : (0 : ℝ) ≤ rank := Nat.cast_nonneg rank; linarith)
  have hrest : 0 ≤ (rank : ℝ) + 2 * H * p ^ 2 + unbalancedErrorBudget c +
      (((rank + unbalancedRankExtra c p H : ℕ) : ℝ) + 2 * p + unbalancedErrorBudget c) +
      almostPeriodicityWidthConstant (c / 64) *
        (1 + (3 * H + 1) * p ^ 2 + Real.log (2 + rank)) := by positivity
  unfold unbalancedWidthLoss
  linarith

theorem unbalanced_return_width_le_regular_return {N : ℕ} [NeZero N]
    (S : CyclicBohr.Set N) {c p H W Q E : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hp : 0 ≤ p) (hH : 0 ≤ H)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E) :
    S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H Q E) ≤
      (CellRefinement.independentReturnScale S.rank W (Real.exp (-E)) : ℝ) * S.radius / 2 := by
  have hscale := CellRefinement.independentReturnScale_exp_lower S.rank hW hWcap hQ hE
  have htwo : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    have h : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) h
  have hloss : Real.exp (-unbalancedWidthLoss S.rank c p H) ≤ 1 / 2 :=
    (Real.exp_le_exp.mpr (neg_le_neg (two_le_unbalancedWidthLoss S.rank hc hc1 hp hH))).trans htwo
  have hS := S.radius_nonneg
  calc
    _ = Real.exp (-((S.rank : ℝ) + Q + E + 1602)) * S.radius *
        Real.exp (-unbalancedWidthLoss S.rank c p H) := by
      unfold unbalancedReturnWidthLoss
      rw [neg_add, Real.exp_add]
      ring
    _ ≤ (CellRefinement.independentReturnScale S.rank W (Real.exp (-E)) : ℝ) * S.radius * (1 / 2) := by
      gcongr
    _ = _ := by ring

end Erdos3.LocalConvolution

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.OneDimensionalBox
noncomputable section
namespace OAI

section

namespace Erdos3

def scalarPiOneEquiv (A : Type*) [AddCommGroup A] : A ≃+ (Fin 1 → A) where
  toFun a _ := a
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by
    funext i
    exact congrArg f (Subsingleton.elim _ _)
  map_add' _ _ := rfl

theorem oneDimensionalBox_eq_image (a : ℤ) (L : ℕ) :
    translatedIntegerBox (fun _ : Fin 1 => a) (fun _ => L) =
      (Finset.Ico a (a + L)).image (scalarPiOneEquiv ℤ) := by
  ext x
  rw [mem_translatedIntegerBox, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨x 0, Finset.mem_Ico.mpr (hx 0), ?_⟩
    exact (scalarPiOneEquiv ℤ).apply_symm_apply x
  · rintro ⟨y, hy, rfl⟩ i
    exact Finset.mem_Ico.mp hy

theorem oneDimensionalBox_norm (j : ℕ) (a : ℤ) (L : ℕ) (f : (Fin 1 → ℤ) → ℂ) :
    finiteSupportGowersNorm j (translatedIntegerBox (fun _ : Fin 1 => a) (fun _ => L)) f =
      finiteSupportGowersNorm j (Finset.Ico a (a + L)) (fun x => f (fun _ => x)) := by
  rw [oneDimensionalBox_eq_image]
  exact finiteSupportGowersNorm_addEquiv (scalarPiOneEquiv ℤ) j _ f

theorem oneDimensionalBox_correlation (a : ℤ) (L : ℕ) (f g : (Fin 1 → ℤ) → ℂ) :
    finiteCorrelation (translatedIntegerBox (fun _ : Fin 1 => a) (fun _ => L)) f g =
      finiteCorrelation (Finset.Ico a (a + L)) (fun x => f (fun _ => x)) (fun x => g (fun _ => x)) := by
  rw [oneDimensionalBox_eq_image]
  exact finiteCorrelation_addEquiv (scalarPiOneEquiv ℤ) _ f g

theorem integerInterval_cubeCount_bounds (a : ℤ) (L : ℕ) [NeZero L] (j : ℕ) :
    ((1 : ℝ) / ((j : ℝ) + 1) ^ (j + 1)) * (L : ℝ) ^ (j + 1) ≤
      Nat.card (SupportedCube j (Finset.Ico a (a + L) : Set ℤ)) ∧
    (Nat.card (SupportedCube j (Finset.Ico a (a + L) : Set ℤ)) : ℝ) ≤ (L : ℝ) ^ (j + 1) := by
  have h := translatedIntegerBox_cubeCount_bounds (fun _ : Fin 1 => L) (fun _ => a) j
  rw [oneDimensionalBox_eq_image] at h
  have he := reflectsPairSums_of_addEquiv (scalarPiOneEquiv ℤ) (Finset.Ico a (a + L) : Set ℤ)
  have hcount : Nat.card (SupportedCube j
      (((Finset.Ico a (a + L)).image (scalarPiOneEquiv ℤ)) : Set (Fin 1 → ℤ))) =
      Nat.card (SupportedCube j (Finset.Ico a (a + L) : Set ℤ)) :=
    card_supportedCube_image_eq he j
  rw [hcount, Finset.card_image_of_injective _ (scalarPiOneEquiv ℤ).injective] at h
  simpa only [Fintype.card_fin, pow_one, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CyclicIntervalCubeComparison
noncomputable section
namespace OAI

section

namespace Erdos3

theorem imageExtension_comap_eq_indicator {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] [DecidableEq B] (φ : A →+ B) (Q : Finset A)
    (hφ : Set.InjOn φ (Q : Set A)) (f : B → ℂ) :
    imageExtension φ Q (fun x => f (φ x)) =
      fun y => f y * finiteIndicator (Q.image φ) y := by
  classical
  funext y
  by_cases hy : y ∈ Q.image φ
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [imageExtension_apply hφ _ hx]
    simp [finiteIndicator, Finset.mem_image_of_mem φ hx]
  · rw [imageExtension_eq_zero]
    · simp [finiteIndicator, hy]
    · rintro ⟨x, hx, hxy⟩
      exact hy (Finset.mem_image.mpr ⟨x, hx, hxy⟩)

theorem cyclicInterval_gowersNorm_pow {N : ℕ} [NeZero N] (a : ℤ) (len j : ℕ)
    (hshort : 2 * ((len : ℤ) - 1) < N) (f : ZMod N → ℂ) :
    gowersNorm (j + 1) (fun x => f x * finiteIndicator (cyclicInterval (a : ZMod N) len) x)
        ^ (2 ^ (j + 1)) =
      ((Nat.card (SupportedCube (j + 1) (Finset.Ico a (a + len) : Set ℤ)) : ℝ) /
        (N : ℝ) ^ (j + 2)) * finiteSupportGowersNorm (j + 1)
          (Finset.Ico a (a + len)) (fun x => f (x : ZMod N)) ^ (2 ^ (j + 1)) := by
  have he := integerInterval_reflectsPairSums N a (a + len) (by omega)
  have hh := finiteSupportGowersNorm_ambient_comparison he j
    (fun x => f ((integerCyclicMap N) x))
  rw [imageExtension_comap_eq_indicator _ _ he.injOn,
    integerInterval_image_cyclicInterval, ZMod.card] at hh
  exact hh

theorem cyclicInterval_gowersNorm_lower_pow {N : ℕ} [NeZero N]
    (a : ℤ) (len j : ℕ) [NeZero len]
    (hshort : 2 * ((len : ℤ) - 1) < N) (f : ZMod N → ℂ)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hvol : δ ≤ (len : ℝ) / N)
    (hloc : η ≤ finiteSupportGowersNorm (j + 1) (Finset.Ico a (a + len))
      (fun x => f (x : ZMod N))) :
    ((1 : ℝ) / ((j : ℝ) + 2) ^ (j + 2)) * δ ^ (j + 2) * η ^ (2 ^ (j + 1)) ≤
      gowersNorm (j + 1) (fun x => f x * finiteIndicator (cyclicInterval (a : ZMod N) len) x)
        ^ (2 ^ (j + 1)) := by
  rw [cyclicInterval_gowersNorm_pow a len j hshort]
  have hcount := (integerInterval_cubeCount_bounds a len (j + 1)).1
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hc : 0 ≤ (1 : ℝ) / ((j : ℝ) + 2) ^ (j + 2) := by positivity
  have hratio : ((1 : ℝ) / ((j : ℝ) + 2) ^ (j + 2)) * δ ^ (j + 2) ≤
      (Nat.card (SupportedCube (j + 1) (Finset.Ico a (a + len) : Set ℤ)) : ℝ) /
        (N : ℝ) ^ (j + 2) := by
    calc
      _ ≤ ((1 : ℝ) / ((j : ℝ) + 2) ^ (j + 2)) * ((len : ℝ) / N) ^ (j + 2) := by
        gcongr
      _ = (((1 : ℝ) / ((j : ℝ) + 2) ^ (j + 2)) * (len : ℝ) ^ (j + 2)) /
          (N : ℝ) ^ (j + 2) := by rw [div_pow, mul_div_assoc]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hn.le _)
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hcount
  exact mul_le_mul hratio (pow_le_pow_left₀ hη hloc _) (pow_nonneg hη _)
    (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hn.le _))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BoxCyclicEncoding
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def boxCodeModulus {n : ℕ} (T : Fin n → ℕ) : ℕ := ∏ i, 4 * T i

def boxIntegerCode {n : ℕ} (T : Fin n → ℕ) : (Fin n → ℤ) →+ ℤ :=
  integerRadixHom (fun i => 4 * T i)

def boxCyclicCode {n : ℕ} (T : Fin n → ℕ) : (Fin n → ℤ) →+ ZMod (boxCodeModulus T) :=
  (Int.castAddHom (ZMod (boxCodeModulus T))).comp (boxIntegerCode T)

theorem boxCodeModulus_pos {n : ℕ} (T : Fin n → ℕ) [∀ i, NeZero (T i)] :
    0 < boxCodeModulus T :=
  Finset.prod_pos (fun i _ => Nat.mul_pos (by norm_num) (NeZero.pos (T i)))

instance boxCodeModulus_neZero {n : ℕ} (T : Fin n → ℕ) [∀ i, NeZero (T i)] :
    NeZero (boxCodeModulus T) := ⟨(boxCodeModulus_pos T).ne'⟩

theorem boxCodeModulus_eq {n : ℕ} (T : Fin n → ℕ) :
    boxCodeModulus T = 4 ^ n * ∏ i, T i := by
  simp [boxCodeModulus, Finset.prod_mul_distrib]

theorem boxIntegerCode_bounds {n : ℕ} (T : Fin n → ℕ) (x : Fin n → ℤ)
    (hx : x ∈ integerBox T) :
    0 ≤ boxIntegerCode T x ∧ boxIntegerCode T x < (boxCodeModulus T : ℤ) := by
  apply integerRadixValue_bounds
  intro i
  have h := (mem_integerBox T x).mp hx i
  constructor
  · exact h.1
  · push_cast
    omega

theorem boxCyclicCode_reflectsPairSums {n : ℕ} (T : Fin n → ℕ) :
    ReflectsPairSums (boxCyclicCode T) (integerBox T : Set (Fin n → ℤ)) := by
  intro a ha b hb c hc d hd he
  have hab : ∀ i, 0 ≤ (a + b) i ∧ (a + b) i < ((4 * T i : ℕ) : ℤ) := by
    intro i
    have h1 := (mem_integerBox T a).mp ha i
    have h2 := (mem_integerBox T b).mp hb i
    simp only [Pi.add_apply, Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> omega
  have hcd : ∀ i, 0 ≤ (c + d) i ∧ (c + d) i < ((4 * T i : ℕ) : ℤ) := by
    intro i
    have h1 := (mem_integerBox T c).mp hc i
    have h2 := (mem_integerBox T d).mp hd i
    simp only [Pi.add_apply, Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> omega
  have he' : ((boxIntegerCode T (a + b) : ℤ) : ZMod (boxCodeModulus T)) =
      ((boxIntegerCode T (c + d) : ℤ) : ZMod (boxCodeModulus T)) := by
    change ((boxIntegerCode T a : ℤ) : ZMod (boxCodeModulus T)) +
      ((boxIntegerCode T b : ℤ) : ZMod (boxCodeModulus T)) =
      ((boxIntegerCode T c : ℤ) : ZMod (boxCodeModulus T)) +
      ((boxIntegerCode T d : ℤ) : ZMod (boxCodeModulus T)) at he
    simpa only [map_add, Int.cast_add] using he
  have hh := int_eq_of_zmod_eq_of_bounds
    (integerRadixValue_bounds (fun i => 4 * T i) (a + b) hab)
    (integerRadixValue_bounds (fun i => 4 * T i) (c + d) hcd) he'
  exact integerRadixValue_injective_on_digits (fun i => 4 * T i) (a + b) (c + d) hab hcd hh

theorem boxCyclicCode_injOn {n : ℕ} (T : Fin n → ℕ) :
    Set.InjOn (boxCyclicCode T) (integerBox T : Set (Fin n → ℤ)) :=
  (boxCyclicCode_reflectsPairSums T).injOn

theorem boxCyclicCode_representative {n : ℕ} (T : Fin n → ℕ) [∀ i, NeZero (T i)]
    (x : Fin n → ℤ) (hx : x ∈ integerBox T) :
    ((boxCyclicCode T x).val : ℤ) = boxIntegerCode T x := by
  change (((boxIntegerCode T x : ℤ) : ZMod (boxCodeModulus T)).val : ℤ) = _
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (boxIntegerCode_bounds T x hx).1 (boxIntegerCode_bounds T x hx).2

theorem boxCode_density {n : ℕ} (T : Fin n → ℕ) [∀ i, NeZero (T i)] :
    ((integerBox T).card : ℝ) / (boxCodeModulus T : ℝ) = ((4 : ℝ) ^ n)⁻¹ := by
  have hprod : ((∏ i, T i : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (T i)))
  rw [card_integerBox, boxCodeModulus_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [hprod]

theorem boxCode_density_lower {n : ℕ} (T : Fin n → ℕ) [∀ i, NeZero (T i)] :
    Real.exp (-(4 * (n : ℝ))) ≤ ((integerBox T).card : ℝ) / (boxCodeModulus T : ℝ) := by
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hpow : (4 : ℝ) ^ n ≤ Real.exp (4 * (n : ℝ)) := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) h4 n
    rw [← Real.exp_nat_mul] at h
    simpa only [mul_comm] using h
  rw [boxCode_density, ← one_div]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 ^ n)).mpr
  calc
    _ ≤ Real.exp (-(4 * (n : ℝ))) * Real.exp (4 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.IntegralSlowSlice
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_integral_slow_slice {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (N : I → ℕ) (P : MvPolynomial I ℤ) (E : MvPolynomial I ℝ) (e : J → ℚ)
    {s H D : ℕ} {R δ : ℝ} (hD : 0 < D) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hP : P.totalDegree ≤ s) (hE : E.totalDegree ≤ s)
    (he : ∀ i, RationalHeightLE (e i) H)
    (hcoeff : ∀ α, |E.coeff α| ≤ R / monomialScale (fun i => (N i : ℝ)) α)
    (f : (∀ i, Fin (N i)) → ℝ) :
    let K := ((s : ℝ) + 1) * ((Fintype.card I : ℝ) + 1) ^ s * R * Fintype.card I * s * H
    let ρ := min 1 (δ / (K + 1))
    (∀ i, 4 * ((D * H ^ Fintype.card J : ℕ) : ℝ) ≤ ρ * N i) →
    ∃ (q : ℕ) (A : ResidueBoxSlice N q) (Q : J → MvPolynomial I ℤ) (c : J → ℝ),
      0 < q ∧ q ≤ D * H ^ Fintype.card J ∧
      (∀ i, 0 < A.length i ∧ ρ * N i ≤ 4 * q * A.length i) ∧
      ((𝔼 x, f x) ≤ 𝔼 j : (∀ i, Fin (A.length i)), f (A.point j)) ∧
      (∀ i, (Q i).totalDegree ≤ s) ∧
      ∀ (j : ∀ i, Fin (A.length i)) (i : J),
        |(MvPolynomial.eval (fun v => ((A.point j v).val : ℝ)) E -
            MvPolynomial.eval (fun v => (A.start v : ℝ)) E) * (e i : ℝ)| ≤ δ ∧
        MvPolynomial.eval (fun v => ((A.point j v).val : ℝ)) E * (e i : ℝ) +
          (MvPolynomial.eval (fun v => ((A.point j v).val : ℤ)) P : ℝ) / D * (e i : ℝ) =
          c i + (MvPolynomial.eval (fun v => ((j v).val : ℤ)) (Q i) : ℝ) +
            (MvPolynomial.eval (fun v => ((A.point j v).val : ℝ)) E -
              MvPolynomial.eval (fun v => (A.start v : ℝ)) E) * (e i : ℝ) := by
  intro K ρ hlarge
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hρ : 0 < ρ := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hKρ : K * ρ ≤ δ := by
    have hquot : ρ ≤ δ / (K + 1) := min_le_right _ _
    have hm := (le_div_iff₀ (by linarith : 0 < K + 1)).mp hquot
    nlinarith
  obtain ⟨d, hd, hdH, hrem⟩ := exists_rational_affine_integer_remainder P e he
  let q := D * d
  have hq : 0 < q := Nat.mul_pos hD hd
  have hqB : q ≤ D * H ^ Fintype.card J := Nat.mul_le_mul_left D hdH
  have hlargeq (i : I) : 4 * (q : ℝ) ≤ ρ * N i :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hqB) (by norm_num)).trans (hlarge i)
  obtain ⟨A, hA, hscore, hslow⟩ :=
    exists_slowPolynomial_residueSlice N hq hρ hρ1 hR hlargeq E hE hcoeff f
  obtain ⟨Q, hQ, hQeval⟩ := hrem D hD (fun v => (A.start v : ℤ))
  let c : J → ℝ := fun i => MvPolynomial.eval (fun v => (A.start v : ℝ)) E * (e i : ℝ) +
    (MvPolynomial.eval (fun v => (A.start v : ℤ)) P : ℝ) / D * (e i : ℝ)
  refine ⟨q, A, Q, c, hq, hqB, hA, hscore, fun i => (hQ i).trans hP, ?_⟩
  intro j i
  constructor
  · rw [abs_mul]
    have hm := mul_le_mul (hslow j) (he i).abs_real_le (abs_nonneg _) (by positivity)
    apply (hm.trans_eq ?_).trans hKρ
    dsimp [K]
    ring
  · have hr := hQeval (fun v => ((j v).val : ℤ)) i
    have hpoint : (fun v => (A.start v : ℤ) + (D * d : ℕ) * ((j v).val : ℤ)) =
        (fun v => ((A.point j v).val : ℤ)) := by
      funext v
      simp only [ResidueBoxSlice.point, Nat.cast_add, Nat.cast_mul, q]
    rw [hpoint] at hr
    dsimp [c]
    linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FixedSpatialEmptyCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

variable {X : Type*}

def fixedSpatialEmptyIndex : (Σ _ : X, Unit ⊕ Empty) ≃ X where
  toFun a := a.1
  invFun x := ⟨x, .inl ()⟩
  left_inv a := by
    rcases a with ⟨x, u | e⟩
    · cases u
      rfl
    · exact isEmptyElim e
  right_inv _ := rfl

variable [Fintype X]

noncomputable def fixedSpatialEmptyCoordinates :
    (X → ℝ) ≃ₗᵢ[ℝ] ((Σ _ : X, Unit ⊕ Empty) → ℝ) where
  toFun u a := u a.1
  invFun v x := v ⟨x, .inl ()⟩
  left_inv _ := rfl
  right_inv v := by
    funext a
    rcases a with ⟨x, u | e⟩
    · cases u
      rfl
    · exact isEmptyElim e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
      intro a
      exact norm_le_pi_norm u a.1
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (fun a : Σ _ : X, Unit ⊕ Empty => u a.1))).mpr
      intro x
      exact norm_le_pi_norm (fun a : Σ _ : X, Unit ⊕ Empty => u a.1) ⟨x, .inl ()⟩

theorem fixedSpatialEmptyCoordinates_apply (u : X → ℝ) (a : Σ _ : X, Unit ⊕ Empty) :
    fixedSpatialEmptyCoordinates u a = u a.1 := rfl

theorem fixedSpatialEmptyCoordinates_symm_apply
    (v : (Σ _ : X, Unit ⊕ Empty) → ℝ) (x : X) :
    fixedSpatialEmptyCoordinates.symm v x = v ⟨x, .inl ()⟩ := rfl

theorem fixedSpatialEmptyCoordinates_measurePreserving :
    MeasurePreserving (fixedSpatialEmptyCoordinates (X := X)) volume volume := by
  have hp := volume_measurePreserving_piCongrLeft (fun _ : Σ _ : X, Unit ⊕ Empty => ℝ)
    (fixedSpatialEmptyIndex (X := X)).symm
  convert hp using 1
  funext u a
  rcases a with ⟨x, v | e⟩
  · cases v
    rfl
  · exact isEmptyElim e

theorem fixedSpatialEmptyCoordinates_symm_measurePreserving :
    MeasurePreserving (fixedSpatialEmptyCoordinates (X := X)).symm volume volume :=
  fixedSpatialEmptyCoordinates_measurePreserving.symm
    (fixedSpatialEmptyCoordinates (X := X)).toHomeomorph.toMeasurableEquiv

noncomputable def fixedSpatialEmptyDensity (f : (X → ℝ) → ℝ)
    (v : (Σ _ : X, Unit ⊕ Empty) → ℝ) : ℝ :=
  f (fixedSpatialEmptyCoordinates.symm v)

theorem fixedSpatialEmptyDensity_image_law (f : (X → ℝ) → ℝ) :
    Measure.map fixedSpatialEmptyCoordinates (realDensityMeasure volume f) =
      realDensityMeasure volume (fixedSpatialEmptyDensity f) := by
  have h := realDensityMeasure_map_equiv
    (fixedSpatialEmptyCoordinates (X := X)).toHomeomorph.toMeasurableEquiv volume f
  change Measure.map (fixedSpatialEmptyCoordinates (X := X)) (realDensityMeasure volume f) =
    realDensityMeasure (Measure.map (fixedSpatialEmptyCoordinates (X := X)) volume)
      (fixedSpatialEmptyDensity f) at h
  rw [fixedSpatialEmptyCoordinates_measurePreserving.map_eq] at h
  exact h

theorem fixedSpatialEmptyDensity_probability_data (f : (X → ℝ) → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f) (hfm : (∫ x, f x) = 1) :
    (∀ v, 0 ≤ fixedSpatialEmptyDensity f v) ∧
      Integrable (fixedSpatialEmptyDensity f) ∧
      (∫ v, fixedSpatialEmptyDensity f v) = 1 := by
  refine ⟨fun v => hf0 _,
    fixedSpatialEmptyCoordinates_symm_measurePreserving.integrable_comp_of_integrable hfi, ?_⟩
  exact (fixedSpatialEmptyCoordinates_symm_measurePreserving.integral_comp
    (fixedSpatialEmptyCoordinates (X := X)).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding f).trans hfm

theorem fixedSpatialEmptyDensity_bounds (f : (X → ℝ) → ℝ) {C : ℝ} {L : ℝ≥0}
    (hC : ∀ x, f x ∈ Set.Icc (0 : ℝ) C) (hL : LipschitzWith L f) :
    (∀ v, fixedSpatialEmptyDensity f v ∈ Set.Icc (0 : ℝ) C) ∧
      LipschitzWith L (fixedSpatialEmptyDensity f) := by
  refine ⟨fun v => hC _, ?_⟩
  have hi : LipschitzWith 1 (fun v : (Σ _ : X, Unit ⊕ Empty) → ℝ =>
      (fixedSpatialEmptyCoordinates (X := X)).symm v) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [NNReal.coe_one, one_mul]
    exact le_of_eq ((fixedSpatialEmptyCoordinates (X := X)).symm.isometry.dist_eq v w)
  apply LipschitzWith.of_dist_le_mul
  intro v w
  exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
    (by simpa only [NNReal.coe_one, one_mul] using hi.dist_le_mul v w) (NNReal.coe_nonneg L))

theorem fixedSpatialEmptyDensity_zero_outside (f : (X → ℝ) → ℝ) {R : ℝ}
    (hf : ∀ x, R < ‖x‖ → f x = 0)
    (v : (Σ _ : X, Unit ⊕ Empty) → ℝ) (hv : R < ‖v‖) :
    fixedSpatialEmptyDensity f v = 0 := by
  apply hf
  simpa only [LinearIsometryEquiv.norm_map] using hv

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.TriangularAffineReset
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {d : ℕ}

theorem earlierSlotMatrix_apply_lt {R : Type*} [CommRing R]
    (m : (i : Fin d) → Fin i.val → R) (i j : Fin d) (hji : j < i) :
    earlierSlotMatrix m i j = m i ⟨j.val, hji⟩ := by
  classical
  unfold earlierSlotMatrix
  rw [Finset.sum_eq_single (⟨j.val, hji⟩ : Fin i.val)]
  · simp [earlierSlot]
  · intro k _ hk
    apply ite_eq_right
    intro heq
    apply hk
    exact Fin.ext (congrArg (fun t : Fin d => t.val) heq)
  · simp

theorem unitLower_mulVec {R : Type*} [CommRing R]
    (T : Matrix (Fin d) (Fin d) R) (htri : T.IsLowerTriangular)
    (hdiag : ∀ i, T i i = 1) (v : Fin d → R) (i : Fin d) :
    T.mulVec v i = v i + ∑ k : Fin i.val, T i (earlierSlot i k) * v (earlierSlot i k) := by
  classical
  have hT : T = 1 + earlierSlotMatrix (fun i k => T i (earlierSlot i k)) := by
    ext a b
    by_cases hba : b < a
    · rw [Matrix.add_apply, Matrix.one_apply_ne hba.ne.symm,
        earlierSlotMatrix_apply_lt _ a b hba, zero_add]
      rfl
    · rw [Matrix.add_apply, earlierSlotMatrix_strict _ a b (le_of_not_gt hba), add_zero]
      by_cases hab : a = b
      · subst b
        simp [hdiag]
      · have hablt : a < b := lt_of_le_of_ne (le_of_not_gt hba) hab
        rw [htri hablt, Matrix.one_apply_ne hab]
  conv_lhs =>
    rw [hT, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, earlierSlotMatrix_mulVec]

noncomputable def reducedLatticeColumn (T : Matrix (Fin d) (Fin d) ℝ)
    (j i : Fin d) : ℤ :=
  if i < j then 0 else if i = j then 1 else
    -round (∑ k : Fin i.val,
      T i (earlierSlot i k) * (reducedLatticeColumn T j (earlierSlot i k) : ℝ))
termination_by i.val
decreasing_by exact k.isLt

noncomputable def triangularReductionMatrix (T : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℤ := fun i j => reducedLatticeColumn T j i

theorem triangularReductionMatrix_above (T : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (hij : i < j) : triangularReductionMatrix T i j = 0 := by
  unfold triangularReductionMatrix
  rw [reducedLatticeColumn]
  simp only [ite_eq_left hij]

theorem triangularReductionMatrix_diag (T : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) : triangularReductionMatrix T i i = 1 := by
  unfold triangularReductionMatrix
  rw [reducedLatticeColumn]
  simp

theorem triangularReductionMatrix_det (T : Matrix (Fin d) (Fin d) ℝ) :
    (triangularReductionMatrix T).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (triangularReductionMatrix_above T)]
  exact Finset.prod_eq_one (fun i _ => triangularReductionMatrix_diag T i)

noncomputable def reducedTriangularMatrix (T : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  T * (triangularReductionMatrix T).map (Int.castRingHom ℝ)

theorem reducedTriangularMatrix_entry (T : Matrix (Fin d) (Fin d) ℝ)
    (htri : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1) (i j : Fin d) :
    reducedTriangularMatrix T i j = (triangularReductionMatrix T i j : ℝ) +
      ∑ k : Fin i.val, T i (earlierSlot i k) *
        (triangularReductionMatrix T (earlierSlot i k) j : ℝ) := by
  exact unitLower_mulVec T htri hdiag (fun k => (triangularReductionMatrix T k j : ℝ)) i

theorem reducedTriangularMatrix_above (T : Matrix (Fin d) (Fin d) ℝ)
    (htri : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1) (i j : Fin d)
    (hij : i < j) : reducedTriangularMatrix T i j = 0 := by
  rw [reducedTriangularMatrix_entry T htri hdiag,
    triangularReductionMatrix_above T i j hij, Int.cast_zero, zero_add]
  apply Finset.sum_eq_zero
  intro k _
  rw [triangularReductionMatrix_above T (earlierSlot i k) j
    (lt_trans (show earlierSlot i k < i from k.isLt) hij), Int.cast_zero, mul_zero]

theorem reducedTriangularMatrix_diag (T : Matrix (Fin d) (Fin d) ℝ)
    (htri : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1) (i : Fin d) :
    reducedTriangularMatrix T i i = 1 := by
  rw [reducedTriangularMatrix_entry T htri hdiag, triangularReductionMatrix_diag,
    Int.cast_one]
  have hz : (∑ k : Fin i.val, T i (earlierSlot i k) *
      (triangularReductionMatrix T (earlierSlot i k) i : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [triangularReductionMatrix_above T (earlierSlot i k) i k.isLt,
      Int.cast_zero, mul_zero]
  rw [hz, add_zero]

theorem reducedTriangularMatrix_lower_bound (T : Matrix (Fin d) (Fin d) ℝ)
    (htri : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1) (i j : Fin d)
    (hji : j < i) : |reducedTriangularMatrix T i j| ≤ 1 / 2 := by
  rw [reducedTriangularMatrix_entry T htri hdiag]
  have hu : triangularReductionMatrix T i j =
      -round (∑ k : Fin i.val, T i (earlierSlot i k) *
        (triangularReductionMatrix T (earlierSlot i k) j : ℝ)) := by
    unfold triangularReductionMatrix
    rw [reducedLatticeColumn]
    simp only [ite_eq_right (not_lt_of_ge hji.le), ite_eq_right hji.ne.symm]
  rw [hu, Int.cast_neg, neg_add_eq_sub]
  exact abs_sub_round _

theorem reducedTriangularMatrix_bound (T : Matrix (Fin d) (Fin d) ℝ)
    (htri : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1) (i j : Fin d) :
    |reducedTriangularMatrix T i j| ≤ 1 := by
  rcases lt_trichotomy i j with h | h | h
  · simp [reducedTriangularMatrix_above T htri hdiag i j h]
  · subst j
    simp [reducedTriangularMatrix_diag T htri hdiag]
  · exact (reducedTriangularMatrix_lower_bound T htri hdiag i j h).trans (by norm_num)

noncomputable def integerMatrixEquiv (U : Matrix (Fin d) (Fin d) ℤ)
    (hU : IsUnit U.det) : (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun := U.mulVec
  invFun := U⁻¹.mulVec
  left_inv z := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
  right_inv z := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]

end Erdos3

end

section

namespace Erdos3

open scoped NNReal BigOperators

variable {d : ℕ}

theorem one_sub_unitLower_strict (T : Matrix (Fin d) (Fin d) ℝ)
    (htri : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1)
    (i j : Fin d) (hij : i ≤ j) : (1 - T) i j = 0 := by
  rcases eq_or_lt_of_le hij with h | h
  · subst j
    simp [Matrix.sub_apply, hdiag]
  · simp [Matrix.sub_apply, htri h, Matrix.one_apply_ne h.ne]

noncomputable def TriangularSlots.unitLowerBlock (T : Matrix (Fin d) (Fin d) ℝ)
    (htri : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1) (x : Fin d → ℝ) :
    TriangularSlots d :=
  TriangularSlots.affineBlock (1 - T) (one_sub_unitLower_strict T htri hdiag) x

theorem TriangularSlots.unitLowerBlock_residual (T : Matrix (Fin d) (Fin d) ℝ)
    (htri : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1)
    (x : Fin d → ℝ) (b : Fin d → ℤ) :
    (unitLowerBlock T htri hdiag x).residual b = T.mulVec ((fun i => (b i : ℝ)) - x) := by
  rw [unitLowerBlock, affineBlock_residual]
  have hT : (1 : Matrix (Fin d) (Fin d) ℝ) - (1 - T) = T := by abel
  rw [hT]

noncomputable def triangularLatticeValue (T : Matrix (Fin d) (Fin d) ℝ)
    (Φ : PatchKernel d) (x : Fin d → ℝ) : ℝ :=
  ∑' b : Fin d → ℤ, Φ.value (T.mulVec ((fun i => (b i : ℝ)) - x))

theorem triangularLatticeValue_eq_patchValue (T : Matrix (Fin d) (Fin d) ℝ)
    (htri : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1)
    (Φ : PatchKernel d) (x : Fin d → ℝ) :
    triangularLatticeValue T Φ x = (TriangularSlots.unitLowerBlock T htri hdiag x).patchValue Φ := by
  simp only [triangularLatticeValue, TriangularSlots.patchValue,
    TriangularSlots.unitLowerBlock_residual]

theorem triangularLatticeValue_mem_Icc (T : Matrix (Fin d) (Fin d) ℝ)
    (htri : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1)
    (Φ : PatchKernel d) (x : Fin d → ℝ) :
    triangularLatticeValue T Φ x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [triangularLatticeValue_eq_patchValue T htri hdiag]
  exact TriangularSlots.patchValue_mem_Icc _ _

theorem bounded_matrix_mulVec_lipschitz (T : Matrix (Fin d) (Fin d) ℝ)
    (hT : ∀ i j, |T i j| ≤ 1) : LipschitzWith (d : ℝ≥0) T.mulVec := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (T.mulVec x) (T.mulVec y) ≤ (d : ℝ) * dist x y
  apply (dist_pi_le_iff (mul_nonneg (Nat.cast_nonneg d) dist_nonneg)).mpr
  intro i
  simp only [Real.dist_eq, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |T i j * x j - T i j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, dist x y := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul]
      have hj : |x j - y j| ≤ dist x y := by
        simpa only [Real.dist_eq] using dist_le_pi_dist x y j
      exact (mul_le_mul (hT i j) hj (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (d : ℝ) * dist x y := by simp

theorem triangularLatticeValue_lipschitz (T : Matrix (Fin d) (Fin d) ℝ)
    (htri : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1)
    (hT : ∀ i j, |T i j| ≤ 1) (Φ : PatchKernel d) :
    LipschitzWith (Φ.lip * d) (triangularLatticeValue T Φ) := by
  apply separated_tsum_lipschitz
  · intro b
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      _ ≤ (Φ.lip : ℝ) * dist (T.mulVec ((fun i => (b i : ℝ)) - x))
          (T.mulVec ((fun i => (b i : ℝ)) - y)) := Φ.lipschitz.dist_le_mul _ _
      _ ≤ (Φ.lip : ℝ) * ((d : ℝ) * dist ((fun i => (b i : ℝ)) - x)
          ((fun i => (b i : ℝ)) - y)) := mul_le_mul_of_nonneg_left
            ((bounded_matrix_mulVec_lipschitz T hT).dist_le_mul _ _) Φ.lip.coe_nonneg
      _ = _ := by rw [dist_sub_left, NNReal.coe_mul, NNReal.coe_natCast]; ring
  · intro b x
    exact Φ.nonneg _
  · intro x b c hb hc
    apply (TriangularSlots.unitLowerBlock T htri hdiag x).contributing_unique Φ
    · simpa only [TriangularSlots.unitLowerBlock_residual] using hb
    · simpa only [TriangularSlots.unitLowerBlock_residual] using hc

theorem triangularLatticeValue_integer_periodic (T : Matrix (Fin d) (Fin d) ℝ)
    (Φ : PatchKernel d) (x : Fin d → ℝ) (m : Fin d → ℤ) :
    triangularLatticeValue T Φ (fun i => x i + m i) = triangularLatticeValue T Φ x := by
  unfold triangularLatticeValue
  have heq := (Equiv.addRight m).tsum_eq
    (fun b : Fin d → ℤ => Φ.value (T.mulVec
      ((fun i => (b i : ℝ)) - (fun i => x i + m i))))
  refine heq.symm.trans (tsum_congr fun b => ?_)
  apply congrArg (fun v => Φ.value (T.mulVec v))
  funext i
  change ((b i + m i : ℤ) : ℝ) - (x i + m i) = (b i : ℝ) - x i
  push_cast
  ring

end Erdos3

end

section

namespace Erdos3

open scoped NNReal BigOperators

variable {d : ℕ}

theorem integerMatrixEquiv_cast (U : Matrix (Fin d) (Fin d) ℤ)
    (hU : IsUnit U.det) (z : Fin d → ℤ) :
    (fun i => (integerMatrixEquiv U hU z i : ℝ)) =
      (U.map (Int.castRingHom ℝ)).mulVec (fun i => (z i : ℝ)) := by
  ext i
  exact RingHom.map_mulVec (Int.castRingHom ℝ) U z i

theorem integerMatrix_cast_mul_inv (U : Matrix (Fin d) (Fin d) ℤ)
    (hU : IsUnit U.det) :
    U.map (Int.castRingHom ℝ) * U⁻¹.map (Int.castRingHom ℝ) = 1 := by
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv U hU]
  exact Matrix.map_one _ (map_zero (Int.castRingHom ℝ)) (map_one (Int.castRingHom ℝ))

theorem integer_basis_change_residual (T : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin d) ℤ) (hU : IsUnit U.det)
    (x : Fin d → ℝ) (z : Fin d → ℤ) :
    (T * U.map (Int.castRingHom ℝ)).mulVec
      ((fun i => (z i : ℝ)) - (U⁻¹.map (Int.castRingHom ℝ)).mulVec x) =
      T.mulVec ((fun i => (integerMatrixEquiv U hU z i : ℝ)) - x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    integerMatrix_cast_mul_inv U hU, Matrix.one_mulVec, integerMatrixEquiv_cast]

theorem real_basis_change_residual (T : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin d) ℤ) (hU : IsUnit U.det) (x y : Fin d → ℝ) :
    T.mulVec (x - (U.map (Int.castRingHom ℝ)).mulVec y) =
      (T * U.map (Int.castRingHom ℝ)).mulVec
        ((U⁻¹.map (Int.castRingHom ℝ)).mulVec x - y) := by
  conv_rhs =>
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      integerMatrix_cast_mul_inv U hU, Matrix.one_mulVec]

theorem triangularLatticeValue_change_basis (T : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin d) ℤ) (hU : IsUnit U.det)
    (Φ : PatchKernel d) (x : Fin d → ℝ) :
    triangularLatticeValue T Φ x =
      triangularLatticeValue (T * U.map (Int.castRingHom ℝ)) Φ
        ((U⁻¹.map (Int.castRingHom ℝ)).mulVec x) := by
  unfold triangularLatticeValue
  have heq := (integerMatrixEquiv U hU).tsum_eq
    (fun b : Fin d → ℤ => Φ.value (T.mulVec ((fun i => (b i : ℝ)) - x)))
  refine heq.symm.trans (tsum_congr fun z => ?_)
  exact congrArg Φ.value (integer_basis_change_residual T U hU x z).symm

theorem matrix_mulVec_affine (V : Matrix (Fin d) (Fin d) ℝ)
    (alpha beta : Fin d → ℝ) (t : ℝ) :
    V.mulVec (fun i => t * alpha i + beta i) =
      fun i => t * V.mulVec alpha i + V.mulVec beta i := by
  change V.mulVec (t • alpha + beta) = t • V.mulVec alpha + V.mulVec beta
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]

theorem triangular_affine_density_increment
    (T : Matrix (Fin d) (Fin d) ℝ) (htri : T.IsLowerTriangular)
    (hdiag : ∀ i, T i i = 1) (Φ : PatchKernel d)
    {N H : ℕ} (hH : 0 < H) (hsize : H ^ (2 * d + 1) ≤ N)
    (alpha beta : Fin d → ℝ) (f : ℕ → ℝ)
    (hf : ∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1)
    {b σ : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (hσ : 0 < σ)
    (hsmall : 4 * ((Φ.lip : ℝ) * d) ≤ σ * H)
    (hscore : σ ≤ 𝔼 n : Fin N,
      (f n.val - b) * triangularLatticeValue T Φ
        (fun i => (n.val : ℝ) * alpha i + beta i)) :
    ∃ q a len : ℕ, 0 < q ∧ q ≤ H ^ (2 * d) ∧
      σ * H / 4 ≤ len ∧ len ≤ H ∧ (∀ j < len, a + q * j < N) ∧
      b < 𝔼 j : Fin len, f (a + q * j.val) := by
  let U := triangularReductionMatrix T
  let V := U⁻¹.map (Int.castRingHom ℝ)
  let B := reducedTriangularMatrix T
  have hU : IsUnit U.det := by rw [triangularReductionMatrix_det]; exact isUnit_one
  have hBtri : B.IsLowerTriangular := reducedTriangularMatrix_above T htri hdiag
  have hBdiag : ∀ i, B i i = 1 := reducedTriangularMatrix_diag T htri hdiag
  have hBbound : ∀ i j, |B i j| ≤ 1 := reducedTriangularMatrix_bound T htri hdiag
  have hvalue (t : ℝ) : triangularLatticeValue T Φ (fun i => t * alpha i + beta i) =
      triangularLatticeValue B Φ (fun i => t * V.mulVec alpha i + V.mulVec beta i) := by
    rw [triangularLatticeValue_change_basis T U hU Φ, matrix_mulVec_affine]
    rfl
  have hscore' : σ ≤ 𝔼 n : Fin N, (f n.val - b) *
      triangularLatticeValue B Φ (fun i => (n.val : ℝ) * V.mulVec alpha i + V.mulVec beta i) := by
    simpa only [hvalue] using hscore
  simpa only [Fintype.card_fin] using affine_torus_density_increment hH
    (by simpa only [Fintype.card_fin] using hsize) (V.mulVec alpha) (V.mulVec beta) f
    (triangularLatticeValue_lipschitz B hBtri hBdiag hBbound Φ)
    (triangularLatticeValue_integer_periodic B Φ)
    (triangularLatticeValue_mem_Icc B hBtri hBdiag Φ) hf hb hσ
    (by simpa only [NNReal.coe_mul, NNReal.coe_natCast] using hsmall) hscore'

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.RealMatrixSpecifiedGrid
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] in

theorem real_matrix_specified_denominator_grid (M : Matrix ι κ ℝ) (D l : ℕ)
    (hM : ∀ i j, ∃ z : ℤ, (D : ℝ) * M i j = z)
    (x : κ → ℝ) (hx : x ∈ realDenominatorGrid l) :
    M *ᵥ x ∈ realDenominatorGrid (D * l) := by
  classical
  choose A hA using hM
  obtain ⟨z, hz⟩ := hx
  refine ⟨A *ᵥ z, funext fun i => ?_⟩
  change (((A *ᵥ z) i : ℤ) : ℝ) = ((D * l : ℕ) : ℝ) * (M *ᵥ x) i
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul,
    Nat.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (z j : ℝ) = (l : ℝ) * x j := congrFun hz j
  rw [← hA i j, hj]
  ring

theorem real_matrix_complement_specified_denominator_grid
    (M : Matrix ι ι ℝ) (D l : ℕ)
    (hM : ∀ i j, ∃ z : ℤ, (D : ℝ) * M i j = z)
    (x : ι → ℝ) (hx : x ∈ realDenominatorGrid l) :
    x - M *ᵥ x ∈ realDenominatorGrid (D * l) := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨w, hw⟩ := real_matrix_specified_denominator_grid M D l hM x ⟨z, hz⟩
  refine ⟨fun i => (D : ℤ) * z i - w i, funext fun i => ?_⟩
  have hzi : (z i : ℝ) = (l : ℝ) * x i := congrFun hz i
  have hwi : (w i : ℝ) = ((D * l : ℕ) : ℝ) * (M *ᵥ x) i := congrFun hw i
  change (((D : ℤ) * z i - w i : ℤ) : ℝ) =
    ((D * l : ℕ) : ℝ) * (x i - (M *ᵥ x) i)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hzi, hwi]
  ring

theorem real_matrix_complement_linearMap_specified_denominator_grid
    (M : Matrix ι ι ℝ) (D l : ℕ)
    (hM : ∀ i j, ∃ z : ℤ, (D : ℝ) * M i j = z)
    (x : ι → ℝ) (hx : x ∈ realDenominatorGrid l) :
    ((LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) - M.mulVecLin) x ∈ realDenominatorGrid (D * l) := by
  exact real_matrix_complement_specified_denominator_grid M D l hM x hx

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ConstantObservableMemberNets
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped Classical

theorem constantObservable_memberNets
    {Z Y : Type*} (box : Finset Z) (hbox : box.Nonempty)
    (F : Y → ℂ) {p : ℝ} (hp : 0 ≤ p) (e : ℕ) :
    ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : Z // x ∈ box},
        ∀ x ∈ box, ∃ i, ∀ y,
          ‖(fun (_ : Z) => F) x y - (fun (_ : Z) => F) (oc i).val y‖ ≤ η := by
  intro η hη hηone
  have hlog : 0 ≤ Real.log (1 / η) :=
    Real.log_nonneg ((le_div_iff₀ hη).mpr (by simpa using hηone))
  have hpower : 0 ≤ (p + Real.log (1 / η) + (e : ℝ)) ^ e :=
    pow_nonneg (add_nonneg (add_nonneg hp hlog) (Nat.cast_nonneg e)) e
  obtain ⟨z, hz⟩ := hbox
  refine ⟨1, (by simpa using Real.one_le_exp_iff.mpr hpower), (fun _ => ⟨z, hz⟩), ?_⟩
  intro x hx
  exact ⟨0, fun y => by simpa using hη.le⟩

theorem constantObservable_integerBox_memberNets
    {X Y : Type*} [Fintype X] (N : X → ℕ) (hN : ∀ x, 0 < N x)
    (F : Y → ℂ) {p : ℝ} (hp : 0 ≤ p) (e : ℕ) :
    ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖(fun (_ : X → ℤ) => F) x y - (fun (_ : X → ℤ) => F) (oc i).val y‖ ≤ η := by
  have hzero : (0 : X → ℤ) ∈ integerBox N := by
    apply (mem_integerBox N 0).mpr
    intro x
    exact ⟨le_rfl, by change (0 : ℤ) < N x; exact_mod_cast hN x⟩
  exact constantObservable_memberNets (integerBox N) ⟨0, hzero⟩ F hp e

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.StrongFullOrderedRegularity
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

def IsFullyPreliminaryOrderedBoundedRegular
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (ε : OrderedRegularityTolerance r) : Prop :=
  ∀ j : Fin r,
    IsPreliminaryOrderedBoundedRegular
      (C.partition j.castSucc)
      (C.partition j.succ)
      (ε j)

theorem IsFullyPreliminaryOrderedRegular.toBounded
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    {ε : OrderedRegularityTolerance r}
    (h : IsFullyPreliminaryOrderedRegular C ε) :
    IsFullyPreliminaryOrderedBoundedRegular C ε := by
  intro j
  exact (h j).toBounded

noncomputable def chosenFullOrderedRegularityCertificate
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (ε : OrderedRegularityTolerance r)
    (budget : OrderedRegularityBudget r)
    (hε : ∀ j, 0 ≤ ε j)
    (hbudget :
      IsOrderedRegularityBudget k r ε budget) :
    FullOrderedRegularityCertificate C ε budget :=
  Classical.choice
    (exists_fullOrderedRegularityCertificate
      C ε budget hε hbudget)

noncomputable def strongFullOrderedRegularityTower
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : ℕ → OrderedRegularityTolerance r)
    (budget : ℕ → OrderedRegularityBudget r)
    (hε : ∀ n j, 0 ≤ ε n j)
    (hbudget :
      ∀ n, IsOrderedRegularityBudget
        k r (ε n) (budget n)) :
    ℕ → OrderedPartitionComplex G k r
  | 0 => initial
  | n + 1 =>
      (chosenFullOrderedRegularityCertificate
        (strongFullOrderedRegularityTower
          initial ε budget hε hbudget n)
        (ε n) (budget n) (hε n) (hbudget n)).fine

@[simp]
theorem strongFullOrderedRegularityTower_zero
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : ℕ → OrderedRegularityTolerance r)
    (budget : ℕ → OrderedRegularityBudget r)
    (hε : ∀ n j, 0 ≤ ε n j)
    (hbudget :
      ∀ n, IsOrderedRegularityBudget
        k r (ε n) (budget n)) :
    strongFullOrderedRegularityTower
      initial ε budget hε hbudget 0 = initial :=
  rfl

@[simp]
theorem strongFullOrderedRegularityTower_succ
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : ℕ → OrderedRegularityTolerance r)
    (budget : ℕ → OrderedRegularityBudget r)
    (hε : ∀ n j, 0 ≤ ε n j)
    (hbudget :
      ∀ n, IsOrderedRegularityBudget
        k r (ε n) (budget n))
    (n : ℕ) :
    strongFullOrderedRegularityTower
        initial ε budget hε hbudget (n + 1) =
      (chosenFullOrderedRegularityCertificate
        (strongFullOrderedRegularityTower
          initial ε budget hε hbudget n)
        (ε n) (budget n) (hε n) (hbudget n)).fine :=
  rfl

noncomputable def strongFullOrderedRegularityStepSchedule
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : ℕ → OrderedRegularityTolerance r)
    (budget : ℕ → OrderedRegularityBudget r)
    (hε : ∀ n j, 0 ≤ ε n j)
    (hbudget :
      ∀ n, IsOrderedRegularityBudget
        k r (ε n) (budget n))
    (n : ℕ) :
    OrderedRegularityStepSchedule r :=
  (chosenFullOrderedRegularityCertificate
    (strongFullOrderedRegularityTower
      initial ε budget hε hbudget n)
    (ε n) (budget n) (hε n) (hbudget n)).steps

theorem strongFullOrderedRegularityTower_refines
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : ℕ → OrderedRegularityTolerance r)
    (budget : ℕ → OrderedRegularityBudget r)
    (hε : ∀ n j, 0 ≤ ε n j)
    (hbudget :
      ∀ n, IsOrderedRegularityBudget
        k r (ε n) (budget n))
    (n : ℕ) :
    (strongFullOrderedRegularityTower
      initial ε budget hε hbudget (n + 1)).Refines
    (strongFullOrderedRegularityTower
      initial ε budget hε hbudget n) := by
  rw [strongFullOrderedRegularityTower_succ]
  exact
    (chosenFullOrderedRegularityCertificate
      (strongFullOrderedRegularityTower
        initial ε budget hε hbudget n)
      (ε n) (budget n) (hε n) (hbudget n)).refines

theorem strongFullOrderedRegularityTower_topLayer_succ
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : ℕ → OrderedRegularityTolerance r)
    (budget : ℕ → OrderedRegularityBudget r)
    (hε : ∀ n j, 0 ≤ ε n j)
    (hbudget :
      ∀ n, IsOrderedRegularityBudget
        k r (ε n) (budget n))
    (n : ℕ) :
    (strongFullOrderedRegularityTower
      initial ε budget hε hbudget (n + 1)).topLayer =
    (strongFullOrderedRegularityTower
      initial ε budget hε hbudget n).topLayer := by
  rw [strongFullOrderedRegularityTower_succ]
  exact
    (chosenFullOrderedRegularityCertificate
      (strongFullOrderedRegularityTower
        initial ε budget hε hbudget n)
      (ε n) (budget n) (hε n) (hbudget n)).topLayer_eq

theorem strongFullOrderedRegularityTower_topLayer
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : ℕ → OrderedRegularityTolerance r)
    (budget : ℕ → OrderedRegularityBudget r)
    (hε : ∀ n j, 0 ≤ ε n j)
    (hbudget :
      ∀ n, IsOrderedRegularityBudget
        k r (ε n) (budget n)) :
    ∀ n,
      (strongFullOrderedRegularityTower
        initial ε budget hε hbudget n).topLayer =
      initial.topLayer := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [strongFullOrderedRegularityTower_topLayer_succ]
      exact ih

theorem strongFullOrderedRegularityTower_regular
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : ℕ → OrderedRegularityTolerance r)
    (budget : ℕ → OrderedRegularityBudget r)
    (hε : ∀ n j, 0 ≤ ε n j)
    (hbudget :
      ∀ n, IsOrderedRegularityBudget
        k r (ε n) (budget n))
    (n : ℕ) :
    IsFullyPreliminaryOrderedRegular
      (strongFullOrderedRegularityTower
        initial ε budget hε hbudget (n + 1))
      (ε n) := by
  rw [strongFullOrderedRegularityTower_succ]
  exact
    (chosenFullOrderedRegularityCertificate
      (strongFullOrderedRegularityTower
        initial ε budget hε hbudget n)
      (ε n) (budget n) (hε n) (hbudget n)).regular

theorem strongFullOrderedRegularityTower_boundedRegular
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : ℕ → OrderedRegularityTolerance r)
    (budget : ℕ → OrderedRegularityBudget r)
    (hε : ∀ n j, 0 ≤ ε n j)
    (hbudget :
      ∀ n, IsOrderedRegularityBudget
        k r (ε n) (budget n))
    (n : ℕ) :
    IsFullyPreliminaryOrderedBoundedRegular
      (strongFullOrderedRegularityTower
        initial ε budget hε hbudget (n + 1))
      (ε n) :=
  (strongFullOrderedRegularityTower_regular
    initial ε budget hε hbudget n).toBounded

theorem strongFullOrderedRegularityStepSchedule_lt
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : ℕ → OrderedRegularityTolerance r)
    (budget : ℕ → OrderedRegularityBudget r)
    (hε : ∀ n j, 0 ≤ ε n j)
    (hbudget :
      ∀ n, IsOrderedRegularityBudget
        k r (ε n) (budget n))
    (n : ℕ) (j : Fin r) :
    strongFullOrderedRegularityStepSchedule
        initial ε budget hε hbudget n j <
      budget n j :=
  (chosenFullOrderedRegularityCertificate
    (strongFullOrderedRegularityTower
      initial ε budget hε hbudget n)
    (ε n) (budget n) (hε n) (hbudget n)).steps_lt j

def strongFullOrderedComplexityFactor
    {r : ℕ}
    (budget : ℕ → OrderedRegularityBudget r)
    (j : Fin r) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
      (2 ^ (j.1 + 1)) ^ (budget n j) *
        strongFullOrderedComplexityFactor budget j n

@[simp]
theorem strongFullOrderedComplexityFactor_zero
    {r : ℕ}
    (budget : ℕ → OrderedRegularityBudget r)
    (j : Fin r) :
    strongFullOrderedComplexityFactor budget j 0 = 1 :=
  rfl

@[simp]
theorem strongFullOrderedComplexityFactor_succ
    {r : ℕ}
    (budget : ℕ → OrderedRegularityBudget r)
    (j : Fin r) (n : ℕ) :
    strongFullOrderedComplexityFactor budget j (n + 1) =
      (2 ^ (j.1 + 1)) ^ (budget n j) *
        strongFullOrderedComplexityFactor budget j n :=
  rfl

theorem complexity_strongFullOrderedRegularityTower_succ_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : ℕ → OrderedRegularityTolerance r)
    (budget : ℕ → OrderedRegularityBudget r)
    (hε : ∀ n j, 0 ≤ ε n j)
    (hbudget :
      ∀ n, IsOrderedRegularityBudget
        k r (ε n) (budget n))
    (n : ℕ) (j : Fin r)
    (e : OrderedFace k j.1) :
    FacePartition.complexity
        ((strongFullOrderedRegularityTower
          initial ε budget hε hbudget (n + 1)).partition
            j.castSucc e) ≤
      (2 ^ (j.1 + 1)) ^ (budget n j) *
        FacePartition.complexity
          ((strongFullOrderedRegularityTower
            initial ε budget hε hbudget n).partition
              j.castSucc e) := by
  let certificate :=
    chosenFullOrderedRegularityCertificate
      (strongFullOrderedRegularityTower
        initial ε budget hε hbudget n)
      (ε n) (budget n) (hε n) (hbudget n)
  have hchosen := certificate.complexity j e
  have hexponent :
      (2 ^ (j.1 + 1)) ^ (certificate.steps j) ≤
        (2 ^ (j.1 + 1)) ^ (budget n j) :=
    Nat.pow_le_pow_right (by positivity)
      (Nat.le_of_lt (certificate.steps_lt j))
  rw [strongFullOrderedRegularityTower_succ]
  exact hchosen.trans
    (Nat.mul_le_mul_right _ hexponent)

theorem complexity_strongFullOrderedRegularityTower_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : ℕ → OrderedRegularityTolerance r)
    (budget : ℕ → OrderedRegularityBudget r)
    (hε : ∀ n j, 0 ≤ ε n j)
    (hbudget :
      ∀ n, IsOrderedRegularityBudget
        k r (ε n) (budget n)) :
    ∀ (n : ℕ) (j : Fin r)
        (e : OrderedFace k j.1),
      FacePartition.complexity
          ((strongFullOrderedRegularityTower
            initial ε budget hε hbudget n).partition
              j.castSucc e) ≤
        strongFullOrderedComplexityFactor
            budget j n *
          FacePartition.complexity
            (initial.partition j.castSucc e) := by
  intro n
  induction n with
  | zero =>
      intro j e
      simp
  | succ n ih =>
      intro j e
      calc
        FacePartition.complexity
            ((strongFullOrderedRegularityTower
              initial ε budget hε hbudget (n + 1)).partition
                j.castSucc e) ≤
            (2 ^ (j.1 + 1)) ^ (budget n j) *
              FacePartition.complexity
                ((strongFullOrderedRegularityTower
                  initial ε budget hε hbudget n).partition
                    j.castSucc e) :=
          complexity_strongFullOrderedRegularityTower_succ_le
            initial ε budget hε hbudget n j e
        _ ≤
            (2 ^ (j.1 + 1)) ^ (budget n j) *
              (strongFullOrderedComplexityFactor
                  budget j n *
                FacePartition.complexity
                  (initial.partition j.castSucc e)) :=
          Nat.mul_le_mul_left _ (ih j e)
        _ =
            strongFullOrderedComplexityFactor
                budget j (n + 1) *
              FacePartition.complexity
                (initial.partition j.castSucc e) := by
          simp [Nat.mul_assoc]

noncomputable def orderedAllRankAtomEnergyBudget
    (k r : ℕ) : ℝ :=
  ∑ j : Fin r,
    (Fintype.card
      (OrderedFace k (j.1 + 1)) : ℝ)

noncomputable def orderedFixedTargetAtomEnergy
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (lower target : OrderedPartitionComplex G k r) : ℝ :=
  ∑ j : Fin r,
    orderedLayerAtomEnergy
      (lower.partition j.castSucc)
      (target.partition j.succ)

theorem orderedFixedTargetAtomEnergy_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (lower target : OrderedPartitionComplex G k r) :
    0 ≤ orderedFixedTargetAtomEnergy lower target := by
  unfold orderedFixedTargetAtomEnergy
  exact Finset.sum_nonneg fun j _ =>
    orderedLayerAtomEnergy_nonneg
      (lower.partition j.castSucc)
      (target.partition j.succ)

theorem orderedFixedTargetAtomEnergy_le_budget
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (lower target : OrderedPartitionComplex G k r) :
    orderedFixedTargetAtomEnergy lower target ≤
      orderedAllRankAtomEnergyBudget k r := by
  unfold orderedFixedTargetAtomEnergy
    orderedAllRankAtomEnergyBudget
  exact Finset.sum_le_sum fun j _ =>
    orderedLayerAtomEnergy_le_card
      (lower.partition j.castSucc)
      (target.partition j.succ)

theorem orderedFixedTargetAtomEnergy_mono
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {fine coarse target :
      OrderedPartitionComplex G k r}
    (hfc : fine.Refines coarse) :
    orderedFixedTargetAtomEnergy coarse target ≤
      orderedFixedTargetAtomEnergy fine target := by
  unfold orderedFixedTargetAtomEnergy
  apply Finset.sum_le_sum
  intro j _
  exact orderedLayerAtomEnergy_mono
    (fun e => hfc j.castSucc e)
    (target.partition j.succ)

noncomputable def orderedFixedTargetAtomEnergyGap
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (target fine coarse :
      OrderedPartitionComplex G k r) : ℝ :=
  orderedFixedTargetAtomEnergy fine target -
    orderedFixedTargetAtomEnergy coarse target

theorem orderedFixedTargetAtomEnergyGap_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {target fine coarse :
      OrderedPartitionComplex G k r}
    (hfc : fine.Refines coarse) :
    0 ≤ orderedFixedTargetAtomEnergyGap
      target fine coarse :=
  sub_nonneg.mpr
    (orderedFixedTargetAtomEnergy_mono hfc)

theorem exists_adjacent_fixedTargetAtomEnergyGap_le_div
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (tower : ℕ → OrderedPartitionComplex G k r)
    (target : OrderedPartitionComplex G k r)
    (hnested : ∀ n, (tower (n + 1)).Refines (tower n))
    {m : ℕ} (hm : 0 < m) :
    ∃ i : ℕ, i < m ∧
      0 ≤ orderedFixedTargetAtomEnergyGap
        target (tower (i + 1)) (tower i) ∧
      orderedFixedTargetAtomEnergyGap
          target (tower (i + 1)) (tower i) ≤
        orderedAllRankAtomEnergyBudget k r /
          (m : ℝ) := by
  let E : ℕ → ℝ :=
    fun n => orderedFixedTargetAtomEnergy
      (tower n) target
  have htel :
      ∑ i ∈ Finset.range m,
          (E (i + 1) - E i) =
        E m - E 0 :=
    Finset.sum_range_sub E m
  have hsum :
      ∑ i ∈ Finset.range m,
          (E (i + 1) - E i) ≤
        ∑ _i ∈ Finset.range m,
          orderedAllRankAtomEnergyBudget k r /
            (m : ℝ) := by
    rw [htel]
    calc
      E m - E 0 ≤
          orderedAllRankAtomEnergyBudget k r := by
        have h0 :=
          orderedFixedTargetAtomEnergy_nonneg
            (tower 0) target
        have hmBound :=
          orderedFixedTargetAtomEnergy_le_budget
            (tower m) target
        dsimp only [E] at h0 hmBound ⊢
        linarith
      _ =
          ∑ _i ∈ Finset.range m,
            orderedAllRankAtomEnergyBudget k r /
              (m : ℝ) := by
        simp only [Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        field_simp
  obtain ⟨i, hi, hsmall⟩ :=
    Finset.exists_le_of_sum_le
      ⟨0, Finset.mem_range.mpr hm⟩ hsum
  refine ⟨i, Finset.mem_range.mp hi, ?_, ?_⟩
  · exact orderedFixedTargetAtomEnergyGap_nonneg
      (hnested i)
  · exact hsmall

theorem exists_strongFullOrdered_fixedTarget_pair
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial target : OrderedPartitionComplex G k r)
    (ε : ℕ → OrderedRegularityTolerance r)
    (budget : ℕ → OrderedRegularityBudget r)
    (hε : ∀ n j, 0 ≤ ε n j)
    (hbudget :
      ∀ n, IsOrderedRegularityBudget
        k r (ε n) (budget n))
    {m : ℕ} (hm : 0 < m) :
    ∃ i : ℕ, i < m ∧
      let coarse :=
        strongFullOrderedRegularityTower
          initial ε budget hε hbudget i
      let fine :=
        strongFullOrderedRegularityTower
          initial ε budget hε hbudget (i + 1)
      fine.Refines coarse ∧
      IsFullyPreliminaryOrderedBoundedRegular
        fine (ε i) ∧
      0 ≤ orderedFixedTargetAtomEnergyGap
        target fine coarse ∧
      orderedFixedTargetAtomEnergyGap
          target fine coarse ≤
        orderedAllRankAtomEnergyBudget k r /
          (m : ℝ) ∧
      ∀ (j : Fin r) (e : OrderedFace k j.1),
        FacePartition.complexity
            (fine.partition j.castSucc e) ≤
          strongFullOrderedComplexityFactor
              budget j (i + 1) *
            FacePartition.complexity
              (initial.partition j.castSucc e) := by
  let tower :=
    strongFullOrderedRegularityTower
      initial ε budget hε hbudget
  obtain ⟨i, hi, hgap0, hgap⟩ :=
    exists_adjacent_fixedTargetAtomEnergyGap_le_div
      tower target
      (strongFullOrderedRegularityTower_refines
        initial ε budget hε hbudget)
      hm
  refine ⟨i, hi, ?_, ?_, hgap0, hgap, ?_⟩
  · exact strongFullOrderedRegularityTower_refines
      initial ε budget hε hbudget i
  · exact strongFullOrderedRegularityTower_boundedRegular
      initial ε budget hε hbudget i
  · exact complexity_strongFullOrderedRegularityTower_le
      initial ε budget hε hbudget (i + 1)

noncomputable def orderedMovingAtomEnergy
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r) : ℝ :=
  orderedFixedTargetAtomEnergy C C

noncomputable def orderedUpperRefinementAtomEnergyLoss
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (fine coarse : OrderedPartitionComplex G k r) : ℝ :=
  orderedFixedTargetAtomEnergy coarse coarse -
    orderedFixedTargetAtomEnergy coarse fine

theorem totalAtomEnergyGap_eq_fixedTarget
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r) :
    P.totalAtomEnergyGap =
      orderedFixedTargetAtomEnergyGap
        P.fine P.fine P.coarse := by
  unfold OrderedCoarseFineComplex.totalAtomEnergyGap
    OrderedCoarseFineComplex.layerAtomEnergyGap
    orderedFixedTargetAtomEnergyGap
    orderedFixedTargetAtomEnergy
  rw [Finset.sum_sub_distrib]

theorem totalAtomEnergyGap_eq_moving_sub_add_upperLoss
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r) :
    P.totalAtomEnergyGap =
      orderedMovingAtomEnergy P.fine -
        orderedMovingAtomEnergy P.coarse +
      orderedUpperRefinementAtomEnergyLoss
        P.fine P.coarse := by
  rw [totalAtomEnergyGap_eq_fixedTarget]
  unfold orderedFixedTargetAtomEnergyGap
    orderedMovingAtomEnergy
    orderedUpperRefinementAtomEnergyLoss
  ring

theorem orderedUpperRefinementAtomEnergyLoss_le_budget
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (fine coarse : OrderedPartitionComplex G k r) :
    orderedUpperRefinementAtomEnergyLoss fine coarse ≤
      orderedAllRankAtomEnergyBudget k r := by
  have hleft :=
    orderedFixedTargetAtomEnergy_le_budget
      coarse coarse
  have hright :=
    orderedFixedTargetAtomEnergy_nonneg
      coarse fine
  unfold orderedUpperRefinementAtomEnergyLoss
  linarith

theorem one_le_facePartition_complexity
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (P : FacePartition Ω) :
    1 ≤ FacePartition.complexity P := by
  unfold FacePartition.complexity
  exact Finset.card_pos.mpr
    (P.parts_nonempty
      Finset.univ_nonempty.ne_empty)

noncomputable def orderedAllRankUpperComplexity
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r) : ℝ :=
  ∑ j : Fin r,
    ∑ e : OrderedFace k (j.1 + 1),
      (FacePartition.complexity
        (C.partition j.succ e) : ℝ)

theorem orderedAllRankAtomEnergyBudget_le_upperComplexity
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r) :
    orderedAllRankAtomEnergyBudget k r ≤
      orderedAllRankUpperComplexity C := by
  unfold orderedAllRankAtomEnergyBudget
    orderedAllRankUpperComplexity
  apply Finset.sum_le_sum
  intro j _
  calc
    (Fintype.card
        (OrderedFace k (j.1 + 1)) : ℝ) =
        ∑ _e : OrderedFace k (j.1 + 1),
          (1 : ℝ) := by simp
    _ ≤
        ∑ e : OrderedFace k (j.1 + 1),
          (FacePartition.complexity
            (C.partition j.succ e) : ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      exact_mod_cast
        one_le_facePartition_complexity
          (C.partition j.succ e)

theorem orderedUpperRefinementAtomEnergyLoss_le_upperComplexity
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (fine coarse : OrderedPartitionComplex G k r) :
    orderedUpperRefinementAtomEnergyLoss fine coarse ≤
      orderedAllRankUpperComplexity fine :=
  (orderedUpperRefinementAtomEnergyLoss_le_budget
    fine coarse).trans
      (orderedAllRankAtomEnergyBudget_le_upperComplexity
        fine)

theorem totalAtomEnergyGap_le_moving_sub_add_budget
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r) :
    P.totalAtomEnergyGap ≤
      orderedMovingAtomEnergy P.fine -
        orderedMovingAtomEnergy P.coarse +
      orderedAllRankAtomEnergyBudget k r := by
  have hidentity :=
    totalAtomEnergyGap_eq_moving_sub_add_upperLoss P
  have hloss :
      orderedUpperRefinementAtomEnergyLoss
          P.fine P.coarse ≤
        orderedAllRankAtomEnergyBudget k r :=
    orderedUpperRefinementAtomEnergyLoss_le_budget
      P.fine P.coarse
  linarith

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.OrderedFullBoundary
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

abbrev ProperPositiveOrderedSubface (n : ℕ) :=
  PositiveOrderedFace (n + 1) n

@[simp]
theorem properPositiveOrderedSubface_rank_lt_upper {n : ℕ}
    (d : ProperPositiveOrderedSubface n) :
    d.rank < n + 1 := by
  simp only [PositiveOrderedFace.rank]
  exact Nat.succ_lt_succ d.lowerRank.2

abbrev orderedFullLowerComplexRank
    {k r : ℕ}
    (e : PositiveOrderedFace k r)
    (d : ProperPositiveOrderedSubface e.lowerRank.1) :
    Fin (r + 1) :=
  ⟨d.lowerRank.1 + 1, by
    have hd : d.rank < e.rank := by
      exact properPositiveOrderedSubface_rank_lt_upper d
    have he : e.rank ≤ r := by
      simp only [PositiveOrderedFace.rank]
      exact e.lowerRank.2
    omega⟩

@[simp]
theorem orderedFullLowerComplexRank_val
    {k r : ℕ}
    (e : PositiveOrderedFace k r)
    (d : ProperPositiveOrderedSubface e.lowerRank.1) :
    (orderedFullLowerComplexRank e d).1 =
      d.lowerRank.1 + 1 :=
  rfl

abbrev orderedFullLowerAmbientFace
    {k r : ℕ}
    (e : PositiveOrderedFace k r)
    (d : ProperPositiveOrderedSubface e.lowerRank.1) :
    OrderedFace k (d.lowerRank.1 + 1) :=
  d.face.trans e.face

@[simp]
theorem orderedFaceTuple_orderedFullLowerAmbientFace
    {G : Type*} {k r : ℕ}
    (e : PositiveOrderedFace k r)
    (d : ProperPositiveOrderedSubface e.lowerRank.1)
    (x : Fin k → G) :
    orderedFaceTuple (orderedFullLowerAmbientFace e d) x =
      orderedFaceTuple d.face (orderedFaceTuple e.face x) :=
  rfl

noncomputable def orderedFullLowerConstituentPartition
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r)
    (d : ProperPositiveOrderedSubface e.lowerRank.1) :
    FacePartition (Fin (e.lowerRank.1 + 1) → G) :=
  FacePartition.pullback
    (orderedFaceTuple d.face)
    (C.partition
      (orderedFullLowerComplexRank e d)
      (orderedFullLowerAmbientFace e d))

noncomputable def orderedFullLowerPositivePartition
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r) :
    FacePartition (Fin (e.lowerRank.1 + 1) → G) :=
  FacePartition.joinFinset
    (Finset.univ :
      Finset (ProperPositiveOrderedSubface e.lowerRank.1))
    (orderedFullLowerConstituentPartition C e)

theorem orderedFullLowerPositivePartition_le_constituent
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r)
    (d : ProperPositiveOrderedSubface e.lowerRank.1) :
    orderedFullLowerPositivePartition C e ≤
      orderedFullLowerConstituentPartition C e d := by
  exact FacePartition.joinFinset_le_of_mem
    (orderedFullLowerConstituentPartition C e)
    (Finset.mem_univ d)

theorem orderedFullLowerPositivePartition_mono
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {fine coarse : OrderedPartitionComplex G k r}
    (hfc : fine.Refines coarse)
    (e : PositiveOrderedFace k r) :
    orderedFullLowerPositivePartition fine e ≤
      orderedFullLowerPositivePartition coarse e := by
  apply FacePartition.le_joinFinset_iff.mpr
  intro d _hd
  exact le_trans
    (orderedFullLowerPositivePartition_le_constituent fine e d)
    (FacePartition.pullback_mono
      (orderedFaceTuple d.face)
      (hfc
        (orderedFullLowerComplexRank e d)
        (orderedFullLowerAmbientFace e d)))

noncomputable def orderedFullLowerBoundaryPartition
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r) :
    FacePartition (Fin (e.lowerRank.1 + 1) → G) :=
  FacePartition.join
    (orderedBoundaryPartition
      (positiveFaceLowerLayer C e) e.face)
    (orderedFullLowerPositivePartition C e)

theorem orderedFullLowerBoundaryPartition_le_immediate
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r) :
    orderedFullLowerBoundaryPartition C e ≤
      orderedBoundaryPartition
        (positiveFaceLowerLayer C e) e.face := by
  exact FacePartition.join_le_left _ _

theorem orderedFullLowerBoundaryPartition_le_constituent
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r)
    (d : ProperPositiveOrderedSubface e.lowerRank.1) :
    orderedFullLowerBoundaryPartition C e ≤
      orderedFullLowerConstituentPartition C e d := by
  exact le_trans
    (FacePartition.join_le_right _ _)
    (orderedFullLowerPositivePartition_le_constituent C e d)

theorem orderedFullLowerBoundaryPartition_mono
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {fine coarse : OrderedPartitionComplex G k r}
    (hfc : fine.Refines coarse)
    (e : PositiveOrderedFace k r) :
    orderedFullLowerBoundaryPartition fine e ≤
      orderedFullLowerBoundaryPartition coarse e := by
  apply FacePartition.le_join_iff.mpr
  constructor
  · exact le_trans
      (orderedFullLowerBoundaryPartition_le_immediate fine e)
      (orderedBoundaryPartition_mono
        (fun f =>
          hfc e.lowerRank.castSucc f)
        e.face)
  · exact le_trans
      (FacePartition.join_le_right _ _)
      (orderedFullLowerPositivePartition_mono hfc e)

theorem mem_orderedFullLowerBoundaryPartition_part_iff
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r)
    (x y : Fin (e.lowerRank.1 + 1) → G) :
    y ∈ (orderedFullLowerBoundaryPartition C e).part x ↔
      y ∈
          (orderedBoundaryPartition
            (positiveFaceLowerLayer C e) e.face).part x ∧
        ∀ d : ProperPositiveOrderedSubface e.lowerRank.1,
          orderedFaceTuple d.face y ∈
            (C.partition
              (orderedFullLowerComplexRank e d)
              (orderedFullLowerAmbientFace e d)).part
              (orderedFaceTuple d.face x) := by
  rw [orderedFullLowerBoundaryPartition, FacePartition.part_join,
    Finset.mem_inter, orderedFullLowerPositivePartition,
    FacePartition.mem_part_joinFinset_iff]
  simp only [Finset.mem_univ, forall_const,
    orderedFullLowerConstituentPartition,
    FacePartition.mem_part_pullback_iff_image_mem]

theorem orderedFaceTuple_mem_orderedFullLowerBoundaryPartition_part_iff
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r)
    (x y : Fin k → G) :
    orderedFaceTuple e.face y ∈
        (orderedFullLowerBoundaryPartition C e).part
          (orderedFaceTuple e.face x) ↔
      orderedFaceTuple e.face y ∈
          (orderedBoundaryPartition
            (positiveFaceLowerLayer C e) e.face).part
            (orderedFaceTuple e.face x) ∧
        ∀ d : ProperPositiveOrderedSubface e.lowerRank.1,
          orderedFaceTuple (orderedFullLowerAmbientFace e d) y ∈
            (C.partition
              (orderedFullLowerComplexRank e d)
              (orderedFullLowerAmbientFace e d)).part
              (orderedFaceTuple
                (orderedFullLowerAmbientFace e d) x) := by
  rw [mem_orderedFullLowerBoundaryPartition_part_iff]
  constructor
  · rintro ⟨hboundary, hsubfaces⟩
    refine ⟨hboundary, ?_⟩
    intro d
    rw [orderedFaceTuple_orderedFullLowerAmbientFace e d y,
      orderedFaceTuple_orderedFullLowerAmbientFace e d x]
    exact hsubfaces d
  · rintro ⟨hboundary, hsubfaces⟩
    refine ⟨hboundary, ?_⟩
    intro d
    have hd := hsubfaces d
    rw [orderedFaceTuple_orderedFullLowerAmbientFace e d y,
      orderedFaceTuple_orderedFullLowerAmbientFace e d x] at hd
    exact hd

theorem complexity_orderedFullLowerBoundaryPartition_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r) :
    FacePartition.complexity
        (orderedFullLowerBoundaryPartition C e) ≤
      FacePartition.complexity
          (orderedBoundaryPartition
            (positiveFaceLowerLayer C e) e.face) *
        ∏ d : ProperPositiveOrderedSubface e.lowerRank.1,
          FacePartition.complexity
            (C.partition
              (orderedFullLowerComplexRank e d)
              (orderedFullLowerAmbientFace e d)) := by
  calc
    FacePartition.complexity
        (orderedFullLowerBoundaryPartition C e) ≤
        FacePartition.complexity
            (orderedBoundaryPartition
              (positiveFaceLowerLayer C e) e.face) *
          FacePartition.complexity
            (orderedFullLowerPositivePartition C e) := by
      exact FacePartition.complexity_join_le _ _
    _ ≤
        FacePartition.complexity
            (orderedBoundaryPartition
              (positiveFaceLowerLayer C e) e.face) *
          ∏ d : ProperPositiveOrderedSubface e.lowerRank.1,
            FacePartition.complexity
              (orderedFullLowerConstituentPartition C e d) := by
      exact Nat.mul_le_mul_left _
        (FacePartition.complexity_joinFinset_le
          (Finset.univ :
            Finset (ProperPositiveOrderedSubface e.lowerRank.1))
          (orderedFullLowerConstituentPartition C e))
    _ ≤
        FacePartition.complexity
            (orderedBoundaryPartition
              (positiveFaceLowerLayer C e) e.face) *
          ∏ d : ProperPositiveOrderedSubface e.lowerRank.1,
            FacePartition.complexity
              (C.partition
                (orderedFullLowerComplexRank e d)
                (orderedFullLowerAmbientFace e d)) := by
      apply Nat.mul_le_mul_left
      apply Finset.prod_le_prod₀
      · intro d _hd
        exact Nat.zero_le _
      · intro d _hd
        exact FacePartition.complexity_pullback_le
          (orderedFaceTuple d.face)
          (C.partition
            (orderedFullLowerComplexRank e d)
            (orderedFullLowerAmbientFace e d))

noncomputable def orderedFullLowerBoundaryAtomAt
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r)
    (x : Fin (e.lowerRank.1 + 1) → G) :
    (orderedFullLowerBoundaryPartition C e).parts :=
  partitionAtomAt (orderedFullLowerBoundaryPartition C e) x

@[simp]
theorem orderedFullLowerBoundaryAtomAt_val
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r)
    (x : Fin (e.lowerRank.1 + 1) → G) :
    (orderedFullLowerBoundaryAtomAt C e x).1 =
      (orderedFullLowerBoundaryPartition C e).part x :=
  rfl

noncomputable def orderedFullLowerBoundaryWeight
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r)
    (x y : Fin (e.lowerRank.1 + 1) → G) : ℝ :=
  partitionAtomIndicator
    (orderedFullLowerBoundaryPartition C e)
    (orderedFullLowerBoundaryAtomAt C e x)
    y

theorem orderedFullLowerBoundaryWeight_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r)
    (x y : Fin (e.lowerRank.1 + 1) → G) :
    0 ≤ orderedFullLowerBoundaryWeight C e x y :=
  partitionAtomIndicator_nonneg _ _ _

theorem orderedFullLowerBoundaryWeight_le_one
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r)
    (x y : Fin (e.lowerRank.1 + 1) → G) :
    orderedFullLowerBoundaryWeight C e x y ≤ 1 :=
  partitionAtomIndicator_le_one _ _ _

theorem orderedFullLowerBoundaryWeight_le_immediateWeight
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r)
    (x y : Fin (e.lowerRank.1 + 1) → G) :
    orderedFullLowerBoundaryWeight C e x y ≤
      partitionAtomIndicator
        (orderedBoundaryPartition
          (positiveFaceLowerLayer C e) e.face)
        (orderedBoundaryAtomAt
          (positiveFaceLowerLayer C e) e.face x)
        y := by
  by_cases hy :
      y ∈ (orderedFullLowerBoundaryPartition C e).part x
  · have himmediate :
        y ∈
          (orderedBoundaryPartition
            (positiveFaceLowerLayer C e) e.face).part x :=
      FacePartition.part_subset_of_le
        (orderedFullLowerBoundaryPartition_le_immediate C e)
        x hy
    rw [show orderedFullLowerBoundaryWeight C e x y = 1 by
          exact partitionAtomIndicator_of_mem _ _ hy,
      partitionAtomIndicator_of_mem _ _ himmediate]
  · rw [show orderedFullLowerBoundaryWeight C e x y = 0 by
          exact partitionAtomIndicator_of_not_mem _ _ hy]
    exact partitionAtomIndicator_nonneg _ _ _

@[simp]
theorem orderedFullLowerBoundaryWeight_sq
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r)
    (x y : Fin (e.lowerRank.1 + 1) → G) :
    orderedFullLowerBoundaryWeight C e x y ^ 2 =
      orderedFullLowerBoundaryWeight C e x y :=
  partitionAtomIndicator_sq _ _ _

@[simp]
theorem orderedFullLowerBoundaryWeight_self
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r)
    (x : Fin (e.lowerRank.1 + 1) → G) :
    orderedFullLowerBoundaryWeight C e x x = 1 := by
  apply partitionAtomIndicator_of_mem
  exact
    (orderedFullLowerBoundaryPartition C e).mem_part
      (Finset.mem_univ x)

theorem orderedFullLowerBoundaryWeight_eq_one_iff
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r)
    (x y : Fin (e.lowerRank.1 + 1) → G) :
    orderedFullLowerBoundaryWeight C e x y = 1 ↔
      y ∈ (orderedFullLowerBoundaryPartition C e).part x := by
  constructor
  · intro h
    by_contra hy
    have hz :
        orderedFullLowerBoundaryWeight C e x y = 0 :=
      partitionAtomIndicator_of_not_mem _ _ hy
    linarith
  · intro hy
    exact partitionAtomIndicator_of_mem _ _ hy

theorem orderedFullLowerBoundaryWeight_eq_one_iff_all_subfaces
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r)
    (x y : Fin (e.lowerRank.1 + 1) → G) :
    orderedFullLowerBoundaryWeight C e x y = 1 ↔
      y ∈
          (orderedBoundaryPartition
            (positiveFaceLowerLayer C e) e.face).part x ∧
        ∀ d : ProperPositiveOrderedSubface e.lowerRank.1,
          orderedFaceTuple d.face y ∈
            (C.partition
              (orderedFullLowerComplexRank e d)
              (orderedFullLowerAmbientFace e d)).part
              (orderedFaceTuple d.face x) := by
  rw [orderedFullLowerBoundaryWeight_eq_one_iff,
    mem_orderedFullLowerBoundaryPartition_part_iff]

noncomputable def orderedFullLowerStructured
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r)
    (f : (Fin (e.lowerRank.1 + 1) → G) → ℝ) :
    (Fin (e.lowerRank.1 + 1) → G) → ℝ :=
  conditionalMean (orderedFullLowerBoundaryPartition C e) f

noncomputable def sourceFullMixedCoarseDensity
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r) : ℝ :=
  mixedConfigurationCoarseDensity P A e

noncomputable def sourceFullMixedDefect
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) : ℝ :=
  mixedConfigurationDefect P A e y

noncomputable def sourceFullMixedBoundaryWeight
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) : ℝ :=
  orderedFullLowerBoundaryWeight P.coarse e
    (orderedFaceTuple e.face A.witness) y

@[simp]
theorem sourceFullMixedBoundaryWeight_sq
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) :
    sourceFullMixedBoundaryWeight P A e y ^ 2 =
      sourceFullMixedBoundaryWeight P A e y :=
  orderedFullLowerBoundaryWeight_sq _ _ _ _

theorem sourceFullMixedBoundaryWeight_le_mixedConfigurationBoundaryIndicator
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) :
    sourceFullMixedBoundaryWeight P A e y ≤
      mixedConfigurationBoundaryIndicator P A e y := by
  exact orderedFullLowerBoundaryWeight_le_immediateWeight
    P.coarse e (orderedFaceTuple e.face A.witness) y

def SourceFullMixedGoodAtFace
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (α β : ℝ) : Prop :=
  α ≤ sourceFullMixedCoarseDensity P A e ∧
    conditionalMean
        (orderedFullLowerBoundaryPartition P.coarse e)
        (fun y => sourceFullMixedDefect P A e y ^ 2)
        (orderedFaceTuple e.face A.witness) ≤
      β

def ClosedOrderedAtomConfiguration.IsSourceFullMixedGood
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ) : Prop :=
  ∀ e : PositiveOrderedFace k r,
    SourceFullMixedGoodAtFace P A e
      (α e.rank) (β e.rank)

noncomputable def sourceFullMixedLocalizedDefectSq
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r) : ℝ :=
  mean fun y =>
    sourceFullMixedDefect P A e y ^ 2 *
      sourceFullMixedBoundaryWeight P A e y

theorem SourceFullMixedGoodAtFace.localized_defect
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (α β : ℝ)
    (hgood : SourceFullMixedGoodAtFace P A e α β) :
    sourceFullMixedLocalizedDefectSq P A e ≤
      β * mean (sourceFullMixedBoundaryWeight P A e) := by
  unfold sourceFullMixedLocalizedDefectSq
  apply mean_mul_partitionAtomIndicator_le
    (orderedFullLowerBoundaryPartition P.coarse e)
    (fun y => sourceFullMixedDefect P A e y ^ 2)
    (orderedFullLowerBoundaryAtomAt P.coarse e
      (orderedFaceTuple e.face A.witness))
  have hrep :
      (orderedFullLowerBoundaryPartition P.coarse e).representative
          (orderedFullLowerBoundaryAtomAt P.coarse e
            (orderedFaceTuple e.face A.witness)) ∈
        (orderedFullLowerBoundaryPartition P.coarse e).part
          (orderedFaceTuple e.face A.witness) := by
    exact
      (orderedFullLowerBoundaryPartition P.coarse e).representative_mem
        (orderedFullLowerBoundaryAtomAt P.coarse e
          (orderedFaceTuple e.face A.witness))
  have heq :=
    conditionalMean_eq_of_mem_part
      (orderedFullLowerBoundaryPartition P.coarse e)
      (fun y => sourceFullMixedDefect P A e y ^ 2)
      hrep
  rw [heq]
  exact hgood.2

theorem ClosedOrderedAtomConfiguration.IsSourceFullMixedGood.localized_defect
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsSourceFullMixedGood P α β)
    (e : PositiveOrderedFace k r) :
    sourceFullMixedLocalizedDefectSq P A e ≤
      β e.rank *
        mean (sourceFullMixedBoundaryWeight P A e) :=
  (hgood e).localized_defect P A e
    (α e.rank) (β e.rank)

end Erdos3.FixedDensity

end

end OAI
end

