import Conjectures.Erdos.ProgressionsPort.G0031
import Conjectures.Erdos.ProgressionsPort.G0032

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.RepresentativeWindowPatch
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {X I : Type*} [PseudoMetricSpace X] [Fintype I]

noncomputable def regularizedTentPartition (c : I → X) (r : ℝ) (i : I) (x : X) : ℝ :=
  metricTent (c i) r x / max r (metricTentSum c r x)

theorem regularizedTentPartition_range (c : I → X) {r : ℝ} (hr : 0 < r) (i : I) (x : X) :
    0 ≤ regularizedTentPartition c r i x ∧ regularizedTentPartition c r i x ≤ 1 := by
  have hd : 0 < max r (metricTentSum c r x) := hr.trans_le (le_max_left _ _)
  refine ⟨div_nonneg (metricTent_nonneg _ _ _) hd.le, (div_le_one hd).mpr ?_⟩
  exact (Finset.single_le_sum (fun j _ => metricTent_nonneg (c j) r x)
    (Finset.mem_univ i)).trans (le_max_right _ _)

theorem regularizedTentPartition_sum (c : I → X) {r : ℝ} (hr : 0 < r) (x : X)
    (hx : ∃ i, dist x (c i) ≤ r) : ∑ i, regularizedTentPartition c r i x = 1 := by
  obtain ⟨i, hi⟩ := hx
  have hs : r ≤ metricTentSum c r x := by
    calc
      r ≤ metricTent (c i) r x := (by linarith : r ≤ 2 * r - dist x (c i)).trans (le_max_right _ _)
      _ ≤ metricTentSum c r x := Finset.single_le_sum (fun j _ => metricTent_nonneg (c j) r x) (Finset.mem_univ i)
  simp only [regularizedTentPartition, ← Finset.sum_div, max_eq_right hs]
  exact div_self (hr.trans_le hs).ne'

theorem regularizedTentPartition_zero (c : I → X) (r : ℝ) (i : I) (x : X)
    (hx : 2 * r ≤ dist x (c i)) : regularizedTentPartition c r i x = 0 := by
  simp only [regularizedTentPartition, metricTent_zero_of_far (c i) x hx, zero_div]

theorem regularizedTentPartition_lipschitz (c : I → X) {r : ℝ≥0} (hr : 0 < r) (i : I) :
    LipschitzWith ((2 * Fintype.card I + 1) / r) (regularizedTentPartition c r i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hd : |max (r : ℝ) (metricTentSum c r x) - max (r : ℝ) (metricTentSum c r y)| ≤
      Fintype.card I * dist x y := by
    rw [max_comm (r : ℝ), max_comm (r : ℝ)]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_metricTentSum_sub_le c r x y)
  have hb : |metricTent (c i) (r : ℝ) y| ≤ 2 * (r : ℝ) := by
    rw [abs_of_nonneg (metricTent_nonneg _ _ _)]
    exact metricTent_le (c i) r.coe_nonneg y
  have h := abs_div_sub_div_bound (show (0 : ℝ) < r from hr)
    (le_max_left _ _) (le_max_left _ _) dist_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * r) (by positivity : (0 : ℝ) ≤ Fintype.card I * dist x y)
    (abs_metricTent_sub_le (c i) r x y) hb hd
  rw [Real.dist_eq]
  apply h.trans_eq
  push_cast
  field_simp
  ring

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def intervalSiteCount (B r : ℝ) : ℕ := boxCoverMeshCount B 1 r + 1

noncomputable def intervalSiteCenter (B r : ℝ) (i : Fin (intervalSiteCount B r)) : ℝ :=
  uniformIntervalGrid B (boxCoverMeshCount B 1 r) i

noncomputable def intervalSiteWeight (B r : ℝ) : Fin (intervalSiteCount B r) → ℝ → ℝ :=
  regularizedTentPartition (intervalSiteCenter B r) r

theorem intervalSiteCenter_bound {B r : ℝ} (hB : 0 ≤ B) (i : Fin (intervalSiteCount B r)) :
    |intervalSiteCenter B r i| ≤ B :=
  uniformIntervalGrid_mem hB (boxCoverMeshCount_pos _ _ _) i

theorem intervalSiteWeight_range (B : ℝ) {r : ℝ} (hr : 0 < r)
    (i : Fin (intervalSiteCount B r)) (x : ℝ) :
    0 ≤ intervalSiteWeight B r i x ∧ intervalSiteWeight B r i x ≤ 1 :=
  regularizedTentPartition_range _ hr i x

theorem intervalSiteWeight_sum {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (x : ℝ) (hx : |x| ≤ B) :
    ∑ i, intervalSiteWeight B r i x = 1 := by
  apply regularizedTentPartition_sum _ hr
  obtain ⟨i, hi⟩ := exists_uniformIntervalGrid_approx hB (boxCoverMeshCount_pos B 1 r) x hx
  refine ⟨i, ?_⟩
  have he := boxCoverMeshCount_error (1 : ℝ≥0) hr (B := B)
  simp only [NNReal.coe_one, one_mul] at he
  exact (show dist x (intervalSiteCenter B r i) ≤ 2 * B / boxCoverMeshCount B 1 r from hi).trans he

theorem intervalSiteWeight_near (B r : ℝ) (i : Fin (intervalSiteCount B r)) (x : ℝ)
    (hx : 0 < intervalSiteWeight B r i x) : dist x (intervalSiteCenter B r i) < 2 * r := by
  by_contra! hn
  exact hx.ne' (regularizedTentPartition_zero _ _ i x hn)

theorem intervalSiteWeight_lipschitz (B : ℝ) {r : ℝ≥0} (hr : 0 < r)
    (i : Fin (intervalSiteCount B r)) :
    LipschitzWith ((2 * intervalSiteCount B r + 1) / r) (intervalSiteWeight B r i) := by
  have h := regularizedTentPartition_lipschitz (intervalSiteCenter B r) hr i
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (regularizedTentPartition (intervalSiteCenter B r) r i x)
    (regularizedTentPartition (intervalSiteCenter B r) r i y) ≤ _
  simpa only [Fintype.card_fin] using h.dist_le_mul x y

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

variable {X I : Type*} [PseudoMetricSpace X] [Fintype I]

theorem regularizedTentPartition_sum_le (c : I → X) {r : ℝ} (hr : 0 < r) (x : X) :
    (∑ i, regularizedTentPartition c r i x) ≤ 1 := by
  simp only [regularizedTentPartition, ← Finset.sum_div]
  apply (div_le_one (hr.trans_le (le_max_left _ _))).mpr
  exact le_max_right _ _

theorem regularizedTentPartition_approx (c : I → X) {r : ℝ} (hr : 0 < r)
    (f : X → ℝ) {L : ℝ≥0} (hf : LipschitzWith L f)
    (hcover : ∀ x, f x ≠ 0 → ∃ i, dist x (c i) ≤ r) (x : X) :
    |f x - ∑ i, regularizedTentPartition c r i x * f (c i)| ≤ 2 * L * r := by
  let w : I → ℝ := fun i => regularizedTentPartition c r i x
  have hw (i) : 0 ≤ w i := (regularizedTentPartition_range c hr i x).1
  have hsum : (∑ i, w i) ≤ 1 := regularizedTentPartition_sum_le c hr x
  have hidentity : f x = (∑ i, w i) * f x := by
    by_cases hx : f x = 0
    · simp only [hx, mul_zero]
    · rw [show (∑ i, w i) = 1 from regularizedTentPartition_sum c hr x (hcover x hx), one_mul]
  have hdiff : f x - ∑ i, w i * f (c i) = ∑ i, w i * (f x - f (c i)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hidentity]
  change |f x - ∑ i, w i * f (c i)| ≤ _
  rw [hdiff]
  calc
    _ ≤ ∑ i, |w i * (f x - f (c i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * (2 * L * r) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hw i)]
      by_cases hi : w i = 0
      · simp only [hi, zero_mul, le_refl]
      · have hnear : dist x (c i) < 2 * r := by
          by_contra! hfar
          exact hi (regularizedTentPartition_zero c r i x hfar)
        apply mul_le_mul_of_nonneg_left _ (hw i)
        calc
          |f x - f (c i)| ≤ (L : ℝ) * dist x (c i) := hf.dist_le_mul x (c i)
          _ ≤ (L : ℝ) * (2 * r) := mul_le_mul_of_nonneg_left hnear.le L.coe_nonneg
          _ = _ := by ring
    _ = (∑ i, w i) * (2 * L * r) := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * L * r := mul_le_of_le_one_left (by positivity) hsum

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)

theorem norm_complexMean_cutoff_error (b : X → ℝ) (F : X → ℂ)
    (hb : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1) (hF : ∀ x, ‖F x‖ ≤ 1) :
    ‖p.complexMean F - p.complexMean (fun x => (b x : ℂ) * F x)‖ ≤
      p.mean (fun x => 1 - b x) := by
  apply p.norm_complexMean_sub_le
  intro x _
  rw [← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hb x).2)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (hb x).2) (hF x)

theorem cutoff_bias_lower (b : X → ℝ) (F : X → ℂ)
    (hb : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1) (hF : ∀ x, ‖F x‖ ≤ 1)
    {ζ ε : ℝ} (hbias : ζ ≤ ‖p.complexMean F‖)
    (hloss : p.mean (fun x => 1 - b x) ≤ ε) :
    ζ - ε ≤ ‖p.complexMean (fun x => (b x : ℂ) * F x)‖ := by
  have he := (p.norm_complexMean_cutoff_error b F hb hF).trans hloss
  have ht := norm_le_norm_sub_add (p.complexMean F)
    (p.complexMean (fun x => (b x : ℂ) * F x))
  linarith

theorem mean_one_sub (b : X → ℝ) :
    p.mean (fun x => 1 - b x) = 1 - p.mean b := by
  simp only [mean, mul_sub, mul_one, Finset.sum_sub_distrib, p.total]

theorem pi_cutoff_loss {J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)]
    (q : ∀ j, FiniteProbabilityWeights (Ω j)) (b : ∀ j, Ω j → ℝ)
    (hb : ∀ j x, b j x ∈ Set.Icc (0 : ℝ) 1) :
    (pi q).mean (fun x => 1 - ∏ j, b j (x j)) ≤
      ∑ j, (q j).mean (fun x => 1 - b j x) := by
  rw [mean_one_sub, mean_pi_product]
  simp_rw [mean_one_sub]
  apply product_cutoff_loss_le
  intro j
  exact ⟨(q j).mean_nonneg (fun x => (hb j x).1),
    ((q j).mean_mono (fun x => (hb j x).2)).trans_eq ((q j).mean_const 1)⟩

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped NNReal

theorem bounded_weight_cutoff_lipschitz {E : Type*} [PseudoMetricSpace E]
    (w b : E → ℝ) {B K Q : ℝ≥0} (hw : ∀ x, |w x| ≤ B)
    (hb : ∀ x, |b x| ≤ 1) (hwl : LipschitzWith K w) (hbl : LipschitzWith Q b) :
    LipschitzWith (K + B * Q) (fun x => w x * b x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  have hwxy := hwl.dist_le_mul x y
  have hbxy := hbl.dist_le_mul x y
  rw [Real.dist_eq] at hwxy hbxy
  calc
    _ = |(w x - w y) * b x + w y * (b x - b y)| := by congr 1; ring
    _ ≤ |(w x - w y) * b x| + |w y * (b x - b y)| := abs_add_le _ _
    _ ≤ (K : ℝ) * dist x y * 1 + B * ((Q : ℝ) * dist x y) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul hwxy (hb x) (abs_nonneg _) (by positivity))
        (mul_le_mul (hw y) hbxy (abs_nonneg _) B.coe_nonneg)
    _ = _ := by simp only [NNReal.coe_add, NNReal.coe_mul]; ring

namespace FiniteProbabilityWeights

theorem norm_complexMean_weighted_cutoff_error {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (b w : X → ℝ) (F : X → ℂ) {B : ℝ}
    (hb : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1) (hw : ∀ x, |w x| ≤ B)
    (hF : ∀ x, ‖F x‖ ≤ 1) :
    ‖p.complexMean (fun x => (w x : ℂ) * F x) -
      p.complexMean (fun x => ((w x * b x : ℝ) : ℂ) * F x)‖ ≤
      B * p.mean (fun x => 1 - b x) := by
  rw [← p.mean_const_mul]
  apply p.norm_complexMean_sub_le
  intro x _
  have heq : (w x : ℂ) * F x - ((w x * b x : ℝ) : ℂ) * F x =
      ((1 - b x : ℝ) : ℂ) * ((w x : ℂ) * F x) := by push_cast; ring
  rw [heq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (sub_nonneg.mpr (hb x).2)]
  have hweight := (mul_le_of_le_one_right (abs_nonneg (w x)) (hF x)).trans (hw x)
  exact (mul_le_mul_of_nonneg_left hweight (sub_nonneg.mpr (hb x).2)).trans_eq (mul_comm _ _)

theorem weighted_cutoff_bias_lower {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (b w : X → ℝ) (F : X → ℂ) {B ζ ε : ℝ}
    (hB : 0 ≤ B) (hb : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1) (hw : ∀ x, |w x| ≤ B)
    (hF : ∀ x, ‖F x‖ ≤ 1)
    (hbias : ζ ≤ ‖p.complexMean (fun x => (w x : ℂ) * F x)‖)
    (hloss : p.mean (fun x => 1 - b x) ≤ ε) :
    ζ - B * ε ≤ ‖p.complexMean (fun x => ((w x * b x : ℝ) : ℂ) * F x)‖ := by
  have he := (p.norm_complexMean_weighted_cutoff_error b w F hb hw hF).trans
    (mul_le_mul_of_nonneg_left hloss hB)
  have ht := norm_le_norm_sub_add (p.complexMean (fun x => (w x : ℂ) * F x))
    (p.complexMean (fun x => ((w x * b x : ℝ) : ℂ) * F x))
  linarith

end FiniteProbabilityWeights

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem pi_bad_event_mass_le {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    (p : ∀ j, FiniteProbabilityWeights (X j)) (G : ∀ j, Finset (X j)) :
    (pi p).mass (Finset.univ.filter (fun x => ∃ j, x j ∈ G j)) ≤ ∑ j, (p j).mass (G j) := by
  let b := fun j (x : X j) => if x ∈ G j then (0 : ℝ) else 1
  have hb : ∀ j x, b j x ∈ Set.Icc (0 : ℝ) 1 := by
    intro j x
    dsimp only [b]
    split_ifs <;> constructor <;> norm_num
  have hid (x : ∀ j, X j) :
      (if ∃ j, x j ∈ G j then (1 : ℝ) else 0) = 1 - ∏ j, b j (x j) := by
    by_cases h : ∃ j, x j ∈ G j
    · obtain ⟨j, hj⟩ := h
      have hz : (∏ j, b j (x j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [b, hj])
      simp only [show ∃ j, x j ∈ G j from ⟨j, hj⟩, ite_true, hz, sub_zero]
    · have hn : ∀ j, x j ∉ G j := fun j hj => h ⟨j, hj⟩
      simp [b, hn]
  rw [← mean_indicator]
  have he : (fun x : ∀ j, X j => if x ∈ Finset.univ.filter (fun x => ∃ j, x j ∈ G j) then (1 : ℝ) else 0) =
      (fun x => 1 - ∏ j, b j (x j)) := by
    funext x
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hid x
  rw [he]
  apply (pi_cutoff_loss p b hb).trans_eq
  apply Finset.sum_congr rfl
  intro j _
  rw [← (p j).mean_indicator (G j)]
  apply congrArg (p j).mean
  funext x
  by_cases h : x ∈ G j <;> simp [b, h]

theorem pi_remove_bad_event_error {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    (p : ∀ j, FiniteProbabilityWeights (X j)) (G : ∀ j, Finset (X j))
    (f : (∀ j, X j) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(pi p).complexMean f -
      (pi p).complexMean (fun x => if ∃ j, x j ∈ G j then 0 else f x)‖ ≤ ∑ j, (p j).mass (G j) := by
  have h := (pi p).norm_complexMean_remove_set_le_mass
    (Finset.univ.filter (fun x => ∃ j, x j ∈ G j)) f hf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.trans (pi_bad_event_mass_le p G)

theorem pi_lowWeightFibers_mass {J : Type*} [Fintype J] [DecidableEq J]
    {X R : J → Type*} [∀ j, Fintype (X j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (X j)]
    (p : ∀ j, FiniteProbabilityWeights (X j)) (F : ∀ j, X j → R j)
    (w : ∀ j, X j → ℝ) (hw : ∀ j x, 0 ≤ w j x) (hm : ∀ j, 0 < (p j).mean (w j))
    (η : J → ℝ) (hη : ∀ j, 0 ≤ η j) :
    (pi (fun j => (p j).reweightPositive (w j) (hw j) (hm j))).mass
      (Finset.univ.filter (fun x => ∃ j, F j (x j) ∈ (p j).lowWeightFibers (F j) (w j) (η j))) ≤
        ∑ j, η j / (p j).mean (w j) := by
  have h := pi_bad_event_mass_le (fun j => (p j).reweightPositive (w j) (hw j) (hm j))
    (fun j => Finset.univ.filter (fun x => F j x ∈ (p j).lowWeightFibers (F j) (w j) (η j)))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.trans (Finset.sum_le_sum (fun j _ => (p j).reweightPositive_lowWeightFibers_mass (F j) (w j) (hw j) (hm j) (hη j)))

theorem pi_remove_lowWeightFibers_error {J : Type*} [Fintype J] [DecidableEq J]
    {X R : J → Type*} [∀ j, Fintype (X j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (X j)]
    (p : ∀ j, FiniteProbabilityWeights (X j)) (F : ∀ j, X j → R j)
    (w : ∀ j, X j → ℝ) (hw : ∀ j x, 0 ≤ w j x) (hm : ∀ j, 0 < (p j).mean (w j))
    (η : J → ℝ) (hη : ∀ j, 0 ≤ η j) (f : (∀ j, X j) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    let q := pi (fun j => (p j).reweightPositive (w j) (hw j) (hm j))
    ‖q.complexMean f - q.complexMean
      (fun x => if ∃ j, F j (x j) ∈ (p j).lowWeightFibers (F j) (w j) (η j) then 0 else f x)‖ ≤
        ∑ j, η j / (p j).mean (w j) := by
  dsimp only
  have h := (pi (fun j => (p j).reweightPositive (w j) (hw j) (hm j))).norm_complexMean_remove_set_le_mass
    (Finset.univ.filter (fun x => ∃ j, F j (x j) ∈ (p j).lowWeightFibers (F j) (w j) (η j))) f hf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.trans (pi_lowWeightFibers_mass p F w hw hm η hη)

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped BigOperators NNReal

structure RepresentativeWindow where
  center : ℝ
  value : ℝ → ℝ
  lip : ℝ≥0
  nonneg : ∀ x, 0 ≤ value x
  le_one : ∀ x, value x ≤ 1
  interior : ∀ x, value x ≠ 0 → 0 < x ∧ x < 1
  small : ∀ x, value x ≠ 0 → |x - center| < 1 / 4
  lipschitz : LipschitzWith lip value

noncomputable def representativeWindowCount : ℕ := intervalSiteCount 1 (1 / 16)

theorem representativeWindowCount_pos : 0 < representativeWindowCount := by
  unfold representativeWindowCount intervalSiteCount
  omega

noncomputable def representativeWindowPartitionLip : ℝ≥0 :=
  (2 * representativeWindowCount + 1) / (1 / 16)

noncomputable def localizedRepresentativeWindow (eta : ℝ≥0) (heta : 0 < eta)
    (i : Fin representativeWindowCount) : RepresentativeWindow where
  center := intervalSiteCenter 1 (1 / 16) i
  value x := interiorIntervalCutoff eta x * intervalSiteWeight 1 (1 / 16) i x
  lip := eta⁻¹ + representativeWindowPartitionLip
  nonneg x := mul_nonneg (interiorIntervalCutoff_range eta x).1
    (intervalSiteWeight_range 1 (by norm_num : (0 : ℝ) < 1 / 16) i x).1
  le_one x := (mul_le_of_le_one_right (interiorIntervalCutoff_range eta x).1
    (intervalSiteWeight_range 1 (by norm_num : (0 : ℝ) < 1 / 16) i x).2).trans
      (interiorIntervalCutoff_range eta x).2
  interior x hx := by
    have h := interiorIntervalCutoff_support eta (mul_ne_zero_iff.mp hx).1
    exact ⟨lt_trans (show (0 : ℝ) < eta from heta) h.1, by linarith [eta.coe_nonneg]⟩
  small x hx := by
    have hi : 0 < intervalSiteWeight 1 (1 / 16) i x :=
      lt_of_le_of_ne (intervalSiteWeight_range 1 (by norm_num : (0 : ℝ) < 1 / 16) i x).1
        (Ne.symm (mul_ne_zero_iff.mp hx).2)
    have h := intervalSiteWeight_near 1 (1 / 16) i x hi
    rw [Real.dist_eq] at h
    linarith
  lipschitz := by
    have h := bounded_weight_cutoff_lipschitz (interiorIntervalCutoff eta)
      (intervalSiteWeight 1 (1 / 16) i) (B := 1)
      (fun x => by rw [abs_of_nonneg (interiorIntervalCutoff_range eta x).1]
                   exact (interiorIntervalCutoff_range eta x).2)
      (fun x => by rw [abs_of_nonneg (intervalSiteWeight_range 1 (by norm_num : (0 : ℝ) < 1 / 16) i x).1]
                   exact (intervalSiteWeight_range 1 (by norm_num : (0 : ℝ) < 1 / 16) i x).2)
      (interiorIntervalCutoff_lipschitz eta heta)
      (intervalSiteWeight_lipschitz 1 (by norm_num : (0 : ℝ≥0) < 1 / 16) i)
    simpa only [one_mul, representativeWindowPartitionLip, representativeWindowCount,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using h

theorem localizedRepresentativeWindow_sum (eta : ℝ≥0) (heta : 0 < eta)
    {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    (∑ i : Fin representativeWindowCount, (localizedRepresentativeWindow eta heta i).value x) =
      interiorIntervalCutoff eta x := by
  change (∑ i, interiorIntervalCutoff eta x * intervalSiteWeight 1 (1 / 16) i x) = _
  rw [← Finset.mul_sum, intervalSiteWeight_sum (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 16) x (by rw [abs_of_nonneg hx.1]; exact hx.2), mul_one]

theorem exists_localizedRepresentativeWindow_score {N : ℕ} [NeZero N]
    (f : ZMod N → ℝ) {M sigma : ℝ} (hM : 0 < M) (hsigma : 0 < sigma)
    (hf : ∀ x, |f x| ≤ M) (hscore : sigma ≤ 𝔼 x, f x)
    (eta : ℝ≥0) (heta : 0 < eta) (hwidth : (eta : ℝ) ≤ sigma / (100 * M))
    (hN : 1 / (N : ℝ) ≤ sigma / (100 * M)) :
    ∃ i : Fin representativeWindowCount, 3 * sigma / (4 * representativeWindowCount) ≤
      𝔼 x, f x * (localizedRepresentativeWindow eta heta i).value ((x.val : ℝ) / N) := by
  let : Nonempty (Fin representativeWindowCount) := ⟨⟨0, representativeWindowCount_pos⟩⟩
  have hs := interiorIntervalCutoff_score f hM hsigma hf hscore eta heta hwidth hN
  have hsum (x : ZMod N) : (∑ i : Fin representativeWindowCount,
      intervalSiteWeight 1 (1 / 16) i ((x.val : ℝ) / N)) = 1 :=
    intervalSiteWeight_sum (by norm_num) (by norm_num) _
      (by rw [abs_of_nonneg (residue_fraction_mem_unit_interval x).1]
          exact (residue_fraction_mem_unit_interval x).2)
  obtain ⟨i, hi⟩ := exists_weighted_partition_score (ι := Fin representativeWindowCount)
    (fun x : ZMod N => f x * interiorIntervalCutoff eta ((x.val : ℝ) / N))
    (fun i x => intervalSiteWeight 1 (1 / 16) i ((x.val : ℝ) / N)) hsum hs
  refine ⟨i, ?_⟩
  simpa only [Fintype.card_fin, div_div, mul_assoc, localizedRepresentativeWindow] using hi

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped NNReal

namespace RepresentativeWindow

noncomputable def kernel (w : RepresentativeWindow) : PatchKernel 1 where
  value r := w.value (w.center - r 0)
  nonneg r := w.nonneg _
  le_one r := w.le_one _
  support r hr i := by
    have h := w.small _ hr
    have he : w.center - r 0 - w.center = -r 0 := by ring
    rw [he, abs_neg] at h
    fin_cases i
    exact h.le
  lip := w.lip
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro r t
    apply (w.lipschitz.dist_le_mul _ _).trans
    rw [dist_sub_left]
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist r t 0) w.lip.coe_nonneg

noncomputable def patch {σ : Type*} (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s)
    (P : MvPolynomial σ ℝ) (hP : P ∈ weightedSupportLE (fun _ => 1) 1) :
    PolynomialPatch σ s 1 :=
  PolynomialPatch.ofCoordinates (fun _ => 1) (fun _ => le_rfl) (fun _ => hs)
    (fun _ _ _ => le_rfl) (fun _ => P - C w.center)
    (fun _ => (weightedSupportLE _ _).sub_mem hP (weightedSupportLE_C _ _ _)) w.kernel

theorem patch_term {σ : Type*} (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s)
    (P : MvPolynomial σ ℝ) (hP : P ∈ weightedSupportLE (fun _ => 1) 1)
    (t : σ → ℝ) (b : Fin 1 → ℤ) :
    (w.patch s hs P hP).kernel.value (((w.patch s hs P hP).form.slots t).residual b) =
      w.value (aeval t P - (b 0 : ℝ)) := by
  simp only [patch, PolynomialPatch.ofCoordinates, kernel, TriangularSlots.residual,
    PolynomialSlots.ofCoordinates_center, map_sub, aeval_C, Algebra.algebraMap_self_apply]
  congr 1
  ring

theorem patch_value {σ : Type*} (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s)
    (P : MvPolynomial σ ℝ) (hP : P ∈ weightedSupportLE (fun _ => 1) 1) (t : σ → ℝ) :
    (w.patch s hs P hP).value t = w.value (Int.fract (aeval t P)) := by
  change (∑' b : Fin 1 → ℤ, (w.patch s hs P hP).kernel.value
    (((w.patch s hs P hP).form.slots t).residual b)) = _
  simp_rw [w.patch_term s hs P hP t]
  rw [tsum_eq_single (fun _ : Fin 1 => ⌊aeval t P⌋)]
  · rfl
  · intro b hb
    by_contra h
    obtain ⟨h0, h1⟩ := w.interior _ h
    have hfloor : ⌊aeval t P⌋ = b 0 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    apply hb
    funext i
    fin_cases i
    exact hfloor.symm

theorem patch_contributing_lift {σ : Type*} (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s)
    (P : MvPolynomial σ ℝ) (hP : P ∈ weightedSupportLE (fun _ => 1) 1)
    (t : σ → ℝ) (b : Fin 1 → ℤ)
    (hb : (w.patch s hs P hP).kernel.value
      (((w.patch s hs P hP).form.slots t).residual b) ≠ 0) :
    b 0 = ⌊aeval t P⌋ := by
  rw [w.patch_term s hs P hP t] at hb
  obtain ⟨h0, h1⟩ := w.interior _ hb
  exact (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm

@[simp] theorem patch_lip {σ : Type*} (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s)
    (P : MvPolynomial σ ℝ) (hP : P ∈ weightedSupportLE (fun _ => 1) 1) :
    (w.patch s hs P hP).kernel.lip = w.lip := rfl

end RepresentativeWindow
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerRowInterpolationMixture
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem affineProfile_sample_coordinate (c x : ℝ) {w S : ℝ} (hw : 0 < w) (hS : 0 < S) :
    (x / S - c) / w = (x - c*S) / (w*S) := by
  field_simp [hw.ne', hS.ne']

theorem affineProductProfile_sample {I : Type*} [Fintype I]
    (c w S : I → ℝ) (hw : ∀ i, 0 < w i) (hS : ∀ i, 0 < S i) (z : I → ℤ) :
    coefficientWeight (affineProductProfile c w) S z = profileWidthFactor w *
      smoothProductProfile I (fun i => ((z i : ℝ) - c i * S i) / (w i * S i)) := by
  rw [coefficientWeight, affineProductProfile_eq]
  congr 1
  congr 1
  funext i
  exact affineProfile_sample_coordinate (c i) (z i) (hw i) (hS i)

theorem affineProductProfile_sample_sum {I : Type*} [Fintype I]
    (c w S : I → ℝ) (hw : ∀ i, 0 < w i) (hS : ∀ i, 0 < S i) :
    coefficientWeightSum (affineProductProfile c w) S =
      profileWidthFactor w * ∏ i, shiftedSmoothSampleSum (c i * S i) (w i * S i) := by
  unfold coefficientWeightSum
  simp_rw [affineProductProfile_sample c w S hw hS]
  rw [tsum_mul_left, shiftedSmoothProductSamples_sum _ _ (fun i => mul_pos (hw i) (hS i))]

theorem affineProfile_coordinate_sum_pos {I : Type*} [Fintype I]
    (c w S : I → ℝ) (hw : ∀ i, 0 < w i) (hS : ∀ i, 0 < S i)
    (hZ : 0 < coefficientWeightSum (affineProductProfile c w) S) (i : I) :
    0 < shiftedSmoothSampleSum (c i * S i) (w i * S i) := by
  classical
  have hn : 0 ≤ shiftedSmoothSampleSum (c i * S i) (w i * S i) :=
    tsum_nonneg (fun k => (smoothProbabilityProfile_range _).1)
  by_contra! hi
  have hz := le_antisymm hi hn
  have hp : (∏ j, shiftedSmoothSampleSum (c j * S j) (w j * S j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hz
  rw [affineProductProfile_sample_sum c w S hw hS, hp, mul_zero] at hZ
  exact (lt_irrefl 0) hZ

theorem affineProductProfile_sample_sum_pos {I : Type*} [Fintype I]
    (c w S : I → ℝ) (hw : ∀ i, 0 < w i) (hS : ∀ i, 0 < S i)
    (hlarge : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ w i * S i) :
    0 < coefficientWeightSum (affineProductProfile c w) S := by
  rw [affineProductProfile_sample_sum c w S hw hS]
  exact mul_pos (profileWidthFactor_pos w hw)
    (Finset.prod_pos (fun i _ => shiftedSmoothSampleSum_pos _ (hlarge i)))

theorem affineCoefficientPMF_apply {I : Type*} [Fintype I]
    (c w S : I → ℝ) (hw : ∀ i, 0 < w i) (hS : ∀ i, 0 < S i)
    {R : ℝ} (hsupport : ∀ x, R < ‖x‖ → affineProductProfile c w x = 0)
    (hZ : 0 < coefficientWeightSum (affineProductProfile c w) S) (z : I → ℤ) :
    (coefficientPMF (affineProductProfile c w) (affineProductProfile_nonneg c w hw)
      S hS hsupport hZ z).toReal =
      ∏ i, (shiftedSmoothCoefficientPMF (c i * S i) (w i * S i) (mul_pos (hw i) (hS i))
        (affineProfile_coordinate_sum_pos c w S hw hS hZ i) (z i)).toReal := by
  rw [coefficientPMF_apply, affineProductProfile_sample c w S hw hS,
    affineProductProfile_sample_sum c w S hw hS,
    mul_div_mul_left _ _ (profileWidthFactor_pos w hw).ne']
  simp only [shiftedSmoothCoefficientPMF_apply, smoothProductProfile, Finset.prod_div_distrib]

end Erdos3

end

section

namespace Erdos3

open scoped ContDiff

noncomputable def normalizedIntegerPMF (K c δ : ℝ) (hK : 0 < K) (hδ : 0 < δ)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ δ * K) : PMF ℤ :=
  shiftedSmoothCoefficientPMF (c * K) (δ * K) (mul_pos hδ hK)
    (shiftedSmoothSampleSum_pos (c * K) hlarge)

theorem normalizedIntegerPMF_apply (K c δ : ℝ) (hK : 0 < K) (hδ : 0 < δ)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ δ * K) (k : ℤ) :
    (normalizedIntegerPMF K c δ hK hδ hlarge k).toReal =
      smoothProbabilityProfile (((k : ℝ) - c * K) / (δ * K)) /
        shiftedSmoothSampleSum (c * K) (δ * K) :=
  shiftedSmoothCoefficientPMF_apply _ _ _ _ _

theorem normalizedIntegerPMF_support (K c δ : ℝ) (hK : 0 < K) (hδ : 0 < δ)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ δ * K) {k : ℤ}
    (hk : k ∈ (normalizedIntegerPMF K c δ hK hδ hlarge).support) :
    |(k : ℝ) / K - c| < 3 * δ / 4 := by
  have hb := shiftedSmoothCoefficientPMF_support (c * K) (mul_pos hδ hK)
    (shiftedSmoothSampleSum_pos (c * K) hlarge) hk
  rw [show (k : ℝ) / K - c = ((k : ℝ) - c * K) / K by field_simp,
    abs_div, abs_of_pos hK]
  apply (div_lt_iff₀ hK).mpr
  nlinarith

theorem normalizedIntegerPMF_cap (K c δ : ℝ) (hK : 0 < K) (hδ : 0 < δ)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ δ * K) (k : ℤ) :
    K * (normalizedIntegerPMF K c δ hK hδ hlarge k).toReal ≤ 2 / δ := by
  have hb := shiftedSmoothCoefficientPMF_le (c * K) hlarge k
  calc
    _ ≤ K * (2 / (δ * K)) := mul_le_mul_of_nonneg_left hb hK.le
    _ = 2 / δ := by field_simp

noncomputable def normalizedIntegerInterpolation (K c δ u : ℝ) : ℝ :=
  K * smoothProbabilityProfile ((u - c) / δ) / shiftedSmoothSampleSum (c * K) (δ * K)

theorem normalizedIntegerInterpolation_grid (K c δ : ℝ) (hK : 0 < K) (hδ : 0 < δ)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ δ * K) (k : ℤ) :
    normalizedIntegerInterpolation K c δ ((k : ℝ) / K) =
      K * (normalizedIntegerPMF K c δ hK hδ hlarge k).toReal := by
  rw [normalizedIntegerInterpolation, affineProfile_sample_coordinate c (k : ℝ) hδ hK,
    normalizedIntegerPMF_apply, mul_div_assoc]

theorem normalizedIntegerInterpolation_contDiff (K c δ : ℝ) :
    ContDiff ℝ ∞ (normalizedIntegerInterpolation K c δ) := by
  unfold normalizedIntegerInterpolation
  exact (contDiff_const.mul
    (smoothProbabilityProfile_contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ))).div_const _

theorem normalizedIntegerInterpolation_range (K c δ : ℝ) (hK : 0 < K) (hδ : 0 < δ)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ δ * K) (u : ℝ) :
    0 ≤ normalizedIntegerInterpolation K c δ u ∧
      normalizedIntegerInterpolation K c δ u ≤ 2 / δ := by
  have hZ := shiftedSmoothSampleSum_pos (c * K) hlarge
  have hlo := (shiftedSmoothSampleSum_bounds (c * K) hlarge).1
  constructor
  · exact div_nonneg (mul_nonneg hK.le (smoothProbabilityProfile_range _).1) hZ.le
  · calc
      _ ≤ K / shiftedSmoothSampleSum (c * K) (δ * K) :=
        div_le_div_of_nonneg_right
          (by simpa using mul_le_mul_of_nonneg_left (smoothProbabilityProfile_range ((u-c)/δ)).2 hK.le)
          hZ.le
      _ ≤ 2 / δ := (div_le_div_iff₀ hZ hδ).mpr (by nlinarith)

theorem normalizedIntegerInterpolation_zero (K c δ : ℝ) (hδ : 0 < δ) (u : ℝ)
    (hu : 3 * δ / 4 ≤ |u - c|) : normalizedIntegerInterpolation K c δ u = 0 := by
  have hz : smoothProbabilityProfile ((u-c)/δ) = 0 := by
    apply smoothProbabilityProfile_zero
    rw [abs_div, abs_of_pos hδ]
    apply (le_div_iff₀ hδ).mpr
    linarith
  simp only [normalizedIntegerInterpolation, hz, mul_zero, zero_div]

end Erdos3

end

section

namespace Erdos3

noncomputable def constantIntegerPMF (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) : PMF ℤ :=
  if h : 8 * (probabilityProfileLipschitz : ℝ) ≤ δ * K then
    normalizedIntegerPMF K 0 δ hK hδ h
  else PMF.pure 0

theorem constantIntegerPMF_large (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ δ * K) :
    constantIntegerPMF K δ hK hδ = normalizedIntegerPMF K 0 δ hK hδ hlarge := by
  simp [constantIntegerPMF, hlarge]

theorem constantIntegerPMF_small (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ)
    (hsmall : δ * K < 8 * (probabilityProfileLipschitz : ℝ)) :
    constantIntegerPMF K δ hK hδ = PMF.pure 0 ∧
      K < 8 * (probabilityProfileLipschitz : ℝ) / δ := by
  refine ⟨by simp [constantIntegerPMF, not_le.mpr hsmall], ?_⟩
  apply (lt_div_iff₀ hδ).mpr
  nlinarith

theorem constantIntegerPMF_support (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) {k : ℤ}
    (hk : k ∈ (constantIntegerPMF K δ hK hδ).support) :
    |(k : ℝ) / K| < 3 * δ / 4 := by
  by_cases hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ δ * K
  · rw [constantIntegerPMF_large K δ hK hδ hlarge] at hk
    simpa only [sub_zero] using normalizedIntegerPMF_support K 0 δ hK hδ hlarge hk
  · rw [(constantIntegerPMF_small K δ hK hδ (lt_of_not_ge hlarge)).1] at hk
    have hk0 : k = 0 := by simpa only [PMF.support_pure, Set.mem_singleton_iff] using hk
    subst k
    simp only [Int.cast_zero, zero_div, abs_zero]
    positivity

theorem constantIntegerPMF_cap (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) (k : ℤ) :
    K * (constantIntegerPMF K δ hK hδ k).toReal ≤
      8 * (probabilityProfileLipschitz : ℝ) / δ := by
  by_cases hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ δ * K
  · rw [constantIntegerPMF_large K δ hK hδ hlarge]
    refine (normalizedIntegerPMF_cap K 0 δ hK hδ hlarge k).trans ?_
    apply div_le_div_of_nonneg_right _ hδ.le
    have hA : (1 : ℝ) ≤ probabilityProfileLipschitz := probabilityProfileLipschitz_one_le
    linarith
  · have hKbound := (constantIntegerPMF_small K δ hK hδ (lt_of_not_ge hlarge)).2
    have hp : (constantIntegerPMF K δ hK hδ k).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top ((constantIntegerPMF K δ hK hδ).coe_le_one k)
    exact (mul_le_mul_of_nonneg_left hp hK.le).trans (by simpa only [mul_one] using hKbound.le)

end Erdos3

end

section

namespace Erdos3

def IsIntegerMassInterpolation (K : ℝ) (p : PMF ℤ) (B L : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ k : ℤ, f ((k : ℝ) / K) = K * (p k).toReal) ∧
  (∀ x, 0 ≤ f x ∧ f x ≤ B) ∧
  (∀ x y, |f x - f y| ≤ L * |x - y|)

theorem IsIntegerMassInterpolation.lipschitz {K B L : ℝ} {p : PMF ℤ} {f : ℝ → ℝ}
    (h : IsIntegerMassInterpolation K p B L f) (hL : 0 ≤ L) :
    LipschitzWith (Real.toNNReal L) f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, Real.coe_toNNReal _ hL] using h.2.2 x y

theorem IsIntegerMassInterpolation.mono {K B L B' L' : ℝ} {p : PMF ℤ} {f : ℝ → ℝ}
    (h : IsIntegerMassInterpolation K p B L f) (hB : B ≤ B') (hL : L ≤ L') :
    IsIntegerMassInterpolation K p B' L' f :=
  ⟨h.1, fun x => ⟨(h.2.1 x).1, (h.2.1 x).2.trans hB⟩,
    fun x y => (h.2.2 x y).trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))⟩

theorem normalizedIntegerInterpolation_difference (K c δ : ℝ) (hK : 0 < K) (hδ : 0 < δ)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ δ * K) (x y : ℝ) :
    |normalizedIntegerInterpolation K c δ x - normalizedIntegerInterpolation K c δ y| ≤
      (2 * (probabilityProfileLipschitz : ℝ) / δ ^ 2) * |x - y| := by
  have hZ := shiftedSmoothSampleSum_pos (c * K) hlarge
  have hlo := (shiftedSmoothSampleSum_bounds (c * K) hlarge).1
  have hratio : K / shiftedSmoothSampleSum (c * K) (δ * K) ≤ 2 / δ :=
    (div_le_div_iff₀ hZ hδ).mpr (by nlinarith)
  have hprof := smoothProbabilityProfile_lipschitz.dist_le_mul ((x-c)/δ) ((y-c)/δ)
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hδ] at hprof
  have he : normalizedIntegerInterpolation K c δ x - normalizedIntegerInterpolation K c δ y =
      (K / shiftedSmoothSampleSum (c*K) (δ*K)) *
        (smoothProbabilityProfile ((x-c)/δ) - smoothProbabilityProfile ((y-c)/δ)) := by
    unfold normalizedIntegerInterpolation
    ring
  rw [he, abs_mul, abs_of_pos (div_pos hK hZ)]
  calc
    _ ≤ (K / shiftedSmoothSampleSum (c*K) (δ*K)) *
        ((probabilityProfileLipschitz : ℝ) * (|x-y| / δ)) :=
      mul_le_mul_of_nonneg_left hprof (div_nonneg hK.le hZ.le)
    _ ≤ (2 / δ) * ((probabilityProfileLipschitz : ℝ) * (|x-y| / δ)) :=
      mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _ := by ring

theorem normalizedIntegerInterpolation_spec (K c δ : ℝ) (hK : 0 < K) (hδ : 0 < δ)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ δ * K) :
    IsIntegerMassInterpolation K (normalizedIntegerPMF K c δ hK hδ hlarge)
      (2 / δ) (2 * (probabilityProfileLipschitz : ℝ) / δ ^ 2) (normalizedIntegerInterpolation K c δ) :=
  ⟨normalizedIntegerInterpolation_grid K c δ hK hδ hlarge,
    normalizedIntegerInterpolation_range K c δ hK hδ hlarge,
    normalizedIntegerInterpolation_difference K c δ hK hδ hlarge⟩

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem normalizedIntegerInterpolation_lipschitz_bound (K c δ : ℝ)
    (hK : 0 < K) (hδ : 0 < δ)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ δ * K) (u v : ℝ) :
    |normalizedIntegerInterpolation K c δ u - normalizedIntegerInterpolation K c δ v| ≤
      (2 * (probabilityProfileLipschitz : ℝ) / δ ^ 2) * |u - v| := by
  have hZ := shiftedSmoothSampleSum_pos (c * K) hlarge
  have hratio : K / shiftedSmoothSampleSum (c * K) (δ * K) ≤ 2 / δ :=
    (div_le_div_iff₀ hZ hδ).mpr (by nlinarith [(shiftedSmoothSampleSum_bounds (c * K) hlarge).1])
  have hb := smoothProbabilityProfile_lipschitz.dist_le_mul ((u-c)/δ) ((v-c)/δ)
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right,
    abs_div, abs_of_pos hδ] at hb
  rw [normalizedIntegerInterpolation, normalizedIntegerInterpolation,
    ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hK, abs_of_pos hZ]
  calc
    _ ≤ K * ((probabilityProfileLipschitz : ℝ) * (|u-v| / δ)) /
        shiftedSmoothSampleSum (c * K) (δ * K) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hK.le) hZ.le
    _ = (K / shiftedSmoothSampleSum (c * K) (δ * K)) *
        ((probabilityProfileLipschitz : ℝ) / δ) * |u-v| := by ring
    _ ≤ (2 / δ) * ((probabilityProfileLipschitz : ℝ) / δ) * |u-v| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hratio
          (show 0 ≤ (probabilityProfileLipschitz : ℝ) / δ by positivity)) (abs_nonneg _)
    _ = _ := by ring

theorem normalizedIntegerInterpolation_lipschitz (K c : ℝ) {δ : ℝ≥0}
    (hK : 0 < K) (hδ : 0 < δ)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (δ : ℝ) * K) :
    LipschitzWith (2 * probabilityProfileLipschitz / δ ^ 2)
      (normalizedIntegerInterpolation K c δ) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simpa only [Real.dist_eq, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow] using
    normalizedIntegerInterpolation_lipschitz_bound K c δ hK hδ hlarge u v

end Erdos3

end

section

namespace Erdos3

noncomputable def integerMassTent (K : ℝ) (a : ℤ) (x : ℝ) : ℝ :=
  K * max 0 (1 - 2 * |K * x - a|)

theorem integerMassTent_grid (K : ℝ) (hK : 0 < K) (a k : ℤ) :
    integerMassTent K a ((k : ℝ) / K) = K * ((PMF.pure a) k).toReal := by
  classical
  unfold integerMassTent
  rw [mul_div_cancel₀ _ hK.ne']
  by_cases h : k = a
  · subst k
    simp
  · have hn : (1 : ℤ) ≤ |k-a| := Int.one_le_abs (sub_ne_zero.mpr h)
    have hn' : (1 : ℝ) ≤ |(k : ℝ) - a| := by exact_mod_cast hn
    have hz : max 0 (1 - 2 * |(k : ℝ) - a|) = 0 := max_eq_left (by linarith)
    simp [hz, h]

theorem integerMassTent_range (K : ℝ) (hK : 0 ≤ K) (a : ℤ) (x : ℝ) :
    0 ≤ integerMassTent K a x ∧ integerMassTent K a x ≤ K := by
  refine ⟨mul_nonneg hK (le_max_left _ _), ?_⟩
  have ht : max 0 (1 - 2 * |K*x-a|) ≤ (1 : ℝ) :=
    max_le (by norm_num) (by linarith [abs_nonneg (K*x-a)])
  exact (mul_le_mul_of_nonneg_left ht hK).trans_eq (mul_one K)

theorem integerMassTent_difference (K : ℝ) (hK : 0 ≤ K) (a : ℤ) (x y : ℝ) :
    |integerMassTent K a x - integerMassTent K a y| ≤ (2 * K ^ 2) * |x-y| := by
  have hm : |max 0 (1 - 2 * |K*x-a|) - max 0 (1 - 2 * |K*y-a|)| ≤
      |(1 - 2 * |K*x-a|) - (1 - 2 * |K*y-a|)| := by
    simpa only [max_comm] using abs_max_sub_max_le_abs (1 - 2 * |K*x-a|) (1 - 2 * |K*y-a|) (0 : ℝ)
  have ha := abs_abs_sub_abs_le_abs_sub (K*x-a) (K*y-a)
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg hK] at ha
  have he : (1 - 2 * |K*x-a|) - (1 - 2 * |K*y-a|) =
      -(2 * (|K*x-a| - |K*y-a|)) := by ring
  rw [he, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hm
  unfold integerMassTent
  rw [← mul_sub, abs_mul, abs_of_nonneg hK]
  calc
    _ ≤ K * (2 * abs (|K*x-a| - |K*y-a|)) := mul_le_mul_of_nonneg_left hm hK
    _ ≤ K * (2 * (K * |x-y|)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ha (by norm_num)) hK
    _ = _ := by ring

theorem integerMassTent_spec (K : ℝ) (hK : 0 < K) (a : ℤ) :
    IsIntegerMassInterpolation K (PMF.pure a) K (2 * K ^ 2) (integerMassTent K a) :=
  ⟨integerMassTent_grid K hK a, integerMassTent_range K hK.le a, integerMassTent_difference K hK.le a⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem affineCoefficientImage_enormous_error {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (S : J → ℝ) (hS : ∀ j, 0 < S j)
    {H L C U G : ℝ} (h : ℕ) (ctrl : CoefficientFiberControl A s S H L h C U G)
    (hL : 0 < L) (hH : 0 < H) (hC : 0 ≤ C)
    (c w : J → ℝ) (hw : ∀ j, 0 < w j) {δ : ℝ≥0} (hδ : 0 < δ)
    (hwidth : ∀ j, (δ : ℝ) ≤ w j) {R : ℝ} (hR : 0 ≤ R) (hsupport : ∀ j, |c j| + w j ≤ R)
    (hlarge : 2 * (1 + (2 * R + 2) ^ (Fintype.card I + Fintype.card (UnselectedColumn s)) *
      affineProductProfileLip J δ) * ((Fintype.card I).factorial * C ^ Fintype.card I) *
      L ^ (h * (Fintype.card I + 1)) ≤ H) :
    ∃ hZ : 0 < coefficientWeightSum (affineProductProfile c w) S, ∀ v,
      |H ^ Fintype.card I *
        (coefficientImagePMF A (affineProductProfile c w) (affineProductProfile_nonneg c w hw)
          S hS (affineProductProfile_zero_outside c w hw hR hsupport) hZ v).toReal -
        coefficientImageMask A (fun _ => H)
          (selectedCoefficientDensity A s ctrl.det_ne_zero S (fun _ => H) hS (fun _ => hH)
            (affineProductProfile c w)) v| ≤
      (normalizedFiberErrorConstant (Fintype.card I) (Fintype.card (UnselectedColumn s))
        G U (Fintype.card (UnselectedColumn s) * C) R ((δ : ℝ)⁻¹ ^ Fintype.card J)
        (affineProductProfileLip J δ) * ((Fintype.card I).factorial * C ^ Fintype.card I)) *
          L ^ (h * (Fintype.card I + 1)) / H := by
  exact coefficientImage_enormous_of_control A s S hS h ctrl hL hH hC
    (affineProductProfile c w) (affineProductProfile_nonneg c w hw)
    (affineProductProfile_lipschitz c w hδ hwidth) hR (by positivity)
    (affineProductProfile_zero_outside c w hw hR hsupport)
    (affineProductProfile_integral c w hw) (affineProductProfile_cap c w hδ hwidth) hlarge

end Erdos3

end

section

namespace Erdos3

noncomputable def constantIntegerInterpolation (K δ : ℝ) : ℝ → ℝ :=
  if 8 * (probabilityProfileLipschitz : ℝ) ≤ δ * K then normalizedIntegerInterpolation K 0 δ
  else integerMassTent K 0

noncomputable def constantIntegerInterpolationCap (δ : ℝ) : ℝ :=
  8 * (probabilityProfileLipschitz : ℝ) / δ

noncomputable def constantIntegerInterpolationLip (δ : ℝ) : ℝ :=
  max (2 * (probabilityProfileLipschitz : ℝ) / δ ^ 2)
    (2 * (constantIntegerInterpolationCap δ) ^ 2)

theorem constantIntegerInterpolation_spec (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) :
    IsIntegerMassInterpolation K (constantIntegerPMF K δ hK hδ)
      (constantIntegerInterpolationCap δ) (constantIntegerInterpolationLip δ)
      (constantIntegerInterpolation K δ) := by
  by_cases hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ δ * K
  · rw [constantIntegerPMF_large K δ hK hδ hlarge]
    simp only [constantIntegerInterpolation, hlarge, ↓reduceIte]
    apply (normalizedIntegerInterpolation_spec K 0 δ hK hδ hlarge).mono
    · apply div_le_div_of_nonneg_right _ hδ.le
      have hA : (1 : ℝ) ≤ probabilityProfileLipschitz := probabilityProfileLipschitz_one_le
      linarith
    · exact le_max_left _ _
  · obtain ⟨hp, hbound⟩ := constantIntegerPMF_small K δ hK hδ (lt_of_not_ge hlarge)
    rw [hp]
    simp only [constantIntegerInterpolation, hlarge, ↓reduceIte]
    apply (integerMassTent_spec K hK 0).mono hbound.le
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK.le hbound.le 2) (by norm_num)).trans
      (le_max_right _ _)

end Erdos3

end

section

namespace Erdos3

noncomputable def integerPointDensity (A : ℝ) (z : ℤ) (t : ℝ) : ℝ :=
  A * max 0 (1 - |A * t - z|)

theorem integerPointDensity_grid (A : ℝ) (hA : 0 < A) (z k : ℤ) :
    integerPointDensity A z ((k : ℝ) / A) = A * ((PMF.pure z) k).toReal := by
  classical
  unfold integerPointDensity
  rw [mul_div_cancel₀ _ hA.ne']
  by_cases h : k = z
  · subst k
    simp
  · have hn : (1 : ℤ) ≤ |k - z| := Int.one_le_abs (sub_ne_zero.mpr h)
    have hn' : (1 : ℝ) ≤ |(k : ℝ) - z| := by exact_mod_cast hn
    have hz : max 0 (1 - |(k : ℝ) - z|) = 0 := max_eq_left (by linarith)
    simp [hz, h]

theorem integerPointDensity_range (A : ℝ) (hA : 0 ≤ A) (z : ℤ) (t : ℝ) :
    0 ≤ integerPointDensity A z t ∧ integerPointDensity A z t ≤ A := by
  refine ⟨mul_nonneg hA (le_max_left _ _), ?_⟩
  have ht : max 0 (1 - |A * t - z|) ≤ (1 : ℝ) :=
    max_le (by norm_num) (by linarith [abs_nonneg (A * t - z)])
  exact (mul_le_mul_of_nonneg_left ht hA).trans_eq (mul_one A)

theorem integerPointDensity_difference (A : ℝ) (hA : 0 ≤ A) (z : ℤ) (x y : ℝ) :
    |integerPointDensity A z x - integerPointDensity A z y| ≤ A ^ 2 * |x - y| := by
  have hm : |max 0 (1 - |A*x-z|) - max 0 (1 - |A*y-z|)| ≤
      |(1 - |A*x-z|) - (1 - |A*y-z|)| := by
    simpa only [max_comm] using abs_max_sub_max_le_abs (1 - |A*x-z|) (1 - |A*y-z|) (0 : ℝ)
  have ha := abs_abs_sub_abs_le_abs_sub (A*x-z) (A*y-z)
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg hA] at ha
  have he : (1 - |A*x-z|) - (1 - |A*y-z|) = -(|A*x-z| - |A*y-z|) := by ring
  rw [he, abs_neg] at hm
  unfold integerPointDensity
  rw [← mul_sub, abs_mul, abs_of_nonneg hA]
  exact (mul_le_mul_of_nonneg_left (hm.trans ha) hA).trans_eq (by ring)

theorem integerPointDensity_lipschitz (A : ℝ) (hA : 0 ≤ A) (z : ℤ) :
    LipschitzWith ⟨A ^ 2, sq_nonneg A⟩ (integerPointDensity A z) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact integerPointDensity_difference A hA z x y

theorem integerPointDensity_support (A : ℝ) (z : ℤ) (t : ℝ)
    (ht : integerPointDensity A z t ≠ 0) : |A * t - z| < 1 := by
  by_contra! h
  have hz : max 0 (1 - |A * t - z|) = 0 := max_eq_left (by linarith)
  exact ht (by simp only [integerPointDensity, hz, mul_zero])

theorem integerPointDensity_support_quarter (A : ℝ) (hA : 0 < A) (z : ℤ)
    (hz : |(z : ℝ)| + 1 ≤ A / 4) (t : ℝ)
    (ht : integerPointDensity A z t ≠ 0) : |t| < 1 / 4 := by
  have hs := abs_lt.mp (integerPointDensity_support A z t ht)
  rw [abs_lt]
  constructor
  · nlinarith [neg_abs_le (z : ℝ)]
  · nlinarith [le_abs_self (z : ℝ)]

theorem integerPointDensity_spec (A : ℝ) (hA : 0 < A) (z : ℤ) :
    IsIntegerMassInterpolation A (PMF.pure z) A (A ^ 2) (integerPointDensity A z) :=
  ⟨integerPointDensity_grid A hA z, integerPointDensity_range A hA.le z,
    integerPointDensity_difference A hA.le z⟩

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

variable {O : Type*} [Fintype O]

noncomputable def integerRowMassTent (K : ℝ) (z : O → ℤ) (x : O → ℝ) : ℝ :=
  ∏ i, integerMassTent K (z i) (x i)

theorem integerRowMassTent_range {K : ℝ} (hK : 0 ≤ K) (z : O → ℤ) (x : O → ℝ) :
    0 ≤ integerRowMassTent K z x ∧ integerRowMassTent K z x ≤ K ^ Fintype.card O := by
  refine ⟨Finset.prod_nonneg (fun i _ => (integerMassTent_range K hK (z i) (x i)).1), ?_⟩
  simpa only [integerRowMassTent, Finset.prod_const, Finset.card_univ] using
    Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => (integerMassTent_range K hK (z i) (x i)).1)
      (fun i _ => (integerMassTent_range K hK (z i) (x i)).2)

theorem integerRowMassTent_grid {K : ℝ} (hK : 0 < K) (z k : O → ℤ) :
    integerRowMassTent K z (fun i => (k i : ℝ) / K) =
      if z = k then K ^ Fintype.card O else 0 := by
  classical
  by_cases he : z = k
  · subst z
    simp [integerRowMassTent, integerMassTent_grid K hK]
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ k i := Function.ne_iff.mp he
    have hz : integerMassTent K (z i) ((k i : ℝ) / K) = 0 := by
      rw [integerMassTent_grid K hK]
      simp [Ne.symm hi]
    simp only [he, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz

theorem integerRowMassTent_lipschitz (K : ℝ≥0) (hK : 1 ≤ K) (z : O → ℤ) :
    LipschitzWith (Fintype.card O * (2 * K ^ 2) * K ^ Fintype.card O)
      (integerRowMassTent (K : ℝ) z) := by
  have hf (i : O) : LipschitzWith (2 * K ^ 2) (fun x : O → ℝ => integerMassTent K (z i) (x i)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      _ ≤ (2 * (K : ℝ) ^ 2) * |x i - y i| := integerMassTent_difference K K.coe_nonneg (z i) (x i) (y i)
      _ ≤ _ := by
        simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow, Real.dist_eq] using
          mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (by positivity : 0 ≤ 2 * (K : ℝ) ^ 2)
  exact (bounded_lipschitz_real_prod _ hK hf (fun i x => by
    rw [abs_of_nonneg (integerMassTent_range K K.coe_nonneg (z i) (x i)).1]
    exact (integerMassTent_range K K.coe_nonneg (z i) (x i)).2)).2

noncomputable def integerRowMassInterpolation (K : ℝ) (p : PMF (O → ℤ)) (x : O → ℝ) : ℝ :=
  ∫ z, integerRowMassTent K z x ∂p.toMeasure

theorem integerRowMassTent_integrable {K : ℝ} (hK : 0 ≤ K) (p : PMF (O → ℤ)) (x : O → ℝ) :
    Integrable (fun z => integerRowMassTent K z x) p.toMeasure := by
  apply (integrable_const (K ^ Fintype.card O)).mono' (measurable_of_countable _).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (integerRowMassTent_range hK z x).1]
    exact (integerRowMassTent_range hK z x).2)

theorem integerRowMassInterpolation_range {K : ℝ} (hK : 0 ≤ K) (p : PMF (O → ℤ)) (x : O → ℝ) :
    0 ≤ integerRowMassInterpolation K p x ∧ integerRowMassInterpolation K p x ≤ K ^ Fintype.card O := by
  refine ⟨integral_nonneg (fun z => (integerRowMassTent_range hK z x).1), ?_⟩
  have h := integral_mono (integerRowMassTent_integrable hK p x) (integrable_const (K ^ Fintype.card O))
    (fun z => (integerRowMassTent_range hK z x).2)
  simpa only [integerRowMassInterpolation, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul] using h

theorem integerRowMassInterpolation_grid {K : ℝ} (hK : 0 < K) (p : PMF (O → ℤ)) (k : O → ℤ) :
    integerRowMassInterpolation K p (fun i => (k i : ℝ) / K) =
      K ^ Fintype.card O * (p k).toReal := by
  classical
  have he : (fun z => integerRowMassTent K z (fun i => (k i : ℝ) / K)) =
      Set.indicator {k} (fun _ => K ^ Fintype.card O) := by
    funext z
    simp only [integerRowMassTent_grid hK, Set.indicator_apply, Set.mem_singleton_iff]
  rw [integerRowMassInterpolation, he, integral_indicator (measurableSet_singleton k), integral_singleton,
    measureReal_def, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k), smul_eq_mul, mul_comm]

theorem integerRowMassInterpolation_lipschitz (K : ℝ≥0) (hK : 1 ≤ K) (p : PMF (O → ℤ)) :
    LipschitzWith (Fintype.card O * (2 * K ^ 2) * K ^ Fintype.card O)
      (integerRowMassInterpolation (K : ℝ) p) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖integerRowMassInterpolation (K : ℝ) p x - integerRowMassInterpolation (K : ℝ) p y‖ ≤ _
  rw [integerRowMassInterpolation, integerRowMassInterpolation,
    ← integral_sub (integerRowMassTent_integrable K.coe_nonneg p x) (integerRowMassTent_integrable K.coe_nonneg p y)]
  have h := norm_integral_le_of_norm_le_const (μ := p.toMeasure)
    (f := fun z => integerRowMassTent (K : ℝ) z x - integerRowMassTent (K : ℝ) z y)
    (C := (Fintype.card O * (2 * K ^ 2) * K ^ Fintype.card O : ℝ≥0) * dist x y)
    (Filter.Eventually.of_forall (fun z => by
      simpa only [dist_eq_norm] using (integerRowMassTent_lipschitz K hK z).dist_le_mul x y))
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using h

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {O : Type*} [Fintype O]

noncomputable def normalizedIntegerRowInterpolation (K : ℝ) (p : PMF (O → ℤ))
    (x : O → ℝ) : ℝ := integerRowMassInterpolation K p x / K ^ Fintype.card O

theorem normalizedIntegerRowInterpolation_range {K : ℝ} (hK : 0 < K)
    (p : PMF (O → ℤ)) (x : O → ℝ) :
    normalizedIntegerRowInterpolation K p x ∈ Set.Icc (0 : ℝ) 1 := by
  have h := integerRowMassInterpolation_range hK.le p x
  exact ⟨div_nonneg h.1 (pow_nonneg hK.le _), (div_le_one (pow_pos hK _)).mpr h.2⟩

theorem normalizedIntegerRowInterpolation_grid {K : ℝ} (hK : 0 < K)
    (p : PMF (O → ℤ)) (z : O → ℤ) :
    normalizedIntegerRowInterpolation K p (fun i => (z i : ℝ) / K) = (p z).toReal := by
  rw [normalizedIntegerRowInterpolation, integerRowMassInterpolation_grid hK]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hK.ne')

theorem normalizedIntegerRowInterpolation_lipschitz (K : ℝ≥0) (hK : 1 ≤ K)
    (p : PMF (O → ℤ)) :
    LipschitzWith (Fintype.card O * (2 * K ^ 2)) (normalizedIntegerRowInterpolation K p) := by
  have hp : 0 < (K : ℝ) ^ Fintype.card O :=
    pow_pos (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hK)) _
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (integerRowMassInterpolation_lipschitz K hK p).dist_le_mul x y
  rw [Real.dist_eq] at h ⊢
  simp only [normalizedIntegerRowInterpolation, ← sub_div, abs_div, abs_of_pos hp]
  simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_pow] at h ⊢
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ (Fintype.card O * (2 * (K : ℝ) ^ 2) * (K : ℝ) ^ Fintype.card O) * dist x y := h
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {O : Type*} [Fintype O]

theorem integerRowMassInterpolation_bind {X : Type*}
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : ℝ) (hK : 0 ≤ K) (p : PMF X) (q : X → PMF (O → ℤ)) (x : O → ℝ) :
    integerRowMassInterpolation K (p.bind q) x =
      ∫ a, integerRowMassInterpolation K (q a) x ∂p.toMeasure := by
  apply pmf_integral_bind p q (fun z => integerRowMassTent K z x)
    (integerRowMassTent_integrable hK (p.bind q) x)
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (K ^ Fintype.card O)
  apply ae_of_all
  intro a
  change ‖integerRowMassInterpolation K (q a) x‖ ≤ K ^ Fintype.card O
  rw [Real.norm_eq_abs, abs_of_nonneg (integerRowMassInterpolation_range hK (q a) x).1]
  exact (integerRowMassInterpolation_range hK (q a) x).2

theorem normalizedIntegerRowInterpolation_bind {X : Type*}
    [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : ℝ) (hK : 0 ≤ K) (p : PMF X) (q : X → PMF (O → ℤ)) (x : O → ℝ) :
    normalizedIntegerRowInterpolation K (p.bind q) x =
      ∫ a, normalizedIntegerRowInterpolation K (q a) x ∂p.toMeasure := by
  unfold normalizedIntegerRowInterpolation
  rw [integerRowMassInterpolation_bind K hK p q x, integral_div]

theorem integerRowMassInterpolation_finite_bind {X : Type*} [Fintype X]
    (K : ℝ) (hK : 0 ≤ K) (p : FiniteProbabilityWeights X)
    (q : X → PMF (O → ℤ)) (x : O → ℝ) :
    integerRowMassInterpolation K (p.toPMF.bind q) x =
      p.mean (fun a => integerRowMassInterpolation K (q a) x) :=
  p.integral_bind_real q (fun z => integerRowMassTent K z x)
    (integerRowMassTent_integrable hK (p.toPMF.bind q) x)

theorem normalizedIntegerRowInterpolation_finite_bind {X : Type*} [Fintype X]
    (K : ℝ) (hK : 0 ≤ K) (p : FiniteProbabilityWeights X)
    (q : X → PMF (O → ℤ)) (x : O → ℝ) :
    normalizedIntegerRowInterpolation K (p.toPMF.bind q) x =
      p.mean (fun a => normalizedIntegerRowInterpolation K (q a) x) := by
  unfold normalizedIntegerRowInterpolation
  rw [integerRowMassInterpolation_finite_bind K hK p q x]
  simp only [FiniteProbabilityWeights.mean, Finset.sum_div, mul_div_assoc]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PrincipalCoefficientLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

noncomputable def principalRealDensity (T γ : ℝ) : ℝ → ℝ :=
  affineProbabilityProfile (3 * γ / 2 / T) (γ / 2 / T)

theorem principalRealDensity_support {T γ x : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hx : principalRealDensity T γ x ≠ 0) : γ < T * x ∧ T * x < 2 * γ := by
  have hb := affineProbabilityProfile_support (3 * γ / 2 / T)
    (div_pos (by positivity : 0 < γ / 2) hT) hx
  have hlo := (abs_lt.mp hb).1
  have hhi := (abs_lt.mp hb).2
  have hlo' := (mul_lt_mul_of_pos_left hlo hT)
  have hhi' := (mul_lt_mul_of_pos_left hhi hT)
  field_simp at hlo' hhi'
  constructor <;> nlinarith

theorem principalRealDensity_probability {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ) :
    IsProbabilityMeasure (realDensityMeasure volume (principalRealDensity T γ)) :=
  affineCoefficientMeasure_probability _ (div_pos (by positivity : 0 < γ / 2) hT)

theorem principalRealDensity_ae {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ) :
    ∀ᵐ x ∂realDensityMeasure volume (principalRealDensity T γ),
      γ ≤ |T * x| ∧ |T * x| ≤ 2 * γ := by
  apply realDensityMeasure_ae_of_support volume _
    (affineProbabilityProfile_contDiff _ _).continuous.measurable
  intro x hx
  have hb := principalRealDensity_support hT hγ hx
  rw [abs_of_pos (hγ.trans hb.1)]
  exact ⟨hb.1.le, hb.2.le⟩

noncomputable def principalIntegerPMF (K T γ : ℝ) (hK : 0 < K) (hT : 0 < T)
    (hγ : 0 < γ) (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * (K / T)) : PMF ℤ :=
  normalizedIntegerPMF (K / T) (3 * γ / 2) (γ / 2) (div_pos hK hT) (by positivity) hlarge

theorem principalIntegerPMF_support {K T γ : ℝ} (hK : 0 < K) (hT : 0 < T)
    (hγ : 0 < γ) (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * (K / T))
    {k : ℤ} (hk : k ∈ (principalIntegerPMF K T γ hK hT hγ hlarge).support) :
    γ < T * (k : ℝ) / K ∧ T * (k : ℝ) / K < 2 * γ := by
  have hb := normalizedIntegerPMF_support (K / T) (3 * γ / 2) (γ / 2)
    (div_pos hK hT) (by positivity) hlarge hk
  have he : (k : ℝ) / (K / T) = T * (k : ℝ) / K := by field_simp
  rw [he] at hb
  constructor <;> nlinarith [(abs_lt.mp hb).1, (abs_lt.mp hb).2]

theorem principalIntegerPMF_ae {K T γ : ℝ} (hK : 0 < K) (hT : 0 < T)
    (hγ : 0 < γ) (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * (K / T)) :
    ∀ᵐ (k : ℤ) ∂(principalIntegerPMF K T γ hK hT hγ hlarge).toMeasure,
      γ ≤ |T * (k : ℝ) / K| ∧ |T * (k : ℝ) / K| ≤ 2 * γ := by
  filter_upwards [pmf_support_ae (principalIntegerPMF K T γ hK hT hγ hlarge)] with k hk
  have hb := principalIntegerPMF_support hK hT hγ hlarge hk
  rw [abs_of_pos (hγ.trans hb.1)]
  exact ⟨hb.1.le, hb.2.le⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProductMeanPullback
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X : I → Type*} [∀ i, Fintype (X i)]

theorem productMean_reindex (μ : ∀ i, FiniteProbabilityWeights (X i))
    (e : J ≃ I) (g : (∀ j, X (e j)) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => g (fun j => x (e j))) =
      (FiniteProbabilityWeights.pi (fun j => μ (e j))).mean g := by
  classical
  apply Fintype.sum_equiv (Equiv.piCongrLeft X e).symm
  intro x
  change (∏ i, (μ i).weight (x i)) * g (fun j => x (e j)) =
    (∏ j, (μ (e j)).weight (x (e j))) * g (fun j => x (e j))
  rw [e.prod_comp (fun i => (μ i).weight (x i))]

theorem productComplexMean_reindex (μ : ∀ i, FiniteProbabilityWeights (X i))
    (e : J ≃ I) (g : (∀ j, X (e j)) → ℂ) :
    (FiniteProbabilityWeights.pi μ).complexMean (fun x => g (fun j => x (e j))) =
      (FiniteProbabilityWeights.pi (fun j => μ (e j))).complexMean g := by
  classical
  apply Fintype.sum_equiv (Equiv.piCongrLeft X e).symm
  intro x
  change ((∏ i, (μ i).weight (x i) : ℝ) : ℂ) * g (fun j => x (e j)) =
    ((∏ j, (μ (e j)).weight (x (e j)) : ℝ) : ℂ) * g (fun j => x (e j))
  rw [e.prod_comp (fun i => (μ i).weight (x i))]

end Erdos3

end

section

namespace Erdos3

variable {I : Type*} [DecidableEq I] {X : I → Type*}

def productSubtypePoint (S : Finset I) (z : ∀ i : S, X i) (base : ∀ i, X i) : ∀ i, X i :=
  fun i => if h : i ∈ S then z ⟨i, h⟩ else base i

theorem productSubtypePoint_apply_mem (S : Finset I) (z : ∀ i : S, X i)
    (base : ∀ i, X i) (i : S) : productSubtypePoint S z base i = z i := by
  simp only [productSubtypePoint, dite_eq_left i.property]

theorem productSubtypePoint_restrict (S : Finset I) (x base : ∀ i, X i) :
    productSubtypePoint S (fun i => x i) base = productCoordinateMix S x base := by
  funext i
  by_cases hi : i ∈ S <;> simp [productSubtypePoint, productCoordinateMix, hi]

theorem ProductDependsOn.subtypePoint {S : Finset I} {f : (∀ i, X i) → ℝ}
    (hf : ProductDependsOn S f) (x base : ∀ i, X i) :
    f (productSubtypePoint S (fun i => x i) base) = f x := by
  apply hf
  intro i hi
  exact productSubtypePoint_apply_mem S (fun j => x j) base ⟨i, hi⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]

omit [Fintype ι] [∀ i, Fintype (X i)] in
theorem productFiberIndicator_subtype (I : Finset ι) (a : ∀ i : I, X i)
    (base x : ∀ i, X i) :
    productFiberIndicator I (productSubtypePoint I a base) x =
      if (fun i : I => x i) = a then 1 else 0 := by
  have he : (∀ i ∈ I, x i = productSubtypePoint I a base i) ↔
      (fun i : I => x i) = a := by
    constructor
    · intro h
      funext i
      exact (h i i.property).trans (productSubtypePoint_apply_mem I a base i)
    · intro h i hi
      exact (congrFun h ⟨i, hi⟩).trans (productSubtypePoint_apply_mem I a base ⟨i, hi⟩).symm
  simp only [productFiberIndicator, he]

omit [Fintype ι] in
theorem productFiberIndicator_sum_subtype (I : Finset ι) (base x : ∀ i, X i) :
    (∑ a : ∀ i : I, X i, productFiberIndicator I (productSubtypePoint I a base) x) = 1 := by
  simp [productFiberIndicator_subtype]

omit [Fintype ι] in
theorem productFiberIndicator_partition (I : Finset ι) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    (∑ a : ∀ i : I, X i, productFiberIndicator I (productSubtypePoint I a base) x * f x) = f x := by
  rw [← Finset.sum_mul, productFiberIndicator_sum_subtype, one_mul]

theorem productFiberMass_sum_subtype (w : (∀ i, X i) → ℝ) (I : Finset ι)
    (base : ∀ i, X i) :
    (∑ a : ∀ i : I, X i, productFiberMass w I (productSubtypePoint I a base)) = ∑ x, w x := by
  unfold productFiberMass
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, productFiberIndicator_sum_subtype, mul_one]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productMean_restrict (S : Finset I) (g : (∀ i : S, X i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => g (fun i => x i)) =
      (FiniteProbabilityWeights.pi (fun i : S => μ i)).mean g := by
  classical
  let pS := FiniteProbabilityWeights.pi (fun i : S => μ i)
  let pC := FiniteProbabilityWeights.pi (fun i : {i // i ∉ S} => μ i)
  have hw (x : ∀ i, X i) : (FiniteProbabilityWeights.pi μ).weight x =
      pS.weight (fun i => x i) * pC.weight (fun i => x i) := by
    have hu : @Finset.univ S (Subtype.fintype (fun i : I => i ∈ S)) =
        @Finset.univ S (Finset.Subtype.fintype S) := by
      ext i
      simp only [Finset.mem_univ]
    simpa only [pS, pC, FiniteProbabilityWeights.pi, hu] using
      (Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S) (fun i => (μ i).weight (x i))).symm
  calc
    (FiniteProbabilityWeights.pi μ).mean (fun x => g (fun i => x i)) =
        ∑ z : (∀ i : S, X i) × (∀ i : {i // i ∉ S}, X i),
          pS.weight z.1 * pC.weight z.2 * g z.1 := by
      apply Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) X)
      intro x
      change (FiniteProbabilityWeights.pi μ).weight x * g (fun i => x i) =
        pS.weight (fun i => x i) * pC.weight (fun i => x i) * g (fun i => x i)
      rw [hw]
    _ = pS.mean g := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      calc
        (∑ v, pS.weight z * pC.weight v * g z) = pS.weight z * g z * ∑ v, pC.weight v := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v _
          ring
        _ = pS.weight z * g z := by rw [pC.total, mul_one]

theorem productMean_of_depends (S : Finset I) (f : (∀ i, X i) → ℝ)
    (hf : ProductDependsOn S f) (base : ∀ i, X i) :
    (FiniteProbabilityWeights.pi μ).mean f =
      (FiniteProbabilityWeights.pi (fun i : S => μ i)).mean
        (fun z => f (productSubtypePoint S z base)) := by
  rw [← productMean_restrict μ S]
  congr 1
  funext x
  exact (hf.subtypePoint x base).symm

end Erdos3

end

section

namespace Erdos3

variable {I J : Type*} [DecidableEq I] [Fintype J] {X : I → Type*}

noncomputable abbrev productTupleIndexEquiv (a : J → I) (ha : Function.Injective a) :
    J ≃ ↥(Finset.univ.image a) :=
  Equiv.ofBijective (fun j => ⟨a j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
    ⟨fun _ _ h => ha (congrArg Subtype.val h), by
      intro i
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
      exact ⟨j, Subtype.ext hj⟩⟩

noncomputable def productTuplePoint (a : J → I) (ha : Function.Injective a)
    (v : ∀ j, X (a j)) (base : ∀ i, X i) : ∀ i, X i :=
  productSubtypePoint (Finset.univ.image a)
    (Equiv.piCongrLeft (fun i : ↥(Finset.univ.image a) => X i)
      (productTupleIndexEquiv a ha) v) base

theorem productTuplePoint_apply (a : J → I) (ha : Function.Injective a)
    (v : ∀ j, X (a j)) (base : ∀ i, X i) (j : J) :
    productTuplePoint a ha v base (a j) = v j := by
  unfold productTuplePoint
  exact (productSubtypePoint_apply_mem (Finset.univ.image a) _ base
    (productTupleIndexEquiv a ha j)).trans
      (Equiv.piCongrLeft_apply_apply (fun i : ↥(Finset.univ.image a) => X i)
        (productTupleIndexEquiv a ha) v j)

theorem ProductDependsOn.tuplePoint {a : J → I} (ha : Function.Injective a)
    {f : (∀ i, X i) → ℝ} (hf : ProductDependsOn (Finset.univ.image a) f)
    (x base : ∀ i, X i) : f (productTuplePoint a ha (fun j => x (a j)) base) = f x := by
  apply hf
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  exact productTuplePoint_apply a ha _ base j

end Erdos3

end

section

namespace Erdos3

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X : I → Type*} [∀ i, Fintype (X i)]

theorem productMean_tuple (μ : ∀ i, FiniteProbabilityWeights (X i))
    (a : J → I) (ha : Function.Injective a) (f : (∀ i, X i) → ℝ)
    (hf : ProductDependsOn (Finset.univ.image a) f) (base : ∀ i, X i) :
    (FiniteProbabilityWeights.pi (fun j => μ (a j))).mean
      (fun v => f (productTuplePoint a ha v base)) = (FiniteProbabilityWeights.pi μ).mean f := by
  rw [productMean_of_depends μ (Finset.univ.image a) f hf base]
  let e := productTupleIndexEquiv a ha
  let eP := Equiv.piCongrLeft (fun i : ↥(Finset.univ.image a) => X i) e
  have h := productMean_reindex (fun i : ↥(Finset.univ.image a) => μ i) e
    (fun v => f (productTuplePoint a ha v base))
  have he (x : ∀ i : ↥(Finset.univ.image a), X i) :
      productTuplePoint a ha (fun j => x (e j)) base =
        productSubtypePoint (Finset.univ.image a) x base := by
    change productSubtypePoint (Finset.univ.image a) (eP (eP.symm x)) base = _
    rw [eP.apply_symm_apply]
  simp_rw [he] at h
  exact h.symm

end Erdos3

end

section

namespace Erdos3

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X : I → Type*} [∀ i, Fintype (X i)]

theorem productMean_pullback (μ : ∀ i, FiniteProbabilityWeights (X i))
    (a : J → I) (ha : Function.Injective a) (base : ∀ i, X i)
    (g : (∀ j, X (a j)) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => g (fun j => x (a j))) =
      (FiniteProbabilityWeights.pi (fun j => μ (a j))).mean g := by
  have hd : ProductDependsOn (Finset.univ.image a) (fun x => g (fun j => x (a j))) := by
    intro x y h
    apply congrArg g
    funext j
    exact h (a j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have h := productMean_tuple μ a ha (fun x => g (fun j => x (a j))) hd base
  simpa only [productTuplePoint_apply] using h.symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.MixedDensityInterpolation
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

noncomputable def mixedCoefficientDensity {I J : Type*} [Fintype I] [Fintype J]
    (c w : I → ℝ) (p : J → PMF ℤ) (x : (I → ℝ) × (J → ℤ)) : ℝ :=
  affineProductProfile c w x.1 * ∏ j, (p j (x.2 j)).toReal

noncomputable def mixedCoefficientLaw {I J : Type*} [Fintype I] [Fintype J]
    (c w : I → ℝ) (p : J → PMF ℤ) : Measure ((I → ℝ) × (J → ℤ)) :=
  (Measure.pi (fun i => affineCoefficientMeasure (c i) (w i))).prod
    (Measure.pi (fun j => (p j).toMeasure))

theorem mixedCoefficientLaw_probability {I J : Type*} [Fintype I] [Fintype J]
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : J → PMF ℤ) :
    IsProbabilityMeasure (mixedCoefficientLaw c w p) := by
  let : ∀ i, IsProbabilityMeasure (affineCoefficientMeasure (c i) (w i)) :=
    fun i => affineCoefficientMeasure_probability (c i) (hw i)
  unfold mixedCoefficientLaw
  infer_instance

theorem mixedCoefficientDensity_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : J → PMF ℤ) (x : (I → ℝ) × (J → ℤ)) :
    0 ≤ mixedCoefficientDensity c w p x :=
  mul_nonneg (affineProductProfile_nonneg c w hw x.1)
    (Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg))

theorem mixedCoefficientDensity_integrable {I J : Type*} [Fintype I] [Fintype J]
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : J → PMF ℤ) :
    Integrable (mixedCoefficientDensity c w p)
      ((volume : Measure (I → ℝ)).prod (Measure.pi (fun _ : J => (Measure.count : Measure ℤ)))) :=
  (affineProductProfile_integrable c w hw).mul_prod
    (Integrable.fintype_prod_dep (fun j => pmf_real_integrable (p j)))

theorem mixedCoefficientLaw_density {I J : Type*} [Fintype I] [Fintype J]
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : J → PMF ℤ) :
    mixedCoefficientLaw c w p =
      realDensityMeasure
        ((volume : Measure (I → ℝ)).prod (Measure.pi (fun _ : J => (Measure.count : Measure ℤ))))
        (mixedCoefficientDensity c w p) := by
  have hc : Measure.pi (fun i => affineCoefficientMeasure (c i) (w i)) =
      realDensityMeasure volume (affineProductProfile c w) :=
    independentCoordinateDensity_measure (fun i => affineProbabilityProfile (c i) (w i))
      (fun i => affineProbabilityProfile_integrable (c i) (hw i))
      (fun i => affineProbabilityProfile_nonneg (c i) (hw i))
      (fun i => affineProbabilityProfile_integral (c i) (hw i))
  rw [mixedCoefficientLaw, hc, independentIntegerLaw_density]
  exact binaryDensity_measure _ _ _ _ (affineProductProfile_contDiff c w).continuous.measurable
    (measurable_of_countable _) (affineProductProfile_nonneg c w hw)

theorem mixedCoefficientDensity_integral {I J : Type*} [Fintype I] [Fintype J]
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : J → PMF ℤ) :
    (∫ x, mixedCoefficientDensity c w p x
      ∂((volume : Measure (I → ℝ)).prod (Measure.pi (fun _ : J => (Measure.count : Measure ℤ))))) = 1 := by
  let := mixedCoefficientLaw_probability c w hw p
  have h := realDensityMeasure_real_univ _ (mixedCoefficientDensity c w p)
    (mixedCoefficientDensity_integrable c w hw p) (mixedCoefficientDensity_nonneg c w hw p)
  rw [← mixedCoefficientLaw_density c w hw p] at h
  change ((mixedCoefficientLaw c w p) Set.univ).toReal = _ at h
  rw [measure_univ, ENNReal.toReal_one] at h
  exact h.symm

theorem mixedCoefficientDensity_support {I J : Type*} [Fintype I] [Fintype J]
    (c w : I → ℝ) (p : J → PMF ℤ) (x : (I → ℝ) × (J → ℤ)) :
    mixedCoefficientDensity c w p x ≠ 0 ↔
      (∀ i, affineProbabilityProfile (c i) (w i) (x.1 i) ≠ 0) ∧
      (∀ j, x.2 j ∈ (p j).support) := by
  classical
  simp only [mixedCoefficientDensity, affineProductProfile, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  constructor
  · intro h hz
    exact h (by rw [hz]; exact ENNReal.toReal_zero)
  · intro h
    exact (ENNReal.toReal_pos h ((p j).apply_ne_top _)).ne'

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def constantCoefficientDensity {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (K δ : J → ℝ) (hK : ∀ j, 0 < K j) (hδ : ∀ j, 0 < δ j) :
    ((I → ℝ) × (J → ℤ)) → ℝ :=
  mixedCoefficientDensity (fun _ => 0) w (fun j => constantIntegerPMF (K j) (δ j) (hK j) (hδ j))

theorem constantCoefficientDensity_support {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (K δ : J → ℝ)
    (hK : ∀ j, 0 < K j) (hδ : ∀ j, 0 < δ j) {x : (I → ℝ) × (J → ℤ)}
    (hx : constantCoefficientDensity w K δ hK hδ x ≠ 0) :
    (∀ i, |x.1 i| < 3 * w i / 4) ∧ (∀ j, |(x.2 j : ℝ) / K j| < 3 * δ j / 4) := by
  have h := (mixedCoefficientDensity_support (fun _ => 0) w
    (fun j => constantIntegerPMF (K j) (δ j) (hK j) (hδ j)) x).mp hx
  exact ⟨fun i => by simpa only [sub_zero] using affineProbabilityProfile_support 0 (hw i) (h.1 i),
    fun j => constantIntegerPMF_support (K j) (δ j) (hK j) (hδ j) (h.2 j)⟩

theorem constantCoefficientDensity_cap {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (K δ : J → ℝ)
    (hK : ∀ j, 0 < K j) (hδ : ∀ j, 0 < δ j) {v B : ℝ}
    (hB : 0 ≤ B) (hvolume : v ≤ B * ∏ j, K j) (x : (I → ℝ) × (J → ℤ)) :
    v * constantCoefficientDensity w K δ hK hδ x ≤
      B * profileWidthFactor w * ∏ j, (8 * (probabilityProfileLipschitz : ℝ) / δ j) := by
  let p : J → PMF ℤ := fun j => constantIntegerPMF (K j) (δ j) (hK j) (hδ j)
  let f := affineProductProfile (fun _ => 0) w x.1
  have hf0 : 0 ≤ f := affineProductProfile_nonneg _ w hw x.1
  have hfcap : f ≤ profileWidthFactor w := by
    exact (le_abs_self f).trans (affineProductProfile_norm_le (fun _ => 0) w hw x.1)
  have hg0 : 0 ≤ ∏ j, (p j (x.2 j)).toReal :=
    Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hscaled0 : 0 ≤ ∏ j, K j * (p j (x.2 j)).toReal :=
    Finset.prod_nonneg (fun j _ => mul_nonneg (hK j).le ENNReal.toReal_nonneg)
  have hscaled : (∏ j, K j * (p j (x.2 j)).toReal) ≤
      ∏ j, (8 * (probabilityProfileLipschitz : ℝ) / δ j) :=
    Finset.prod_le_prod₀ (fun j _ => mul_nonneg (hK j).le ENNReal.toReal_nonneg)
      (fun j _ => constantIntegerPMF_cap (K j) (δ j) (hK j) (hδ j) (x.2 j))
  change v * (f * ∏ j, (p j (x.2 j)).toReal) ≤ _
  calc
    _ ≤ (B * ∏ j, K j) * (f * ∏ j, (p j (x.2 j)).toReal) :=
      mul_le_mul_of_nonneg_right hvolume (mul_nonneg hf0 hg0)
    _ = B * (f * ∏ j, K j * (p j (x.2 j)).toReal) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ ≤ B * (profileWidthFactor w * ∏ j, (8 * (probabilityProfileLipschitz : ℝ) / δ j)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hfcap hscaled hscaled0 (profileWidthFactor_pos w hw).le) hB
    _ = _ := by ring

theorem constantCoefficientDensity_buffer {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (K δ : J → ℝ)
    (hK : ∀ j, 0 < K j) (hδ : ∀ j, 0 < δ j) {R : ℝ} (hR : 0 ≤ R)
    (hwR : ∀ i, w i ≤ R) (hδR : ∀ j, δ j ≤ R) {x : (I → ℝ) × (J → ℤ)}
    (hx : constantCoefficientDensity w K δ hK hδ x ≠ 0) :
    ‖x.1‖ ≤ 3 * R / 4 ∧ ‖fun j => (x.2 j : ℝ) / K j‖ ≤ 3 * R / 4 := by
  have h := constantCoefficientDensity_support w hw K δ hK hδ hx
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    linarith [h.1 i, hwR i]
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    rw [Real.norm_eq_abs]
    linarith [h.2 j, hδR j]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

variable {I Z : Type*} [Fintype I] [Fintype Z]

noncomputable def mixedDensityInterpolation (c w : I → ℝ) (f : Z → ℝ → ℝ)
    (x : (I → ℝ) × (Z → ℝ)) : ℝ :=
  affineProductProfile c w x.1 * ∏ j, f j (x.2 j)

theorem mixedDensityInterpolation_grid (c w : I → ℝ) (f : Z → ℝ → ℝ)
    (K : Z → ℝ) (p : Z → PMF ℤ) (hf : ∀ j (k : ℤ), f j ((k : ℝ) / K j) = K j * (p j k).toReal)
    (u : I → ℝ) (z : Z → ℤ) :
    mixedDensityInterpolation c w f (u, fun j => (z j : ℝ) / K j) =
      (∏ j, K j) * mixedCoefficientDensity c w p (u, z) := by
  simp only [mixedDensityInterpolation, mixedCoefficientDensity, hf, Finset.prod_mul_distrib]
  ring

theorem mixedDensityInterpolation_bounds (c w : I → ℝ) (f : Z → ℝ → ℝ)
    {δ B L : ℝ≥0} (hδ : 0 < δ) (hw : ∀ i, (δ : ℝ) ≤ w i) (hB : 1 ≤ B)
    (hf : ∀ j, LipschitzWith L (f j)) (hb : ∀ j x, 0 ≤ f j x ∧ f j x ≤ B) :
    (∀ x, 0 ≤ mixedDensityInterpolation c w f x ∧
      mixedDensityInterpolation c w f x ≤ (δ : ℝ)⁻¹^Fintype.card I * (B : ℝ)^Fintype.card Z) ∧
    LipschitzWith (δ⁻¹^Fintype.card I * (Fintype.card Z * L * B^Fintype.card Z) +
      B^Fintype.card Z * affineProductProfileLip I δ) (mixedDensityInterpolation c w f) := by
  have hδr : (0 : ℝ) < δ := hδ
  have hwpos : ∀ i, 0 < w i := fun i => hδr.trans_le (hw i)
  have hp (j : Z) : LipschitzWith L (fun x : (I → ℝ) × (Z → ℝ) => f j (x.2 j)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact ((hf j).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      ((dist_le_pi_dist x.2 y.2 j).trans (le_max_right _ _)) L.coe_nonneg)
  obtain ⟨hprod, hlprod⟩ := bounded_lipschitz_real_prod
    (fun j (x : (I → ℝ) × (Z → ℝ)) => f j (x.2 j)) hB hp
    (fun j x => by rw [abs_of_nonneg (hb j _).1]; exact (hb j _).2)
  have hlcont : LipschitzWith (affineProductProfileLip I δ)
      (fun x : (I → ℝ) × (Z → ℝ) => affineProductProfile c w x.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact ((affineProductProfile_lipschitz c w hδ hw).dist_le_mul x.1 y.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (NNReal.coe_nonneg _))
  have hc (x : (I → ℝ) × (Z → ℝ)) :
      |affineProductProfile c w x.1| ≤ ((δ⁻¹^Fintype.card I : ℝ≥0) : ℝ) := by
    simpa only [Real.norm_eq_abs, NNReal.coe_pow, NNReal.coe_inv] using
      affineProductProfile_cap c w hδr hw x.1
  refine ⟨?_, lipschitz_real_mul_of_bounds _ _ hlcont hlprod hc ?_⟩
  · intro x
    have h0 : 0 ≤ ∏ j, f j (x.2 j) := Finset.prod_nonneg (fun j _ => (hb j _).1)
    refine ⟨mul_nonneg (affineProductProfile_nonneg c w hwpos x.1) h0, ?_⟩
    have ha := hc x
    have hz := hprod x
    rw [abs_of_nonneg (affineProductProfile_nonneg c w hwpos x.1)] at ha
    rw [abs_of_nonneg h0] at hz
    exact mul_le_mul ha hz h0 (by positivity)
  · intro x
    simpa only [NNReal.coe_pow] using hprod x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PerturbationCoefficientLaw
noncomputable section
namespace OAI

section

namespace Erdos3

theorem affinePerturbation_scaled_support {ε S x : ℝ} (hε : 0 < ε) (hS : 0 < S)
    (hx : affineProbabilityProfile 0 (ε / S) x ≠ 0) : |x| * S < 3 * ε / 4 := by
  have hb := affineProbabilityProfile_support 0 (div_pos hε hS) hx
  simp only [sub_zero] at hb
  have he := mul_lt_mul_of_pos_right hb hS
  have hs : 3 * (ε / S) / 4 * S = 3 * ε / 4 := by field_simp
  rwa [hs] at he

theorem integerPerturbation_scaled_support {K ε S : ℝ} (hK : 0 < K) (hε : 0 < ε) (hS : 0 < S)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (ε / S) * K) {k : ℤ}
    (hk : k ∈ (normalizedIntegerPMF K 0 (ε / S) hK (div_pos hε hS) hlarge).support) :
    |(k : ℝ) / K| * S < 3 * ε / 4 := by
  have hb := normalizedIntegerPMF_support K 0 (ε / S) hK (div_pos hε hS) hlarge hk
  simp only [sub_zero] at hb
  have he := mul_lt_mul_of_pos_right hb hS
  have hs : 3 * (ε / S) / 4 * S = 3 * ε / 4 := by field_simp
  rwa [hs] at he

theorem enormousPerturbation_large {V : Type*} (T : V → ℝ) (hT : ∀ i, 0 < T i)
    {K L ε : ℝ} {s : ℕ} (hL : 1 ≤ L) (hε : 0 < ε) (hTL : ∀ i, T i ≤ L)
    (hK : L ^ (s + 1) ≤ K) (hεL : 8 * (probabilityProfileLipschitz : ℝ) ≤ ε * L)
    (e : V →₀ ℕ) (he : e.sum (fun _ n => n) ≤ s) :
    8 * (probabilityProfileLipschitz : ℝ) ≤ (ε / monomialScale T e) * K := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hS := monomialScale_pos T hT e
  have hSL : L * monomialScale T e ≤ K := by
    calc
      _ ≤ L * L ^ s := mul_le_mul_of_nonneg_left
        (monomialScale_le_uniform_pow T (fun i => (hT i).le) hL hTL e he) hL0
      _ = L ^ (s + 1) := by rw [pow_succ]; ring
      _ ≤ K := hK
  have hb := mul_le_mul_of_nonneg_left hSL hε.le
  have hstep : ε * L ≤ (ε / monomialScale T e) * K := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hS).mpr
    nlinarith
  exact hεL.trans hstep

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedCoefficientCounting
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem integerCoordinate_count {J : Type*} [Fintype J] :
    Measure.pi (fun _ : J => (Measure.count : Measure ℤ)) = (Measure.count : Measure (J → ℤ)) := by
  apply Measure.ext_of_singleton
  intro z
  simp only [Measure.pi_singleton, Measure.count_singleton, Finset.prod_const_one]

theorem mixedCoefficientLaw_count_density {I J : Type*} [Fintype I] [Fintype J]
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : J → PMF ℤ) :
    mixedCoefficientLaw c w p =
      realDensityMeasure ((volume : Measure (I → ℝ)).prod (Measure.count : Measure (J → ℤ)))
        (mixedCoefficientDensity c w p) := by
  simpa only [integerCoordinate_count] using mixedCoefficientLaw_density c w hw p

theorem mixedCoefficientDensity_count_integral {I J : Type*} [Fintype I] [Fintype J]
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : J → PMF ℤ) :
    (∫ x, mixedCoefficientDensity c w p x
      ∂((volume : Measure (I → ℝ)).prod (Measure.count : Measure (J → ℤ)))) = 1 := by
  simpa only [integerCoordinate_count] using mixedCoefficientDensity_integral c w hw p

theorem mixedCoefficientDensity_sheet_integral {I J : Type*} [Fintype I] [Fintype J]
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : J → PMF ℤ) :
    (∑' z : J → ℤ, ∫ u : I → ℝ, mixedCoefficientDensity c w p (u, z)) = 1 := by
  have hi := mixedCoefficientDensity_integrable c w hw p
  rw [integerCoordinate_count] at hi
  have hm := mixedCoefficientDensity_count_integral c w hw p
  rw [integral_prod_symm _ hi, integral_countable hi.integral_prod_right] at hm
  simpa only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul] using hm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PrincipalSamplingScale
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def principalSamplingGapRatio (γ : ℝ) : ℕ :=
  ⌈max 1 (16 * (probabilityProfileLipschitz : ℝ) / γ)⌉₊

theorem principalSamplingGapRatio_one_le (γ : ℝ) : 1 ≤ principalSamplingGapRatio γ := by
  have h : (1 : ℝ) ≤ (principalSamplingGapRatio γ : ℝ) :=
    (le_max_left _ _).trans (Nat.le_ceil _)
  exact_mod_cast h

theorem principalSamplingGapRatio_width {γ : ℝ} (hγ : 0 < γ) :
    16 * (probabilityProfileLipschitz : ℝ) ≤ γ * principalSamplingGapRatio γ := by
  have h : 16 * (probabilityProfileLipschitz : ℝ) / γ ≤ (principalSamplingGapRatio γ : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  have hb := (div_le_iff₀ hγ).mp h
  nlinarith

theorem exists_principal_sampling_scale {I : Type*} [Fintype I]
    (K : I → ℝ) (hK : ∀ i, 0 < K i) (h : I → ℕ) (hh : ∀ i, 1 ≤ h i)
    (L₀ : ℕ) (hL₀ : 0 < L₀) {γ : ℝ} (hγ : 0 < γ) :
    ∃ L : ℕ, 0 < L ∧ L₀ ≤ L ∧ L ≤ L₀ * principalSamplingGapRatio γ ^ Fintype.card I ∧
      ∀ i, (L : ℝ) ^ h i < K i → ∃ p : PMF ℤ,
        (∀ k, (p k).toReal =
          smoothProbabilityProfile
            (((k : ℝ) - (3 * γ / 2) * (K i / (L : ℝ) ^ h i)) /
              ((γ / 2) * (K i / (L : ℝ) ^ h i))) /
            shiftedSmoothSampleSum ((3 * γ / 2) * (K i / (L : ℝ) ^ h i))
              ((γ / 2) * (K i / (L : ℝ) ^ h i))) ∧
        (∀ k ∈ p.support, γ < (L : ℝ) ^ h i * (k : ℝ) / K i ∧
          (L : ℝ) ^ h i * (k : ℝ) / K i < 2 * γ) := by
  obtain ⟨L, hL, hlo, hhi, hgap⟩ := exists_integer_coefficient_scale_gap K h L₀
    (principalSamplingGapRatio γ) hL₀ (principalSamplingGapRatio_one_le γ)
  refine ⟨L, hL, hlo, hhi, ?_⟩
  intro i hi
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hA : (1 : ℝ) ≤ principalSamplingGapRatio γ := by
    exact_mod_cast principalSamplingGapRatio_one_le γ
  have hlarge := coefficient_gap_principal_width hLr hA hγ (hh i) (hgap i hi)
    (principalSamplingGapRatio_width hγ)
  refine ⟨principalIntegerPMF (K i) ((L : ℝ) ^ h i) γ (hK i) (pow_pos hLr _) hγ hlarge, ?_, ?_⟩
  · intro k
    exact normalizedIntegerPMF_apply _ _ _ _ _ _ k
  · intro k hk
    exact principalIntegerPMF_support (hK i) (pow_pos hLr _) hγ hlarge hk

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerAxisTailLaw
noncomputable section
namespace OAI

section

namespace Erdos3

theorem integerAxisTail_width {V : Type*} (T : V → ℝ) (hT : ∀ v, 0 < T v)
    {K L s : ℕ} (hL : 0 < L) (hTL : ∀ v, T v ≤ L) {ε : ℝ} (hε : 0 < ε)
    (hεL : 8 * (probabilityProfileLipschitz : ℝ) ≤ ε * L)
    (e : V →₀ ℕ) (he : e.sum (fun _ n => n) ≤ s) (ha : L ^ (s + 1) < K) :
    8 * (probabilityProfileLipschitz : ℝ) ≤ (ε / monomialScale T e) * K := by
  apply enormousPerturbation_large T hT (by exact_mod_cast hL) hε hTL
  · exact_mod_cast ha.le
  · exact hεL
  · exact he

noncomputable def integerAxisTailPMF {V : Type*} (T : V → ℝ) (hT : ∀ v, 0 < T v)
    (K L s : ℕ) (hK : 0 < K) (hL : 0 < L) (hTL : ∀ v, T v ≤ L) (ε : ℝ) (hε : 0 < ε)
    (hεL : 8 * (probabilityProfileLipschitz : ℝ) ≤ ε * L)
    (e : V →₀ ℕ) (he : e.sum (fun _ n => n) ≤ s) : PMF ℤ :=
  if ha : L ^ (s + 1) < K then
    normalizedIntegerPMF K 0 (ε / monomialScale T e) (by exact_mod_cast hK)
      (div_pos hε (monomialScale_pos T hT e)) (integerAxisTail_width T hT hL hTL hε hεL e he ha)
  else PMF.pure 0

theorem integerAxisTailPMF_small {V : Type*} (T : V → ℝ) (hT : ∀ v, 0 < T v)
    {K L s : ℕ} (hK : 0 < K) (hL : 0 < L) (hTL : ∀ v, T v ≤ L) {ε : ℝ} (hε : 0 < ε)
    (hεL : 8 * (probabilityProfileLipschitz : ℝ) ≤ ε * L)
    (e : V →₀ ℕ) (he : e.sum (fun _ n => n) ≤ s) (ha : K ≤ L ^ (s + 1)) :
    integerAxisTailPMF T hT K L s hK hL hTL ε hε hεL e he = PMF.pure 0 := by
  simp [integerAxisTailPMF, Nat.not_lt.mpr ha]

theorem integerAxisTailPMF_support {V : Type*} (T : V → ℝ) (hT : ∀ v, 0 < T v)
    {K L s : ℕ} (hK : 0 < K) (hL : 0 < L) (hTL : ∀ v, T v ≤ L) {ε : ℝ} (hε : 0 < ε)
    (hεL : 8 * (probabilityProfileLipschitz : ℝ) ≤ ε * L)
    (e : V →₀ ℕ) (he : e.sum (fun _ n => n) ≤ s) {k : ℤ}
    (hk : k ∈ (integerAxisTailPMF T hT K L s hK hL hTL ε hε hεL e he).support) :
    |(k : ℝ) / K| * monomialScale T e < 3 * ε / 4 := by
  by_cases ha : L ^ (s + 1) < K
  · simp only [integerAxisTailPMF, ha, ↓reduceDIte] at hk
    exact integerPerturbation_scaled_support (by exact_mod_cast hK) hε
      (monomialScale_pos T hT e) (integerAxisTail_width T hT hL hTL hε hεL e he ha) hk
  · rw [integerAxisTailPMF_small T hT hK hL hTL hε hεL e he (Nat.le_of_not_gt ha)] at hk
    have hk0 : k = 0 := by simpa only [PMF.support_pure, Set.mem_singleton_iff] using hk
    subst k
    simp only [Int.cast_zero, zero_div, abs_zero, zero_mul]
    positivity

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.OrthonormalMixedLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Module
open scoped BigOperators

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I] [Fintype J]

noncomputable def orthonormalMixedChart (b : OrthonormalBasis I ℝ E) :
    ((I → ℝ) × (J → ℤ)) ≃ᵐ (E × (J → ℤ)) :=
  (orthonormalChart b).toHomeomorph.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl _)

theorem orthonormalMixedChart_measurePreserving (b : OrthonormalBasis I ℝ E) :
    MeasurePreserving (orthonormalMixedChart (J := J) b)
      ((volume : Measure (I → ℝ)).prod Measure.count) (volume.prod Measure.count) :=
  (orthonormalChart_measurePreserving b).prod (MeasurePreserving.id Measure.count)

noncomputable def orthonormalMixedDensity (b : OrthonormalBasis I ℝ E)
    (c w : I → ℝ) (p : J → PMF ℤ) (x : E × (J → ℤ)) : ℝ :=
  mixedCoefficientDensity c w p ((orthonormalMixedChart b).symm x)

omit [FiniteDimensional ℝ E] in
theorem orthonormalMixedDensity_measurable (b : OrthonormalBasis I ℝ E)
    (c w : I → ℝ) (p : J → PMF ℤ) : Measurable (orthonormalMixedDensity b c w p) := by
  have hf : Measurable (mixedCoefficientDensity c w p) :=
    binaryDensity_measurable (affineProductProfile_contDiff c w).continuous.measurable
      (measurable_of_countable (fun z : J → ℤ => ∏ j, (p j (z j)).toReal))
  exact hf.comp (orthonormalMixedChart b).symm.measurable

omit [FiniteDimensional ℝ E] in
theorem orthonormalMixedDensity_nonneg (b : OrthonormalBasis I ℝ E)
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : J → PMF ℤ) (x) :
    0 ≤ orthonormalMixedDensity b c w p x := mixedCoefficientDensity_nonneg c w hw p _

theorem orthonormalMixedDensity_law (b : OrthonormalBasis I ℝ E)
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : J → PMF ℤ) :
    Measure.map (orthonormalMixedChart b) (mixedCoefficientLaw c w p) =
      realDensityMeasure (volume.prod Measure.count) (orthonormalMixedDensity b c w p) := by
  rw [mixedCoefficientLaw_count_density c w hw p,
    realDensityMeasure_map_equiv (orthonormalMixedChart b),
    (orthonormalMixedChart_measurePreserving b).map_eq]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerAxisPrincipalLaw
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def integerAxisSideLength (h K L : ℕ) (γ : ℝ) : ℕ :=
  if L ^ h < K then L else inactiveSideLength h K (inactiveDenominator γ)

theorem integerAxisSideLength_pos {h K L : ℕ} (hh : 0 < h) (hL : 0 < L) (γ : ℝ) :
    0 < integerAxisSideLength h K L γ := by
  unfold integerAxisSideLength
  split_ifs
  · exact hL
  · exact inactiveSideLength_pos hh (inactiveDenominator_pos γ)

theorem integerAxisSideLength_le {h K L : ℕ} (hh : 0 < h) (hL : 0 < L) (γ : ℝ) :
    integerAxisSideLength h K L γ ≤ L := by
  unfold integerAxisSideLength
  split_ifs with ha
  · exact le_rfl
  · exact inactiveSideLength_le hh hL (Nat.le_of_not_gt ha)

theorem integerAxisPrincipal_width {h K L : ℕ} (hh : 0 < h) (hL : 0 < L)
    {γ : ℝ} (hγ : 0 < γ)
    (hgap : (principalSamplingGapRatio γ * L) ^ h ≤ K) :
    8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * ((K : ℝ) / (L : ℝ) ^ h) := by
  apply coefficient_gap_principal_width (A := (principalSamplingGapRatio γ : ℝ)) (by exact_mod_cast hL)
    (by exact_mod_cast principalSamplingGapRatio_one_le γ) hγ hh
  · exact_mod_cast hgap
  · exact principalSamplingGapRatio_width hγ

noncomputable def integerAxisPrincipalPMF (h K L : ℕ) (hh : 0 < h) (hK : 0 < K)
    (hL : 0 < L) (γ : ℝ) (hγ : 0 < γ)
    (hgap : L ^ h < K → (principalSamplingGapRatio γ * L) ^ h ≤ K) : PMF ℤ :=
  if ha : L ^ h < K then
    principalIntegerPMF K ((L : ℝ) ^ h) γ (by exact_mod_cast hK)
      (pow_pos (by exact_mod_cast hL) _) hγ (integerAxisPrincipal_width hh hL hγ (hgap ha))
  else inactivePrincipalPMF K (inactiveDenominator γ)

theorem integerAxisPrincipalPMF_active {h K L : ℕ} (hh : 0 < h) (hK : 0 < K)
    (hL : 0 < L) {γ : ℝ} (hγ : 0 < γ)
    (hgap : L ^ h < K → (principalSamplingGapRatio γ * L) ^ h ≤ K) (ha : L ^ h < K)
    {k : ℤ} (hk : k ∈ (integerAxisPrincipalPMF h K L hh hK hL γ hγ hgap).support) :
    γ < (L : ℝ) ^ h * (k : ℝ) / K ∧ (L : ℝ) ^ h * (k : ℝ) / K < 2 * γ := by
  simp only [integerAxisPrincipalPMF, ha, ↓reduceDIte] at hk
  exact principalIntegerPMF_support (by exact_mod_cast hK)
    (pow_pos (by exact_mod_cast hL) _) hγ (integerAxisPrincipal_width hh hL hγ (hgap ha)) hk

theorem integerAxisPrincipalPMF_inactive {h K L : ℕ} (hh : 0 < h) (hK : 0 < K)
    (hL : 0 < L) {γ : ℝ} (hγ : 0 < γ)
    (hgap : L ^ h < K → (principalSamplingGapRatio γ * L) ^ h ≤ K) (ha : K ≤ L ^ h) :
    integerAxisPrincipalPMF h K L hh hK hL γ hγ hgap =
      inactivePrincipalPMF K (inactiveDenominator γ) := by
  simp [integerAxisPrincipalPMF, Nat.not_lt.mpr ha]

theorem integerAxisPrincipalPMF_bound {h K L : ℕ} (hh : 0 < h) (hK : 0 < K)
    (hL : 0 < L) {γ : ℝ} (hγ : 0 < γ)
    (hgap : L ^ h < K → (principalSamplingGapRatio γ * L) ^ h ≤ K)
    {k : ℤ} (hk : k ∈ (integerAxisPrincipalPMF h K L hh hK hL γ hγ hgap).support) :
    |(k : ℝ) / K| * (integerAxisSideLength h K L γ : ℝ) ^ h ≤ 2 * γ := by
  by_cases ha : L ^ h < K
  · have hb := integerAxisPrincipalPMF_active hh hK hL hγ hgap ha hk
    have he : |(k : ℝ) / K| * (L : ℝ) ^ h = |(L : ℝ) ^ h * (k : ℝ) / K| := by
      calc
        _ = |((k : ℝ) / K) * (L : ℝ) ^ h| := by
          rw [abs_mul, abs_of_pos (pow_pos (show (0 : ℝ) < L by exact_mod_cast hL) h)]
        _ = _ := by congr 1; ring
    simp only [integerAxisSideLength, ha, ↓reduceIte]
    rw [he, abs_of_pos (hγ.trans hb.1)]
    exact hb.2.le
  · rw [integerAxisPrincipalPMF_inactive hh hK hL hγ hgap (Nat.le_of_not_gt ha)] at hk
    rw [inactivePrincipalPMF_support hk]
    simp only [integerAxisSideLength, ha, ↓reduceIte, abs_div,
      abs_of_pos (show (0 : ℝ) < K by exact_mod_cast hK)]
    calc
      _ = |(inactivePrincipalCoefficient K (inactiveDenominator γ) : ℝ)| *
          (inactiveSideLength h K (inactiveDenominator γ) : ℝ) ^ h / K := by ring
      _ ≤ 1 / (inactiveDenominator γ : ℝ) :=
        inactivePrincipal_scaled_upper hh hK (inactiveDenominator_pos γ)
      _ ≤ γ := inactiveDenominator_bound hγ
      _ ≤ 2 * γ := by linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.IntegerPolynomialActiveProfileSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def monomialExponentSet {J K : Type*} [Fintype J]
    (e : J → K →₀ ℕ) : Finset (K →₀ ℕ) := by
  classical
  exact Finset.univ.image e

noncomputable def scaledAffinePolynomial {J K : Type*} [Fintype J]
    (e : J → K →₀ ℕ) (H : ℝ) (T : K → ℝ) (c w r : J → ℝ) : MvPolynomial K ℝ :=
  monomialArrayPolynomial e (fun j => H*(c j+w j*r j)/monomialScale T (e j))

theorem scaledAffinePolynomial_support {J K : Type*} [Fintype J]
    (e : J → K →₀ ℕ) (H : ℝ) (T : K → ℝ) (c w r : J → ℝ) :
    (scaledAffinePolynomial e H T c w r).support ⊆ monomialExponentSet e := by
  classical
  intro m hm
  obtain ⟨j, rfl⟩ := monomialArrayPolynomial_support_subset e _ hm
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

theorem scaledAffinePolynomial_coeff {J K : Type*} [Fintype J]
    (e : J → K →₀ ℕ) (he : Function.Injective e) (H : ℝ) (T : K → ℝ) (c w r : J → ℝ) (j : J) :
    (scaledAffinePolynomial e H T c w r).coeff (e j) =
      H*(c j+w j*r j)/monomialScale T (e j) :=
  monomialArrayPolynomial_coeff e he _ j

theorem scaledAffinePolynomial_normalized_coeff {J K : Type*} [Fintype J]
    (e : J → K →₀ ℕ) (he : Function.Injective e) (H : ℝ) (hH : H ≠ 0)
    (T : K → ℝ) (hT : ∀ k, 0 < T k) (c w r : J → ℝ) (j : J) :
    (scaledAffinePolynomial e H T c w r).coeff (e j)*monomialScale T (e j)/H = c j+w j*r j := by
  rw [scaledAffinePolynomial_coeff e he]
  field_simp [(monomialScale_pos T hT (e j)).ne']

theorem fixedNonprincipalExponents_degree {J B K : Type*} [Fintype J] [Fintype B]
    (e : J → K →₀ ℕ) (principal : B → K →₀ ℕ) {degree : ℕ}
    (he : ∀ j, (e j).sum (fun _ n => n) ≤ degree) (m : K →₀ ℕ)
    (hm : m ∈ fixedNonprincipalExponents (monomialExponentSet e) principal) :
    m.sum (fun _ n => n) ≤ degree := by
  classical
  have hmem : m ∈ monomialExponentSet e := (Finset.mem_sdiff.mp hm).1
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
  exact he j

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem monomial_abs_le_scale {K : Type*} (T x : K → ℝ) (hx : ∀ k, |x k| ≤ T k)
    (e : K →₀ ℕ) : |∏ k ∈ e.support, x k ^ e k| ≤ monomialScale T e := by
  classical
  rw [Finset.abs_prod]
  change (∏ k ∈ e.support, |x k ^ e k|) ≤ ∏ k ∈ e.support, T k ^ e k
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro k _
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx k) _

theorem monomialArrayPolynomial_box_bound {J K : Type*} [Fintype J]
    (e : J → K →₀ ℕ) (a : J → ℝ) (T x : K → ℝ) (hx : ∀ k, |x k| ≤ T k) :
    |MvPolynomial.eval x (monomialArrayPolynomial e a)| ≤
      ∑ j, |a j| * monomialScale T (e j) := by
  rw [monomialArrayPolynomial_eval]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (monomial_abs_le_scale T x hx (e j)) (abs_nonneg _)

theorem monomialArrayPolynomial_box_budget {J K : Type*} [Fintype J]
    (e : J → K →₀ ℕ) (a B : J → ℝ) (T x : K → ℝ) (hx : ∀ k, |x k| ≤ T k)
    (ha : ∀ j, |a j| * monomialScale T (e j) ≤ B j) :
    |MvPolynomial.eval x (monomialArrayPolynomial e a)| ≤ ∑ j, B j :=
  (monomialArrayPolynomial_box_bound e a T x hx).trans (Finset.sum_le_sum (fun j _ => ha j))

theorem scaledAffinePolynomial_box_bound {J K : Type*} [Fintype J]
    (e : J → K →₀ ℕ) (T : K → ℝ) (hT : ∀ k, 0 < T k) (c w r : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hr : ∀ j, |r j| ≤ 1) (x : K → ℝ) (hx : ∀ k, |x k| ≤ T k) :
    |MvPolynomial.eval x (scaledAffinePolynomial e 1 T c w r)| ≤ ∑ j, (|c j| + w j) := by
  apply monomialArrayPolynomial_box_budget e _ (fun j => |c j| + w j) T x hx
  intro j
  simp only [one_mul, abs_div, abs_of_pos (monomialScale_pos T hT (e j)),
    div_mul_cancel₀ _ (monomialScale_pos T hT (e j)).ne']
  calc
    |c j + w j * r j| ≤ |c j| + |w j * r j| := abs_add_le _ _
    _ ≤ |c j| + w j := by
      rw [abs_mul, abs_of_nonneg (hw j)]
      exact add_le_add le_rfl (mul_le_of_le_one_right (hw j) (hr j))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def integerMonomialArrayPolynomial {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (a : J → ℤ) : MvPolynomial V ℤ :=
  ∑ j, MvPolynomial.monomial (e j) (a j)

theorem integerMonomialArrayPolynomial_map {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (a : J → ℤ) :
    MvPolynomial.map (Int.castRingHom ℝ) (integerMonomialArrayPolynomial e a) =
      monomialArrayPolynomial e (fun j => (a j : ℝ)) := by
  simp only [integerMonomialArrayPolynomial, monomialArrayPolynomial, map_sum,
    MvPolynomial.map_monomial, Int.coe_castRingHom]

theorem integerMonomialArrayPolynomial_normalized_eval {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (a : J → ℤ) (K : ℝ) (x : V → ℤ) :
    MvPolynomial.eval (fun v => (x v : ℝ)) (monomialArrayPolynomial e (fun j => (a j : ℝ) / K)) =
      (MvPolynomial.eval x (integerMonomialArrayPolynomial e a) : ℝ) / K := by
  classical
  simp only [integerMonomialArrayPolynomial, monomialArrayPolynomial, map_sum,
    MvPolynomial.eval_monomial, Finsupp.prod, Int.cast_sum, Int.cast_mul,
    Int.cast_prod, Int.cast_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem integerMonomialArrayPolynomial_degree {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (a : J → ℤ) {s : ℕ} (he : ∀ j, (e j).sum (fun _ n => n) ≤ s) :
    (integerMonomialArrayPolynomial e a).totalDegree ≤ s := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (he j)

end Erdos3

end

section

namespace Erdos3
open MvPolynomial VectorPolynomial
open scoped BigOperators Classical

theorem modularMonomialArrayPolynomial_selected {E K R A : Type*}
    [Fintype E] [Fintype A] [CommRing R] (exponent : E → K →₀ ℕ)
    (slot : A → E) (hinj : Function.Injective slot)
    (fixed : E → R) (c : A → R) :
    (∑ e, MvPolynomial.monomial (exponent e) (Function.extend slot c fixed e)) =
      (∑ e ∈ Finset.univ.filter (fun e => e ∉ Set.range slot),
        MvPolynomial.monomial (exponent e) (fixed e)) +
      ∑ a, MvPolynomial.monomial (exponent (slot a)) (c a) := by
  let F : E → MvPolynomial K R :=
    fun e => MvPolynomial.monomial (exponent e) (Function.extend slot c fixed e)
  have himage : Finset.univ.filter (fun e => e ∈ Set.range slot) = Finset.univ.image slot := by
    ext e
    simp
  have hsum := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun e : E => e ∈ Set.range slot) (f := F)
  rw [himage, Finset.sum_image (fun a _ b _ hab => hinj hab)] at hsum
  have hs : (∑ a, F (slot a)) = ∑ a, MvPolynomial.monomial (exponent (slot a)) (c a) := by
    apply Finset.sum_congr rfl
    intro a _
    simp only [F, hinj.extend_apply]
  have hu : (∑ e ∈ Finset.univ.filter (fun e => e ∉ Set.range slot), F e) =
      ∑ e ∈ Finset.univ.filter (fun e => e ∉ Set.range slot),
        MvPolynomial.monomial (exponent e) (fixed e) := by
    apply Finset.sum_congr rfl
    intro e he
    change MvPolynomial.monomial (exponent e) (Function.extend slot c fixed e) = _
    rw [Function.extend_apply' c fixed e (Finset.mem_filter.mp he).2]
  rw [hs, hu] at hsum
  exact hsum.symm.trans (add_comm _ _)

noncomputable def modularBoundedCoefficientPolynomial {K R : Type*}
    [Fintype K] [CommRing R] (h : ℕ)
    (c : BoundedCoefficientExponent K h → R) : MvPolynomial K R :=
  ∑ e, monomial e.val (c e)

theorem modularBoundedCoefficientPolynomial_degree {K R : Type*}
    [Fintype K] [CommRing R] (h : ℕ)
    (c : BoundedCoefficientExponent K h → R) :
    (modularBoundedCoefficientPolynomial h c).totalDegree ≤ h := by
  unfold modularBoundedCoefficientPolynomial
  apply totalDegree_finsetSum_le
  intro e _
  exact (totalDegree_monomial_le e.val (c e)).trans e.property

theorem modularBoundedCoefficientPolynomial_integer_reduce {K : Type*} [Fintype K]
    (h N : ℕ) (c : BoundedCoefficientExponent K h → ℤ) :
    modularBoundedCoefficientPolynomial h (fun e => (c e : ZMod N)) =
      (integerMonomialArrayPolynomial Subtype.val c).map (Int.castRingHom (ZMod N)) := by
  simp only [modularBoundedCoefficientPolynomial, integerMonomialArrayPolynomial,
    map_sum, MvPolynomial.map_monomial, Int.coe_castRingHom]

noncomputable def modularUnselectedCoefficientPolynomial {K R A : Type*}
    [Fintype K] [Fintype A] [CommRing R] (h : ℕ)
    (slot : A → BoundedCoefficientExponent K h)
    (fixed : BoundedCoefficientExponent K h → R) : MvPolynomial K R :=
  ∑ e ∈ Finset.univ.filter (fun e => e ∉ Set.range slot), monomial e.val (fixed e)

theorem modularBoundedCoefficientPolynomial_selected {K R A : Type*}
    [Fintype K] [Fintype A] [CommRing R] (h : ℕ)
    (slot : A → BoundedCoefficientExponent K h) (hinj : Function.Injective slot)
    (fixed : BoundedCoefficientExponent K h → R) (c : A → R) :
    modularBoundedCoefficientPolynomial h (Function.extend slot c fixed) =
      modularUnselectedCoefficientPolynomial h slot fixed +
        ∑ a, monomial (slot a).val (c a) := by
  let F : BoundedCoefficientExponent K h → MvPolynomial K R :=
    fun e => monomial e.val (Function.extend slot c fixed e)
  have himage : Finset.univ.filter (fun e => e ∈ Set.range slot) = Finset.univ.image slot := by
    ext e
    simp
  have hsum := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun e : BoundedCoefficientExponent K h => e ∈ Set.range slot) (f := F)
  rw [himage, Finset.sum_image (fun a _ b _ hab => hinj hab)] at hsum
  have hselected : (∑ a, F (slot a)) = ∑ a, monomial (slot a).val (c a) := by
    apply Finset.sum_congr rfl
    intro a _
    simp only [F, hinj.extend_apply]
  have hunselected : (∑ e ∈ Finset.univ.filter (fun e => e ∉ Set.range slot), F e) =
      modularUnselectedCoefficientPolynomial h slot fixed := by
    apply Finset.sum_congr rfl
    intro e he
    change MvPolynomial.monomial e.val (Function.extend slot c fixed e) = _
    rw [Function.extend_apply' c fixed e (Finset.mem_filter.mp he).2]
  rw [hselected, hunselected] at hsum
  exact hsum.symm.trans (add_comm _ _)

theorem modularBoundedCoefficientPolynomial_selected_top {K R A : Type*}
    [Fintype K] [Fintype A] [CommRing R] (h : ℕ)
    (slot : A → BoundedCoefficientExponent K h) (hinj : Function.Injective slot)
    (hdegree : ∀ a, (slot a).val.degree = h)
    (fixed : BoundedCoefficientExponent K h → R) (c : A → R) :
    homogeneousComponent h (modularBoundedCoefficientPolynomial h (Function.extend slot c fixed)) =
      homogeneousComponent h (modularUnselectedCoefficientPolynomial h slot fixed) +
        ∑ a, monomial (slot a).val (c a) := by
  rw [modularBoundedCoefficientPolynomial_selected h slot hinj fixed c, map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply homogeneousComponent_eq_self
  exact isHomogeneous_monomial (c a) (hdegree a)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_integerPolynomial_remainder {J V D : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (c y : J → D → ℝ) {h : ℕ}
    (he : ∀ j, (e j).sum (fun _ k => k) ≤ h)
    (hdiff : ∀ j d, ∃ z : ℤ, c j d - y j d = z) :
    ∃ β : D → MvPolynomial V ℤ, ∀ d,
      monomialArrayPolynomial e (fun j => c j d) = monomialArrayPolynomial e (fun j => y j d) +
        MvPolynomial.map (Int.castRingHom ℝ) (β d) ∧ (β d).totalDegree ≤ h := by
  classical
  choose z hz using hdiff
  refine ⟨fun d => integerMonomialArrayPolynomial e (fun j => z j d), ?_⟩
  intro d
  refine ⟨?_, integerMonomialArrayPolynomial_degree e _ he⟩
  rw [integerMonomialArrayPolynomial_map]
  have hc (j) : c j d = y j d + (z j d : ℝ) := by linarith [hz j d]
  simp only [monomialArrayPolynomial, hc, map_add, Finset.sum_add_distrib]

theorem integerPolynomial_remainder_eval {V : Type*} (c y : MvPolynomial V ℝ)
    (β : MvPolynomial V ℤ) (h : c = y + MvPolynomial.map (Int.castRingHom ℝ) β) (x : V → ℤ) :
    MvPolynomial.eval (fun v => (x v : ℝ)) c =
      MvPolynomial.eval (fun v => (x v : ℝ)) y + (MvPolynomial.eval x β : ℝ) := by
  rw [h, map_add]
  congr 1
  exact (MvPolynomial.map_eval (Int.castRingHom ℝ) x β).symm

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators

theorem integerMonomialArrayPolynomial_principal_sum {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (a : J → ℤ) (P : Finset J) (j₀ : J)
    (hj₀ : j₀ ∉ P) (he₀ : e j₀ = 0)
    (hzero : ∀ j, j ≠ j₀ → j ∉ P → a j = 0) :
    integerMonomialArrayPolynomial e a =
      MvPolynomial.C (a j₀) + ∑ j ∈ P, MvPolynomial.monomial (e j) (a j) := by
  classical
  have hsum : (∑ j ∈ insert j₀ P, MvPolynomial.monomial (e j) (a j)) =
      ∑ j, MvPolynomial.monomial (e j) (a j) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hne : j ≠ j₀ := fun he => hj (he ▸ Finset.mem_insert_self _ _)
    have hnot : j ∉ P := fun hp => hj (Finset.mem_insert_of_mem hp)
    simp [hzero j hne hnot]
  rw [integerMonomialArrayPolynomial, ← hsum, Finset.sum_insert hj₀, he₀]
  rfl

theorem productBlockExponent_monomial_int {V : Type*} {h : ℕ}
    (principal : Fin h → V) (c : ℤ) :
    MvPolynomial.monomial (productBlockExponent principal) c =
      MvPolynomial.C c * ∏ v, MvPolynomial.X (principal v) := by
  rw [productBlockExponent, MvPolynomial.monomial_sum_index]
  rfl

theorem integerPrincipalPolynomial_eval {D G : Type*} [Fintype D] [Fintype G]
    {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ) (d : D) (hd : 0 < h d)
    (a : BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d) → ℤ)
    (hzero : ∀ e, e ≠ constantCoefficientSlot _ _ → e ∉ principalCoefficientSlots h d → a e = 0)
    (x : SamplerTupleIndex G B h → ℤ) :
    MvPolynomial.eval x (integerMonomialArrayPolynomial Subtype.val a) =
      a (constantCoefficientSlot _ _) + ∑ b : B d,
        a (principalCoefficientSlot h d b) * ∏ v : Fin (h d), x (.inr ⟨d, b, v⟩) := by
  classical
  rw [integerMonomialArrayPolynomial_principal_sum Subtype.val a
    (principalCoefficientSlots h d) (constantCoefficientSlot _ _)
    (constantCoefficientSlot_not_principal h d hd) rfl hzero]
  simp only [map_add, map_sum, MvPolynomial.eval_C]
  congr 1
  rw [principalCoefficientSlots, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro b _
    change MvPolynomial.eval x
      (MvPolynomial.monomial (productBlockExponent (fun v => .inr ⟨d, b, v⟩)) _) = _
    rw [productBlockExponent_monomial_int]
    simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
  · intro b _ b' _ hb
    exact principalCoefficientSlot_injective h d hd hb

end Erdos3

end

section

namespace Erdos3

theorem small_coordinate_lift_unique {D : Type*} (f y z : D → ℝ)
    (hy : ∀ d, |y d| < 1 / 2) (hz : ∀ d, |z d| < 1 / 2)
    (hfy : ∀ d, ∃ a : ℤ, f d - y d = a) (hfz : ∀ d, ∃ a : ℤ, f d - z d = a) : y = z := by
  funext d
  obtain ⟨a, ha⟩ := hfy d
  obtain ⟨b, hb⟩ := hfz d
  have hlo : (-1 : ℝ) < (b - a : ℤ) := by
    rw [Int.cast_sub]
    linarith [(abs_lt.mp (hy d)).1, (abs_lt.mp (hz d)).2]
  have hhi : ((b - a : ℤ) : ℝ) < 1 := by
    rw [Int.cast_sub]
    linarith [(abs_lt.mp (hy d)).2, (abs_lt.mp (hz d)).1]
  have hlo' : (-1 : ℤ) < b - a := by exact_mod_cast hlo
  have hhi' : b - a < (1 : ℤ) := by exact_mod_cast hhi
  have he : b = a := by omega
  rw [he] at hb
  linarith

theorem integerPolynomial_remainder_identifies_lifts {D V : Type*}
    (f y : D → MvPolynomial V ℝ) (β : D → MvPolynomial V ℤ)
    (h : ∀ d, f d = y d + MvPolynomial.map (Int.castRingHom ℝ) (β d))
    (x : V → ℤ) (z : D → ℝ) (b : D → ℤ)
    (hy : ∀ d, |MvPolynomial.eval (fun v => (x v : ℝ)) (y d)| < 1 / 2)
    (hz : ∀ d, |z d| < 1 / 2)
    (hzβ : ∀ d, MvPolynomial.eval (fun v => (x v : ℝ)) (f d) = z d + (b d : ℝ)) :
    (fun d => MvPolynomial.eval (fun v => (x v : ℝ)) (y d)) = z ∧
      (fun d => MvPolynomial.eval x (β d)) = b := by
  have he (d : D) := integerPolynomial_remainder_eval (f d) (y d) (β d) (h d) x
  have hsmall := small_coordinate_lift_unique
    (fun d => MvPolynomial.eval (fun v => (x v : ℝ)) (f d))
    (fun d => MvPolynomial.eval (fun v => (x v : ℝ)) (y d)) z hy hz
    (fun d => ⟨MvPolynomial.eval x (β d), by linarith [he d]⟩)
    (fun d => ⟨b d, by linarith [hzβ d]⟩)
  refine ⟨hsmall, ?_⟩
  funext d
  apply Int.cast_injective (α := ℝ)
  have hd := congrFun hsmall d
  linarith [he d, hzβ d]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {J V : Type*} [Fintype J]
variable (P : Finset J) (j₀ : J) (h K L s : ℕ)
variable (hh : 0 < h) (hK : 0 < K) (hL : 0 < L)
variable (T : V → ℝ) (hT : ∀ v, 0 < T v) (hTL : ∀ v, T v ≤ L)
variable (e : J → V →₀ ℕ) (he : ∀ j, (e j).sum (fun _ n => n) ≤ s)
variable (ρ γ ε : ℝ) (hρ : 0 < ρ) (hγ : 0 < γ) (hε : 0 < ε)
variable (hgap : L ^ h < K → (principalSamplingGapRatio γ * L) ^ h ≤ K)
variable (hεL : 8 * (probabilityProfileLipschitz : ℝ) ≤ ε * L)

noncomputable def integerPolynomialCoordinatePMF (j : J) : PMF ℤ := by
  classical
  exact if j = j₀ then constantIntegerPMF K ρ (by exact_mod_cast hK) hρ
    else if j ∈ P then integerAxisPrincipalPMF h K L hh hK hL γ hγ hgap
    else integerAxisTailPMF T hT K L s hK hL hTL ε hε hεL (e j) (he j)

local notation "laws" => integerPolynomialCoordinatePMF P j₀ h K L s hh hK hL T hT hTL e he
  ρ γ ε hρ hγ hε hgap hεL

omit [Fintype J] in
theorem integerPolynomialCoordinatePMF_bound (hj₀ : j₀ ∉ P) (he₀ : e j₀ = 0)
    (hprincipal : ∀ j ∈ P, monomialScale T (e j) = (integerAxisSideLength h K L γ : ℝ) ^ h)
    (j : J) {k : ℤ} (hk : k ∈ (laws j).support) :
    |(k : ℝ) / K| * monomialScale T (e j) ≤
      |coefficientProfileCenter P γ j| + coefficientProfileWidth P j₀ ρ γ ε j := by
  classical
  by_cases hj : j = j₀
  · subst j
    simp only [integerPolynomialCoordinatePMF, ↓reduceIte] at hk
    have hb := constantIntegerPMF_support K ρ (by exact_mod_cast hK) hρ hk
    simp only [coefficientProfileCenter, coefficientProfileWidth, hj₀, ↓reduceIte,
      he₀, monomialScale_zero, mul_one, abs_zero, zero_add]
    linarith
  · by_cases hp : j ∈ P
    · simp only [integerPolynomialCoordinatePMF, hj, hp, ↓reduceIte] at hk
      have hb := integerAxisPrincipalPMF_bound hh hK hL hγ hgap hk
      rw [hprincipal j hp]
      have hpos : 0 ≤ 3 * γ / 2 := by positivity
      simp only [coefficientProfileCenter, coefficientProfileWidth, hj, hp,
        ↓reduceIte, abs_of_nonneg hpos]
      linarith
    · simp only [integerPolynomialCoordinatePMF, hj, hp, ↓reduceIte] at hk
      have hb := integerAxisTailPMF_support T hT hK hL hTL hε hεL (e j) (he j) hk
      simp only [coefficientProfileCenter, coefficientProfileWidth, hj, hp,
        ↓reduceIte, abs_zero, zero_add]
      linarith

theorem integerPolynomialCoordinatePMF_box (hj₀ : j₀ ∉ P) (he₀ : e j₀ = 0)
    (hprincipal : ∀ j ∈ P, monomialScale T (e j) = (integerAxisSideLength h K L γ : ℝ) ^ h)
    (a : J → ℤ) (ha : ∀ j, a j ∈ (laws j).support) (x : V → ℝ) (hx : ∀ v, |x v| ≤ T v) :
    |MvPolynomial.eval x (monomialArrayPolynomial e (fun j => (a j : ℝ) / K))| ≤
      ρ + 2 * γ * P.card + ε * Fintype.card J := by
  apply (monomialArrayPolynomial_box_budget e (fun j => (a j : ℝ) / K)
    (fun j => |coefficientProfileCenter P γ j| + coefficientProfileWidth P j₀ ρ γ ε j) T x hx
    (fun j => integerPolynomialCoordinatePMF_bound P j₀ h K L s hh hK hL T hT hTL e he
      ρ γ ε hρ hγ hε hgap hεL hj₀ he₀ hprincipal j (ha j))).trans
  exact coefficientProfile_budget P j₀ hj₀ hγ.le hε.le

noncomputable def integerPolynomialLaw : Measure (J → ℤ) :=
  Measure.pi (fun j => (laws j).toMeasure)

theorem integerPolynomialLaw_probability :
    IsProbabilityMeasure (integerPolynomialLaw P j₀ h K L s hh hK hL T hT hTL e he
      ρ γ ε hρ hγ hε hgap hεL) := by
  unfold integerPolynomialLaw
  infer_instance

theorem integerPolynomialLaw_density :
    integerPolynomialLaw P j₀ h K L s hh hK hL T hT hTL e he ρ γ ε hρ hγ hε hgap hεL =
      realDensityMeasure (Measure.pi (fun _ : J => (Measure.count : Measure ℤ)))
        (fun a => ∏ j, (laws j (a j)).toReal) :=
  independentIntegerLaw_density laws

theorem integerPolynomialLaw_ae_box (hj₀ : j₀ ∉ P) (he₀ : e j₀ = 0)
    (hprincipal : ∀ j ∈ P, monomialScale T (e j) = (integerAxisSideLength h K L γ : ℝ) ^ h) :
    ∀ᵐ a ∂integerPolynomialLaw P j₀ h K L s hh hK hL T hT hTL e he ρ γ ε hρ hγ hε hgap hεL,
      ∀ x : V → ℝ, (∀ v, |x v| ≤ T v) →
        |MvPolynomial.eval x (monomialArrayPolynomial e (fun j => (a j : ℝ) / K))| ≤
          ρ + 2 * γ * P.card + ε * Fintype.card J := by
  classical
  rw [integerPolynomialLaw_density]
  apply realDensityMeasure_ae_of_support _ _ (measurable_of_countable _) _
  intro a ha x hx
  apply integerPolynomialCoordinatePMF_box P j₀ h K L s hh hK hL T hT hTL e he
    ρ γ ε hρ hγ hε hgap hεL hj₀ he₀ hprincipal a _ x hx
  intro j
  have hj := (Finset.prod_ne_zero_iff.mp ha) j (Finset.mem_univ j)
  intro hz
  exact hj (by rw [hz]; exact ENNReal.toReal_zero)

end Erdos3

end

section

namespace Erdos3

variable {J V : Type*}
variable (P : Finset J) (j₀ : J) (h K L s : ℕ)
variable (hh : 0 < h) (hK : 0 < K) (hL : 0 < L)
variable (T : V → ℝ) (hT : ∀ v, 0 < T v) (hTL : ∀ v, T v ≤ L)
variable (e : J → V →₀ ℕ) (he : ∀ j, (e j).sum (fun _ n => n) ≤ s)
variable (ρ γ ε : ℝ) (hρ : 0 < ρ) (hγ : 0 < γ) (hε : 0 < ε)
variable (hgap : L ^ h < K → (principalSamplingGapRatio γ * L) ^ h ≤ K)
variable (hεL : 8 * (probabilityProfileLipschitz : ℝ) ≤ ε * L)

theorem integerPolynomialCoordinatePMF_active_profile_bound
    (hj₀ : j₀ ∉ P) (he₀ : e j₀ = 0)
    (hprincipal : ∀ j ∈ P,
      monomialScale T (e j) = (integerAxisSideLength h K L γ : ℝ) ^ h)
    (hactive : L ^ h < K) (j : J) {k : ℤ}
    (hk : k ∈ (integerPolynomialCoordinatePMF P j₀ h K L s hh hK hL T hT hTL e he
      ρ γ ε hρ hγ hε hgap hεL j).support) :
    |(k : ℝ) / K * monomialScale T (e j) - coefficientProfileCenter P γ j| ≤
      coefficientProfileWidth P j₀ ρ γ ε j := by
  classical
  by_cases hj : j = j₀
  · subst j
    simp only [integerPolynomialCoordinatePMF, ↓reduceIte] at hk
    have hb := constantIntegerPMF_support K ρ (by exact_mod_cast hK) hρ hk
    simp only [coefficientProfileCenter, coefficientProfileWidth, hj₀, ↓reduceIte,
      he₀, monomialScale_zero, mul_one, sub_zero]
    linarith
  · by_cases hp : j ∈ P
    · simp only [integerPolynomialCoordinatePMF, hj, hp, ↓reduceIte] at hk
      have hb := integerAxisPrincipalPMF_active hh hK hL hγ hgap hactive hk
      have hscale : monomialScale T (e j) = (L : ℝ) ^ h := by
        rw [hprincipal j hp]
        simp only [integerAxisSideLength, hactive, ↓reduceIte]
      simp only [coefficientProfileCenter, coefficientProfileWidth, hj, hp, ↓reduceIte, hscale]
      have heq : (k : ℝ) / K * (L : ℝ) ^ h = (L : ℝ) ^ h * (k : ℝ) / K := by ring
      rw [heq, abs_le]
      constructor <;> linarith [hb.1, hb.2]
    · simp only [integerPolynomialCoordinatePMF, hj, hp, ↓reduceIte] at hk
      have hb := integerAxisTailPMF_support T hT hK hL hTL hε hεL (e j) (he j) hk
      simp only [coefficientProfileCenter, coefficientProfileWidth, hj, hp, ↓reduceIte,
        sub_zero, abs_mul, abs_of_pos (monomialScale_pos T hT (e j))]
      linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedArrayReference
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators ENNReal

theorem pi_count_measure {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)] [∀ i, Countable (X i)] :
    Measure.pi (fun i => (Measure.count : Measure (X i))) =
      (Measure.count : Measure (∀ i, X i)) := by
  apply Measure.ext_of_singleton
  intro x
  simp only [Measure.pi_singleton, Measure.count_singleton, Finset.prod_const_one]

theorem uniformPMF_toMeasure_pi {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)] :
    (PMF.uniformOnFinite (∀ i, X i)).toMeasure =
      Measure.pi (fun i => (PMF.uniformOnFinite (X i)).toMeasure) := by
  apply Measure.ext_of_singleton
  intro x
  rw [(PMF.uniformOnFinite (∀ i, X i)).toMeasure_apply_singleton x (measurableSet_singleton x),
    Measure.pi_singleton]
  have he (i) : (PMF.uniformOnFinite (X i)).toMeasure {x i} =
      (Fintype.card (X i) : ℝ≥0∞)⁻¹ := by
    rw [(PMF.uniformOnFinite (X i)).toMeasure_apply_singleton (x i) (measurableSet_singleton _),
      PMF.uniformOnFinite_apply]
  simp only [he, PMF.uniformOnFinite_apply, Fintype.card_pi, Nat.cast_prod]
  exact ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _))

theorem pi_smul_finite {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (c : I → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞) :
    Measure.pi (fun i => c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  let : ∀ i, SigmaFinite (c i • μ i) := fun i => ennreal_smul_sigmaFinite (μ i) (c i) (hc i)
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

def mixedArrayRegroup (I Z J : Type*) :
    ((I → J → ℝ) × (Z → J → ℤ)) ≃ᵐ (J → (I → ℝ) × (Z → ℤ)) :=
  ((finiteArrayTranspose I J ℝ).prodCongr (finiteArrayTranspose Z J ℤ)).trans
    (MeasurableEquiv.arrowProdEquivProdArrow (I → ℝ) (Z → ℤ) J).symm

theorem mixedArrayRegroup_apply {I Z J : Type*} (x : (I → J → ℝ) × (Z → J → ℤ)) (j : J) :
    mixedArrayRegroup I Z J x j = (fun i => x.1 i j, fun z => x.2 z j) := rfl

theorem mixedArrayRegroup_measurePreserving {I Z J : Type*}
    [Fintype I] [Fintype Z] [Fintype J]
    (μ : I → J → Measure ℝ) (ν : Z → J → Measure ℤ)
    [∀ i j, SigmaFinite (μ i j)] [∀ z j, SigmaFinite (ν z j)] :
    MeasurePreserving (mixedArrayRegroup I Z J)
      ((Measure.pi (fun i => Measure.pi (μ i))).prod (Measure.pi (fun z => Measure.pi (ν z))))
      (Measure.pi (fun j => (Measure.pi (fun i => μ i j)).prod (Measure.pi (fun z => ν z j)))) := by
  have h₁ := (finiteArrayTranspose_measurePreserving μ).prod (finiteArrayTranspose_measurePreserving ν)
  have h₂ := (measurePreserving_arrowProdEquivProdArrow (I → ℝ) (Z → ℤ) J
    (fun j => Measure.pi (fun i => μ i j)) (fun j => Measure.pi (fun z => ν z j))).symm
      (MeasurableEquiv.arrowProdEquivProdArrow (I → ℝ) (Z → ℤ) J)
  exact h₂.comp h₁

noncomputable def mixedScalarArrayLaw {I Z J : Type*} [Fintype I] [Fintype Z] [Fintype J]
    (c w : I → J → ℝ) (p : Z → J → PMF ℤ) : Measure ((I → J → ℝ) × (Z → J → ℤ)) :=
  (Measure.pi (fun i => Measure.pi (fun j => affineCoefficientMeasure (c i j) (w i j)))).prod
    (Measure.pi (fun z => Measure.pi (fun j => (p z j).toMeasure)))

theorem mixedScalarArrayLaw_probability {I Z J : Type*} [Fintype I] [Fintype Z] [Fintype J]
    (c w : I → J → ℝ) (hw : ∀ i j, 0 < w i j) (p : Z → J → PMF ℤ) :
    IsProbabilityMeasure (mixedScalarArrayLaw c w p) := by
  let : ∀ i j, IsProbabilityMeasure (affineCoefficientMeasure (c i j) (w i j)) :=
    fun i j => affineCoefficientMeasure_probability _ (hw i j)
  unfold mixedScalarArrayLaw
  infer_instance

theorem mixedScalarArrayLaw_regroup {I Z J : Type*} [Fintype I] [Fintype Z] [Fintype J]
    (c w : I → J → ℝ) (hw : ∀ i j, 0 < w i j) (p : Z → J → PMF ℤ) :
    Measure.map (mixedArrayRegroup I Z J) (mixedScalarArrayLaw c w p) =
      Measure.pi (fun j => mixedCoefficientLaw (fun i => c i j) (fun i => w i j) (fun z => p z j)) := by
  let : ∀ i j, IsProbabilityMeasure (affineCoefficientMeasure (c i j) (w i j)) :=
    fun i j => affineCoefficientMeasure_probability _ (hw i j)
  exact (mixedArrayRegroup_measurePreserving (fun i j => affineCoefficientMeasure (c i j) (w i j))
    (fun z j => (p z j).toMeasure)).map_eq

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module
open scoped BigOperators ENNReal

noncomputable def mixedArrayReference (I Z O : Type*) [Fintype I] [Fintype O] :
    Measure ((I → O → ℝ) × (Z → O → ℤ)) :=
  (volume : Measure (I → O → ℝ)).prod (Measure.count : Measure (Z → O → ℤ))

instance mixedArrayReference_sigmaFinite (I Z O : Type*) [Fintype I] [Fintype Z] [Fintype O] :
    SigmaFinite (mixedArrayReference I Z O) := by
  unfold mixedArrayReference
  infer_instance

theorem mixedArrayRegroup_volume_count (I Z O : Type*) [Fintype I] [Fintype Z] [Fintype O] :
    MeasurePreserving (mixedArrayRegroup I Z O) (mixedArrayReference I Z O)
      (Measure.pi (fun _ : O => (volume : Measure (I → ℝ)).prod (Measure.count : Measure (Z → ℤ)))) := by
  simpa only [mixedArrayReference, volume_pi, pi_count_measure] using
    (mixedArrayRegroup_measurePreserving (fun _ : I => fun _ : O => (volume : Measure ℝ))
      (fun _ : Z => fun _ : O => (Measure.count : Measure ℤ)))

variable {E I Z O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Fintype I] [Fintype Z] (o : OrthonormalBasis I ℝ E)

noncomputable def orthonormalArrayChart :
    ((I → O → ℝ) × (Z → O → ℤ)) ≃ᵐ (O → E × (Z → ℤ)) :=
  (mixedArrayRegroup I Z O).trans
    (MeasurableEquiv.piCongrRight (fun _ : O => orthonormalMixedChart (J := Z) o))

omit [FiniteDimensional ℝ E] [Fintype Z] in
theorem orthonormalArrayChart_apply (x : (I → O → ℝ) × (Z → O → ℤ)) (t : O) :
    orthonormalArrayChart o x t = orthonormalMixedChart o (mixedArrayRegroup I Z O x t) := rfl

variable [Fintype O]

theorem orthonormalArrayChart_measurePreserving :
    MeasurePreserving (orthonormalArrayChart (O := O) (Z := Z) o) (mixedArrayReference I Z O)
      (Measure.pi (fun _ : O => (volume : Measure E).prod (Measure.count : Measure (Z → ℤ)))) := by
  have h := measurePreserving_pi
    (fun _ : O => (volume : Measure (I → ℝ)).prod (Measure.count : Measure (Z → ℤ)))
    (fun _ : O => (volume : Measure E).prod (Measure.count : Measure (Z → ℤ)))
    (fun _ => orthonormalMixedChart_measurePreserving (J := Z) o)
  exact h.comp (mixedArrayRegroup_volume_count I Z O)

theorem orthonormalArrayChart_scaled_reference (c : ℝ≥0∞) (hc : c ≠ ∞) :
    MeasurePreserving (orthonormalArrayChart (O := O) (Z := Z) o)
      (c ^ Fintype.card O • mixedArrayReference I Z O)
      (Measure.pi (fun _ : O => c • (volume : Measure E).prod (Measure.count : Measure (Z → ℤ)))) := by
  refine ⟨(orthonormalArrayChart o).measurable, ?_⟩
  rw [Measure.map_smul _ (orthonormalArrayChart o).measurable.aemeasurable,
    (orthonormalArrayChart_measurePreserving o).map_eq,
    pi_smul_finite _ _ (fun _ => hc)]
  simp only [Finset.prod_const, Finset.card_univ]

noncomputable def arrayResidueChart {R : Type*} [MeasurableSpace R] :
    (((I → O → ℝ) × (Z → O → ℤ)) × (O → R)) ≃ᵐ (O → (E × (Z → ℤ)) × R) :=
  ((orthonormalArrayChart o).prodCongr (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.arrowProdEquivProdArrow (E × (Z → ℤ)) R O).symm

theorem arrayResidueChart_measurePreserving {R : Type*} [MeasurableSpace R]
    (ν : Measure R) [SigmaFinite ν] (c : ℝ≥0∞) (hc : c ≠ ∞) :
    MeasurePreserving (arrayResidueChart (O := O) (Z := Z) o)
      ((c ^ Fintype.card O • mixedArrayReference I Z O).prod (Measure.pi (fun _ : O => ν)))
      (Measure.pi (fun _ : O => (c • (volume : Measure E).prod (Measure.count : Measure (Z → ℤ))).prod ν)) := by
  let : SigmaFinite (c • (volume : Measure E).prod (Measure.count : Measure (Z → ℤ))) :=
    ennreal_smul_sigmaFinite _ c hc
  have h₁ := (orthonormalArrayChart_scaled_reference (O := O) (Z := Z) o c hc).prod
    (MeasurePreserving.id (Measure.pi (fun _ : O => ν)))
  have h₂ := (measurePreserving_arrowProdEquivProdArrow (E × (Z → ℤ)) R O
    (fun _ => c • (volume : Measure E).prod (Measure.count : Measure (Z → ℤ)))
    (fun _ => ν)).symm (MeasurableEquiv.arrowProdEquivProdArrow (E × (Z → ℤ)) R O)
  exact h₂.comp h₁

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ScaledCoefficientLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem affineProbabilityProfile_scaled_support {c w S x : ℝ} (hw : 0 < w) (hS : 0 < S)
    (hx : affineProbabilityProfile (c / S) (w / S) x ≠ 0) :
    |x * S - c| < 3 * w / 4 := by
  have hb := mul_lt_mul_of_pos_right
    (affineProbabilityProfile_support (c / S) (div_pos hw hS) hx) hS
  have hl : |x - c / S| * S = |x * S - c| := by
    calc
      _ = |(x - c / S) * S| := by rw [abs_mul, abs_of_pos hS]
      _ = _ := by rw [sub_mul, div_mul_cancel₀ _ hS.ne']
  have hr : 3 * (w / S) / 4 * S = 3 * w / 4 := by field_simp
  rwa [hl, hr] at hb

noncomputable def scaledCoefficientDensity {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (c w : J → ℝ) : (J → ℝ) → ℝ :=
  affineProductProfile (fun j => c j / monomialScale T (e j))
    (fun j => w j / monomialScale T (e j))

theorem scaledCoefficientDensity_measurable {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (c w : J → ℝ) :
    Measurable (scaledCoefficientDensity e T c w) :=
  (affineProductProfile_contDiff _ _).continuous.measurable

theorem scaledCoefficientDensity_nonneg {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (c w : J → ℝ)
    (hw : ∀ j, 0 < w j) (a : J → ℝ) : 0 ≤ scaledCoefficientDensity e T c w a :=
  affineProductProfile_nonneg _ _ (fun j => div_pos (hw j) (monomialScale_pos T hT (e j))) a

theorem scaledCoefficientDensity_integrable {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (c w : J → ℝ)
    (hw : ∀ j, 0 < w j) : Integrable (scaledCoefficientDensity e T c w) :=
  affineProductProfile_integrable _ _ (fun j => div_pos (hw j) (monomialScale_pos T hT (e j)))

theorem scaledCoefficientDensity_integral {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (c w : J → ℝ)
    (hw : ∀ j, 0 < w j) : (∫ a, scaledCoefficientDensity e T c w a) = 1 :=
  affineProductProfile_integral _ _ (fun j => div_pos (hw j) (monomialScale_pos T hT (e j)))

theorem scaledCoefficientDensity_probability {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (c w : J → ℝ)
    (hw : ∀ j, 0 < w j) :
    IsProbabilityMeasure (realDensityMeasure volume (scaledCoefficientDensity e T c w)) :=
  realDensityMeasure_probability volume _ (scaledCoefficientDensity_integrable e T hT c w hw)
    (scaledCoefficientDensity_nonneg e T hT c w hw) (scaledCoefficientDensity_integral e T hT c w hw)

theorem scaledCoefficientDensity_law {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (c w : J → ℝ)
    (hw : ∀ j, 0 < w j) :
    (realDensityMeasure volume (smoothProductProfile J)).map
      (fun r j => (c j + w j * r j) / monomialScale T (e j)) =
      realDensityMeasure volume (scaledCoefficientDensity e T c w) := by
  have heq : (fun (r : J → ℝ) j => (c j + w j * r j) / monomialScale T (e j)) =
      (fun (r : J → ℝ) j => c j / monomialScale T (e j) + (w j / monomialScale T (e j)) * r j) := by
    funext r j
    ring
  rw [heq]
  exact affineProductProfile_law _ _ (fun j => div_pos (hw j) (monomialScale_pos T hT (e j)))

theorem scaledCoefficientDensity_support {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (c w : J → ℝ)
    (hw : ∀ j, 0 < w j) {a : J → ℝ} (ha : scaledCoefficientDensity e T c w a ≠ 0) (j : J) :
    |a j * monomialScale T (e j) - c j| < 3 * w j / 4 := by
  classical
  apply affineProbabilityProfile_scaled_support (hw j) (monomialScale_pos T hT (e j))
  exact (Finset.prod_ne_zero_iff.mp ha) j (Finset.mem_univ j)

theorem scaledCoefficientDensity_coefficient_bound {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (c w : J → ℝ)
    (hw : ∀ j, 0 < w j) {a : J → ℝ} (ha : scaledCoefficientDensity e T c w a ≠ 0) (j : J) :
    |a j| * monomialScale T (e j) ≤ |c j| + w j := by
  have hb := scaledCoefficientDensity_support e T hT c w hw ha j
  have ht := abs_add_le (a j * monomialScale T (e j) - c j) (c j)
  rw [sub_add_cancel, abs_mul, abs_of_pos (monomialScale_pos T hT (e j))] at ht
  linarith [hw j]

theorem scaledCoefficientDensity_box_bound {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (c w : J → ℝ)
    (hw : ∀ j, 0 < w j) {a : J → ℝ} (ha : scaledCoefficientDensity e T c w a ≠ 0)
    (x : V → ℝ) (hx : ∀ v, |x v| ≤ T v) :
    |MvPolynomial.eval x (monomialArrayPolynomial e a)| ≤ ∑ j, (|c j| + w j) :=
  monomialArrayPolynomial_box_budget e a _ T x hx
    (scaledCoefficientDensity_coefficient_bound e T hT c w hw ha)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CommonPolynomialScale
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def integerPolynomialInitialScale (ε : ℝ) : ℕ :=
  max 1 ⌈8 * (probabilityProfileLipschitz : ℝ) / ε⌉₊

theorem integerPolynomialInitialScale_pos (ε : ℝ) : 0 < integerPolynomialInitialScale ε :=
  Nat.zero_lt_one.trans_le (le_max_left _ _)

theorem integerPolynomialInitialScale_width {ε : ℝ} (hε : 0 < ε) :
    8 * (probabilityProfileLipschitz : ℝ) ≤ ε * integerPolynomialInitialScale ε := by
  have hb : 8 * (probabilityProfileLipschitz : ℝ) / ε ≤ (integerPolynomialInitialScale ε : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈8 * (probabilityProfileLipschitz : ℝ) / ε⌉₊))
  have hm := (div_le_iff₀ hε).mp hb
  linarith

theorem exists_integer_polynomial_scale {I : Type*} [Fintype I]
    (K h : I → ℕ) (L₀ : ℕ) (γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ L₀ ≤ L ∧
      L ≤ max L₀ (integerPolynomialInitialScale ε) * principalSamplingGapRatio γ ^ Fintype.card I ∧
      8 * (probabilityProfileLipschitz : ℝ) ≤ ε * L ∧
      ∀ i, L ^ h i < K i → (principalSamplingGapRatio γ * L) ^ h i ≤ K i := by
  let M := max L₀ (integerPolynomialInitialScale ε)
  have hM : 0 < M := (integerPolynomialInitialScale_pos ε).trans_le (le_max_right _ _)
  obtain ⟨L, hL, hlo, hhi, hgap⟩ := exists_integer_coefficient_scale_gap
    (fun i => (K i : ℝ)) h M (principalSamplingGapRatio γ) hM (principalSamplingGapRatio_one_le γ)
  refine ⟨L, hL, (le_max_left _ _).trans hlo, hhi, ?_, ?_⟩
  · apply (integerPolynomialInitialScale_width hε).trans
    apply mul_le_mul_of_nonneg_left _ hε.le
    exact_mod_cast (le_max_right L₀ (integerPolynomialInitialScale ε)).trans hlo
  · intro i hi
    have hb := hgap i (by exact_mod_cast hi)
    exact_mod_cast hb

noncomputable def polynomialSamplerSides {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (K : D → Option ℕ) (L : ℕ) (γ : ℝ) : SamplerTupleIndex G B h → ℕ
  | .inl _ => L
  | .inr ⟨d, _, _⟩ => match K d with
    | none => L
    | some k => integerAxisSideLength (h d) k L γ

theorem polynomialSamplerSides_pos {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (K : D → Option ℕ) {L : ℕ} (hL : 0 < L) (γ : ℝ)
    (v : SamplerTupleIndex G B h) : 0 < polynomialSamplerSides h K L γ v := by
  rcases v with g | ⟨d, b, v⟩
  · exact hL
  · simp only [polynomialSamplerSides]
    cases K d with
    | none => exact hL
    | some k => exact integerAxisSideLength_pos (hh d) hL γ

theorem polynomialSamplerSides_le {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (K : D → Option ℕ) {L : ℕ} (hL : 0 < L) (γ : ℝ)
    (v : SamplerTupleIndex G B h) : polynomialSamplerSides h K L γ v ≤ L := by
  rcases v with g | ⟨d, b, v⟩
  · exact le_rfl
  · simp only [polynomialSamplerSides]
    cases K d with
    | none => exact le_rfl
    | some k => exact integerAxisSideLength_le (hh d) hL γ

theorem polynomialSamplerSides_integer_principal {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (K : D → Option ℕ) (L : ℕ) (γ : ℝ) (d : D) (b : B d) {k : ℕ}
    (hk : K d = some k) :
    monomialScale (fun v : SamplerTupleIndex G B h => (polynomialSamplerSides h K L γ v : ℝ))
      (canonicalPrincipalExponent h d b) = (integerAxisSideLength (h d) k L γ : ℝ) ^ h d := by
  rw [monomialScale_canonicalPrincipal]
  simp only [polynomialSamplerSides, hk, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem polynomialSamplerSides_continuous_principal {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (K : D → Option ℕ) (L : ℕ) (γ : ℝ) (d : D) (b : B d) (hk : K d = none) :
    monomialScale (fun v : SamplerTupleIndex G B h => (polynomialSamplerSides h K L γ v : ℝ))
      (canonicalPrincipalExponent h d b) = (L : ℝ) ^ h d := by
  rw [monomialScale_canonicalPrincipal]
  simp only [polynomialSamplerSides, hk, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def commonPolynomialGapRatio {I : Type*} [Fintype I] (γ : I → ℝ) : ℕ :=
  max 1 (Finset.univ.sup (fun i => principalSamplingGapRatio (γ i)))

theorem commonPolynomialGapRatio_one_le {I : Type*} [Fintype I] (γ : I → ℝ) :
    1 ≤ commonPolynomialGapRatio γ := le_max_left _ _

theorem commonPolynomialGapRatio_le {I : Type*} [Fintype I] (γ : I → ℝ) (i : I) :
    principalSamplingGapRatio (γ i) ≤ commonPolynomialGapRatio γ := by
  classical
  exact (Finset.le_sup (f := fun i => principalSamplingGapRatio (γ i)) (Finset.mem_univ i)).trans
    (le_max_right _ _)

noncomputable def commonPolynomialInitialScale {J : Type*} [Fintype J]
    (L₀ : ℕ) (ε : J → ℝ) : ℕ :=
  max L₀ (max 1 (Finset.univ.sup (fun j => integerPolynomialInitialScale (ε j))))

theorem commonPolynomialInitialScale_pos {J : Type*} [Fintype J] (L₀ : ℕ) (ε : J → ℝ) :
    0 < commonPolynomialInitialScale L₀ ε :=
  Nat.zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_right _ _))

theorem commonPolynomialInitialScale_le {J : Type*} [Fintype J]
    (L₀ : ℕ) (ε : J → ℝ) (j : J) :
    integerPolynomialInitialScale (ε j) ≤ commonPolynomialInitialScale L₀ ε := by
  classical
  exact (Finset.le_sup (f := fun j => integerPolynomialInitialScale (ε j)) (Finset.mem_univ j)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

theorem exists_common_polynomial_scale {I J : Type*} [Fintype I] [Fintype J]
    (K h : I → ℕ) (γ : I → ℝ) (ε : J → ℝ) (hε : ∀ j, 0 < ε j) (L₀ : ℕ) :
    ∃ L : ℕ, 0 < L ∧ L₀ ≤ L ∧
      L ≤ commonPolynomialInitialScale L₀ ε * commonPolynomialGapRatio γ ^ Fintype.card I ∧
      (∀ j, 8 * (probabilityProfileLipschitz : ℝ) ≤ ε j * L) ∧
      ∀ i, L ^ h i < K i → (principalSamplingGapRatio (γ i) * L) ^ h i ≤ K i := by
  obtain ⟨L, hL, hlo, hhi, hgap⟩ := exists_integer_coefficient_scale_gap
    (fun i => (K i : ℝ)) h (commonPolynomialInitialScale L₀ ε) (commonPolynomialGapRatio γ)
    (commonPolynomialInitialScale_pos L₀ ε) (commonPolynomialGapRatio_one_le γ)
  refine ⟨L, hL, (le_max_left _ _).trans hlo, hhi, ?_, ?_⟩
  · intro j
    apply (integerPolynomialInitialScale_width (hε j)).trans
    apply mul_le_mul_of_nonneg_left _ (hε j).le
    exact_mod_cast (commonPolynomialInitialScale_le L₀ ε j).trans hlo
  · intro i hi
    have hb : (commonPolynomialGapRatio γ * L) ^ h i ≤ K i := by
      have hg := hgap i (by exact_mod_cast hi)
      exact_mod_cast hg
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right L (commonPolynomialGapRatio_le γ i)) (h i)).trans hb

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.IntegerPolynomialSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {J V : Type*} [Fintype J]
variable (P : Finset J) (j₀ : J) (h K L s : ℕ)
variable (hh : 0 < h) (hK : 0 < K) (hL : 0 < L)
variable (T : V → ℝ) (hT : ∀ v, 0 < T v) (hTL : ∀ v, T v ≤ L)
variable (e : J → V →₀ ℕ) (he : ∀ j, (e j).sum (fun _ n => n) ≤ s)
variable (R σ : ℝ) (hR : 0 < R) (hσ : 0 < σ)

variable (hgap : L ^ h < K → (principalSamplingGapRatio (principalProfileSize R P.card) * L) ^ h ≤ K)
variable (hεL : 8 * (probabilityProfileLipschitz : ℝ) ≤ (tailProfileSize R σ (Fintype.card J)) * L)

noncomputable def allocatedIntegerPolynomialCoordinatePMF : J → PMF ℤ :=
  integerPolynomialCoordinatePMF P j₀ h K L s hh hK hL T hT hTL e he (R / 4) (principalProfileSize R P.card) (tailProfileSize R σ (Fintype.card J))
    (by positivity) (principalProfileSize_pos hR _) (tailProfileSize_pos hR hσ _) hgap hεL

local notation "laws" => allocatedIntegerPolynomialCoordinatePMF P j₀ h K L s hh hK hL T hT hTL
  e he R σ hR hσ hgap hεL

theorem allocatedIntegerPolynomial_probability :
    IsProbabilityMeasure (Measure.pi (fun j => (laws j).toMeasure)) := by infer_instance

theorem allocatedIntegerPolynomial_box (hj₀ : j₀ ∉ P) (he₀ : e j₀ = 0) (hσ1 : σ ≤ 1)
    (hprincipal : ∀ j ∈ P, monomialScale T (e j) = (integerAxisSideLength h K L (principalProfileSize R P.card) : ℝ) ^ h)
    (a : J → ℤ) (ha : ∀ j, a j ∈ (laws j).support) (x : V → ℝ) (hx : ∀ v, |x v| ≤ T v) :
    |MvPolynomial.eval x (monomialArrayPolynomial e (fun j => (a j : ℝ) / K))| ≤ 3 * R / 4 := by
  have hb := integerPolynomialCoordinatePMF_box P j₀ h K L s hh hK hL T hT hTL e he
    (R / 4) (principalProfileSize R P.card) (tailProfileSize R σ (Fintype.card J)) (by positivity) (principalProfileSize_pos hR _) (tailProfileSize_pos hR hσ _)
    hgap hεL hj₀ he₀ hprincipal a ha x hx
  exact hb.trans (allocatedProfile_budget hR.le hσ1 _ _)

theorem allocatedIntegerPolynomial_ae_box (hj₀ : j₀ ∉ P) (he₀ : e j₀ = 0) (hσ1 : σ ≤ 1)
    (hprincipal : ∀ j ∈ P, monomialScale T (e j) = (integerAxisSideLength h K L (principalProfileSize R P.card) : ℝ) ^ h) :
    ∀ᵐ a ∂Measure.pi (fun j => (laws j).toMeasure),
      ∀ x : V → ℝ, (∀ v, |x v| ≤ T v) →
        |MvPolynomial.eval x (monomialArrayPolynomial e (fun j => (a j : ℝ) / K))| ≤ 3 * R / 4 := by
  have hb := integerPolynomialLaw_ae_box P j₀ h K L s hh hK hL T hT hTL e he
    (R / 4) (principalProfileSize R P.card) (tailProfileSize R σ (Fintype.card J)) (by positivity) (principalProfileSize_pos hR _) (tailProfileSize_pos hR hσ _)
    hgap hεL hj₀ he₀ hprincipal
  filter_upwards [hb] with a ha
  intro x hx
  exact (ha x hx).trans (allocatedProfile_budget hR.le hσ1 _ _)

theorem allocatedIntegerPolynomial_integer_box (hj₀ : j₀ ∉ P) (he₀ : e j₀ = 0) (hσ1 : σ ≤ 1)
    (hprincipal : ∀ j ∈ P, monomialScale T (e j) = (integerAxisSideLength h K L (principalProfileSize R P.card) : ℝ) ^ h)
    (a : J → ℤ) (ha : ∀ j, a j ∈ (laws j).support) (x : V → ℤ) (hx : ∀ v, |(x v : ℝ)| ≤ T v) :
    |(MvPolynomial.eval x (integerMonomialArrayPolynomial e a) : ℝ) / K| ≤ 3 * R / 4 := by
  rw [← integerMonomialArrayPolynomial_normalized_eval]
  exact allocatedIntegerPolynomial_box P j₀ h K L s hh hK hL T hT hTL e he R σ hR hσ hgap hεL
    hj₀ he₀ hσ1 hprincipal a ha _ hx

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ContinuousPolynomialSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

noncomputable def continuousPolynomialDensity {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (P : Finset J) (j₀ : J) (R σ : ℝ) : (J → ℝ) → ℝ :=
  scaledCoefficientDensity e T (coefficientProfileCenter P (principalProfileSize R P.card))
    (coefficientProfileWidth P j₀ (R / 4) (principalProfileSize R P.card)
      (tailProfileSize R σ (Fintype.card J)))

theorem continuousPolynomialDensity_width_pos {J : Type*} [Fintype J]
    (P : Finset J) (j₀ : J) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (j : J) :
    0 < coefficientProfileWidth P j₀ (R / 4) (principalProfileSize R P.card)
      (tailProfileSize R σ (Fintype.card J)) j :=
  coefficientProfileWidth_pos P j₀ (by positivity) (principalProfileSize_pos hR _)
    (tailProfileSize_pos hR hσ _) j

theorem continuousPolynomialDensity_probability {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (P : Finset J) (j₀ : J)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) :
    IsProbabilityMeasure (realDensityMeasure volume (continuousPolynomialDensity e T P j₀ R σ)) :=
  scaledCoefficientDensity_probability e T hT _ _
    (continuousPolynomialDensity_width_pos P j₀ hR hσ)

theorem continuousPolynomialDensity_box {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (P : Finset J) (j₀ : J)
    (hj₀ : j₀ ∉ P) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    {a : J → ℝ} (ha : continuousPolynomialDensity e T P j₀ R σ a ≠ 0)
    (x : V → ℝ) (hx : ∀ v, |x v| ≤ T v) :
    |MvPolynomial.eval x (monomialArrayPolynomial e a)| ≤ 3 * R / 4 := by
  have hb := scaledCoefficientDensity_box_bound e T hT _ _
    (continuousPolynomialDensity_width_pos P j₀ hR hσ) ha x hx
  exact hb.trans ((coefficientProfile_budget P j₀ hj₀ (principalProfileSize_pos hR _).le
    (tailProfileSize_pos hR hσ _).le).trans (allocatedProfile_budget hR.le hσ1 _ _))

theorem continuousPolynomialDensity_principal {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (P : Finset J) (j₀ : J)
    (hj₀ : j₀ ∉ P) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    {a : J → ℝ} (ha : continuousPolynomialDensity e T P j₀ R σ a ≠ 0)
    {j : J} (hj : j ∈ P) :
    principalProfileSize R P.card < a j * monomialScale T (e j) ∧
      a j * monomialScale T (e j) < 2 * principalProfileSize R P.card := by
  have hne : j ≠ j₀ := fun heq => hj₀ (heq ▸ hj)
  have hb := scaledCoefficientDensity_support e T hT _ _
    (continuousPolynomialDensity_width_pos P j₀ hR hσ) ha j
  simp only [coefficientProfileCenter, coefficientProfileWidth, hj, hne, ↓reduceIte] at hb
  have hγ := principalProfileSize_pos hR P.card
  constructor <;> linarith [(abs_lt.mp hb).1, (abs_lt.mp hb).2]

theorem continuousPolynomialDensity_tail {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (P : Finset J) (j₀ : J)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    {a : J → ℝ} (ha : continuousPolynomialDensity e T P j₀ R σ a ≠ 0)
    {j : J} (hj : j ∉ P) (hne : j ≠ j₀) :
    |a j| * monomialScale T (e j) < 3 * tailProfileSize R σ (Fintype.card J) / 4 := by
  have hb := scaledCoefficientDensity_support e T hT _ _
    (continuousPolynomialDensity_width_pos P j₀ hR hσ) ha j
  simpa only [coefficientProfileCenter, coefficientProfileWidth, hj, hne, ↓reduceIte,
    sub_zero, abs_mul, abs_of_pos (monomialScale_pos T hT (e j))] using hb

theorem continuousPolynomialDensity_constant {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (P : Finset J) (j₀ : J)
    (hj₀ : j₀ ∉ P) (he : e j₀ = 0) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    {a : J → ℝ} (ha : continuousPolynomialDensity e T P j₀ R σ a ≠ 0) :
    |a j₀| < 3 * (R / 4) / 4 := by
  have hb := scaledCoefficientDensity_support e T hT _ _
    (continuousPolynomialDensity_width_pos P j₀ hR hσ) ha j₀
  simpa only [coefficientProfileCenter, coefficientProfileWidth, hj₀, ↓reduceIte,
    he, monomialScale_zero, mul_one, sub_zero] using hb

theorem continuousPolynomialDensity_ae_box {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (P : Finset J) (j₀ : J)
    (hj₀ : j₀ ∉ P) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∀ᵐ a ∂realDensityMeasure volume (continuousPolynomialDensity e T P j₀ R σ),
      ∀ x : V → ℝ, (∀ v, |x v| ≤ T v) →
        |MvPolynomial.eval x (monomialArrayPolynomial e a)| ≤ 3 * R / 4 :=
  realDensityMeasure_ae_of_support volume _ (scaledCoefficientDensity_measurable e T _ _) _
    (fun _ ha => continuousPolynomialDensity_box e T hT P j₀ hj₀ hR hσ hσ1 ha)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.PrincipalIntegerInterpolation
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def principalIntegerInterpolation (K T γ x : ℝ) : ℝ :=
  T * normalizedIntegerInterpolation (K / T) (3 * γ / 2) (γ / 2) (T*x)

theorem principalIntegerInterpolation_grid (K T γ : ℝ) (hK : 0 < K) (hT : 0 < T)
    (hγ : 0 < γ) (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * (K / T)) (k : ℤ) :
    principalIntegerInterpolation K T γ ((k : ℝ) / K) =
      K * (principalIntegerPMF K T γ hK hT hγ hlarge k).toReal := by
  unfold principalIntegerInterpolation principalIntegerPMF
  rw [show T*((k : ℝ)/K) = (k : ℝ)/(K/T) by field_simp,
    normalizedIntegerInterpolation_grid _ _ _ (div_pos hK hT) (by positivity) hlarge]
  field_simp

theorem principalIntegerInterpolation_range (K T γ : ℝ) (hK : 0 < K) (hT : 0 < T)
    (hγ : 0 < γ) (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * (K / T)) (x : ℝ) :
    0 ≤ principalIntegerInterpolation K T γ x ∧ principalIntegerInterpolation K T γ x ≤ 4*T/γ := by
  have h := normalizedIntegerInterpolation_range (K/T) (3*γ/2) (γ/2)
    (div_pos hK hT) (by positivity) hlarge (T*x)
  refine ⟨mul_nonneg hT.le h.1, ?_⟩
  exact (mul_le_mul_of_nonneg_left h.2 hT.le).trans_eq (by ring)

theorem principalIntegerInterpolation_difference (K T γ : ℝ) (hK : 0 < K) (hT : 0 < T)
    (hγ : 0 < γ) (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * (K / T)) (x y : ℝ) :
    |principalIntegerInterpolation K T γ x - principalIntegerInterpolation K T γ y| ≤
      (8 * (probabilityProfileLipschitz : ℝ) * T^2 / γ^2) * |x-y| := by
  have h := normalizedIntegerInterpolation_difference (K/T) (3*γ/2) (γ/2)
    (div_pos hK hT) (by positivity) hlarge (T*x) (T*y)
  rw [← mul_sub, abs_mul, abs_of_pos hT] at h
  unfold principalIntegerInterpolation
  rw [← mul_sub, abs_mul, abs_of_pos hT]
  exact (mul_le_mul_of_nonneg_left h hT.le).trans_eq (by ring)

theorem principalIntegerInterpolation_spec (K T γ : ℝ) (hK : 0 < K) (hT : 0 < T)
    (hγ : 0 < γ) (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * (K / T)) :
    IsIntegerMassInterpolation K (principalIntegerPMF K T γ hK hT hγ hlarge)
      (4*T/γ) (8 * (probabilityProfileLipschitz : ℝ) * T^2 / γ^2) (principalIntegerInterpolation K T γ) :=
  ⟨principalIntegerInterpolation_grid K T γ hK hT hγ hlarge,
    principalIntegerInterpolation_range K T γ hK hT hγ hlarge,
    principalIntegerInterpolation_difference K T γ hK hT hγ hlarge⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedArraySupport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem allocatedProfile_term_bound {J : Type*} [Fintype J] (P : Finset J) (j₀ : J)
    (hj₀ : j₀ ∉ P) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (j : J) :
    |coefficientProfileCenter P (principalProfileSize R P.card) j| +
      coefficientProfileWidth P j₀ (R / 4) (principalProfileSize R P.card)
        (tailProfileSize R σ (Fintype.card J)) j ≤ 3 * R / 4 := by
  classical
  apply (Finset.single_le_sum (s := Finset.univ)
    (fun i _ => add_nonneg (abs_nonneg _) (continuousPolynomialDensity_width_pos P j₀ hR hσ i).le)
    (Finset.mem_univ j)).trans
  exact (coefficientProfile_budget P j₀ hj₀ (principalProfileSize_pos hR _).le
    (tailProfileSize_pos hR hσ _).le).trans (allocatedProfile_budget hR.le hσ1 _ _)

theorem allocatedIntegerCoefficient_bound {J V : Type*} [Fintype J]
    (P : Finset J) (j₀ : J) (h K L s : ℕ) (hh : 0 < h) (hK : 0 < K) (hL : 0 < L)
    (T : V → ℝ) (hT : ∀ v, 0 < T v) (hTL : ∀ v, T v ≤ L)
    (e : J → V →₀ ℕ) (he : ∀ j, (e j).sum (fun _ n => n) ≤ s)
    (R σ : ℝ) (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hgap : L ^ h < K → (principalSamplingGapRatio (principalProfileSize R P.card) * L) ^ h ≤ K)
    (hεL : 8 * (probabilityProfileLipschitz : ℝ) ≤ tailProfileSize R σ (Fintype.card J) * L)
    (hj₀ : j₀ ∉ P) (he₀ : e j₀ = 0)
    (hprincipal : ∀ j ∈ P, monomialScale T (e j) =
      (integerAxisSideLength h K L (principalProfileSize R P.card) : ℝ) ^ h)
    (j : J) {k : ℤ}
    (hk : k ∈ (allocatedIntegerPolynomialCoordinatePMF P j₀ h K L s hh hK hL T hT hTL e he
      R σ hR hσ hgap hεL j).support) :
    |(k : ℝ) / K| * monomialScale T (e j) ≤ 3 * R / 4 := by
  have hb := integerPolynomialCoordinatePMF_bound P j₀ h K L s hh hK hL T hT hTL e he
    (R / 4) (principalProfileSize R P.card) (tailProfileSize R σ (Fintype.card J))
    (by positivity) (principalProfileSize_pos hR _) (tailProfileSize_pos hR hσ _)
    hgap hεL hj₀ he₀ hprincipal j hk
  exact hb.trans (allocatedProfile_term_bound P j₀ hj₀ hR hσ hσ1 j)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PrincipalAxisInterpolation
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def principalAxisInterpolation (h K L : ℕ) (γ : ℝ) : ℝ → ℝ :=
  if L^h < K then principalIntegerInterpolation K ((L : ℝ)^h) γ
  else integerMassTent K (inactivePrincipalCoefficient K (inactiveDenominator γ))

noncomputable def principalAxisInterpolationCap (h L : ℕ) (γ : ℝ) : ℝ :=
  max (4 * (L : ℝ)^h / γ) ((L : ℝ)^h)

noncomputable def principalAxisInterpolationLip (h L : ℕ) (γ : ℝ) : ℝ :=
  max (8 * (probabilityProfileLipschitz : ℝ) * ((L : ℝ)^h)^2 / γ^2)
    (2 * ((L : ℝ)^h)^2)

theorem principalAxisInterpolation_spec (h K L : ℕ) (hh : 0 < h) (hK : 0 < K) (hL : 0 < L)
    (γ : ℝ) (hγ : 0 < γ)
    (hgap : L^h < K → (principalSamplingGapRatio γ * L)^h ≤ K) :
    IsIntegerMassInterpolation K (integerAxisPrincipalPMF h K L hh hK hL γ hγ hgap)
      (principalAxisInterpolationCap h L γ) (principalAxisInterpolationLip h L γ)
      (principalAxisInterpolation h K L γ) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  by_cases ha : L^h < K
  · simp only [integerAxisPrincipalPMF, principalAxisInterpolation, ha, ↓reduceDIte, ↓reduceIte]
    exact (principalIntegerInterpolation_spec K ((L : ℝ)^h) γ hKr
      (pow_pos (by exact_mod_cast hL) _) hγ (integerAxisPrincipal_width hh hL hγ (hgap ha))).mono
      (le_max_left _ _) (le_max_left _ _)
  · have hbound : (K : ℝ) ≤ (L : ℝ)^h := by exact_mod_cast (Nat.le_of_not_gt ha)
    simp only [integerAxisPrincipalPMF, principalAxisInterpolation, ha, ↓reduceDIte, ↓reduceIte,
      inactivePrincipalPMF]
    apply (integerMassTent_spec K hKr (inactivePrincipalCoefficient K (inactiveDenominator γ))).mono
    · exact hbound.trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hKr.le hbound 2) (by norm_num)).trans
        (le_max_right _ _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.PositiveIntegerPeriodization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {D : Type*} [Fintype D]

noncomputable def positiveIntegerPeriodization (H : (D → ℝ) → ℝ) (x : D → ℝ) : ℝ :=
  ∑' n : D → ℤ, H (fun i => x i + (n i : ℝ))

omit [Fintype D] in
theorem integer_shifts_small_box_injective (x : D → ℝ) (n m : D → ℤ)
    (hn : ∀ i, |x i + (n i : ℝ)| < 1/2) (hm : ∀ i, |x i + (m i : ℝ)| < 1/2) : n = m := by
  have he := small_coordinate_lift_unique x (fun i => x i + (n i : ℝ))
    (fun i => x i + (m i : ℝ)) hn hm
    (fun i => ⟨-n i, by push_cast; ring⟩) (fun i => ⟨-m i, by push_cast; ring⟩)
  funext i
  apply Int.cast_injective (α := ℝ)
  have hi := congrFun he i
  linarith

omit [Fintype D] in
theorem positiveIntegerPeriodization_periodic (H : (D → ℝ) → ℝ) (x : D → ℝ) (m : D → ℤ) :
    positiveIntegerPeriodization H (fun i => x i + (m i : ℝ)) = positiveIntegerPeriodization H x := by
  unfold positiveIntegerPeriodization
  have h := (Equiv.addRight m).tsum_eq (fun n : D → ℤ => H (fun i => x i + (n i : ℝ)))
  convert h using 1
  apply tsum_congr
  intro n
  congr 1
  funext i
  change x i + (m i : ℝ) + (n i : ℝ) = x i + ((n i + m i : ℤ) : ℝ)
  push_cast
  ring

omit [Fintype D] in
theorem positiveIntegerPeriodization_local (H : (D → ℝ) → ℝ)
    (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1/2) (x : D → ℝ) (hx : ∀ i, |x i| < 1/2) :
    positiveIntegerPeriodization H x = H x := by
  unfold positiveIntegerPeriodization
  rw [tsum_eq_single (0 : D → ℤ)]
  · simp
  · intro n hn
    by_contra hnonzero
    apply hn
    exact integer_shifts_small_box_injective x n 0 (hs _ hnonzero) (by simpa using hx)

theorem positiveIntegerPeriodization_lipschitz (H : (D → ℝ) → ℝ) {L : ℝ≥0}
    (hH : LipschitzWith L H) (h0 : ∀ x, 0 ≤ H x)
    (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1/2) :
    LipschitzWith L (positiveIntegerPeriodization H) := by
  apply separated_tsum_lipschitz
  · intro n
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hH.dist_le_mul (x + fun i => (n i : ℝ)) (y + fun i => (n i : ℝ))
    rw [dist_add_right] at h
    exact h
  · intro n x
    exact h0 _
  · intro x n m hn hm
    exact integer_shifts_small_box_injective x n m (hs _ hn) (hs _ hm)

omit [Fintype D] in
theorem positiveIntegerPeriodization_range (H : (D → ℝ) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hH : ∀ x, 0 ≤ H x ∧ H x ≤ B)
    (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1/2) (x : D → ℝ) :
    0 ≤ positiveIntegerPeriodization H x ∧ positiveIntegerPeriodization H x ≤ B := by
  refine ⟨tsum_nonneg (fun n => (hH _).1), ?_⟩
  by_cases hx : ∃ n : D → ℤ, H (fun i => x i + (n i : ℝ)) ≠ 0
  · obtain ⟨n, hn⟩ := hx
    have he : positiveIntegerPeriodization H x = H (fun i => x i + (n i : ℝ)) := by
      apply tsum_eq_single n
      intro m hm
      by_contra hnonzero
      exact hm (integer_shifts_small_box_injective x m n (hs _ hnonzero) (hs _ hn))
    rw [he]
    exact (hH _).2
  · have hz : ∀ n : D → ℤ, H (fun i => x i + (n i : ℝ)) = 0 :=
      fun n => not_ne_iff.mp (fun hn => hx ⟨n, hn⟩)
    simp only [positiveIntegerPeriodization, hz, tsum_zero]
    exact hB

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ModeAmplitudeErrorBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def modeAmplitudeAccuracy (L ε : ℝ) : ℝ := ε / (2 * (L + 1))

theorem modeAmplitudeAccuracy_pos {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    0 < modeAmplitudeAccuracy L ε := by
  unfold modeAmplitudeAccuracy
  positivity

theorem modeRemovalRadius_le_error (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    modeRemovalRadius d ε ≤ ε := by
  have hc := modeRemovalTranslationConstant_nonneg d
  unfold modeRemovalRadius
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

theorem modeAmplitudeError_bound (d : ℕ) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    modeRemovalTranslationConstant d * modeRemovalRadius d (modeAmplitudeAccuracy L ε) +
      L * modeRemovalRadius d (modeAmplitudeAccuracy L ε) +
      modeRemovalBeta (modeAmplitudeAccuracy L ε) ≤ ε := by
  have he := modeAmplitudeAccuracy_pos hL hε
  have hbase := modeRemovalError_bound d he
  have hr := modeRemovalRadius_le_error d he
  have hmul := mul_le_mul_of_nonneg_left hr hL
  have hidentity : (L + 1) * modeAmplitudeAccuracy L ε = ε / 2 := by
    unfold modeAmplitudeAccuracy
    field_simp
  nlinarith

theorem modeAmplitudeAccuracy_inv_le_exp {P L ε : ℝ}
    (hP : 0 ≤ P) (hL : 0 ≤ L) (hLP : L ≤ Real.exp P)
    (hε : 0 < ε) (hεP : 1 / ε ≤ Real.exp P) :
    1 / modeAmplitudeAccuracy L ε ≤ Real.exp (2 * P + 2) := by
  have hden : 0 < L + 1 := by linarith
  have hone : 1 ≤ Real.exp P := Real.one_le_exp hP
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hfour : (4 : ℝ) ≤ Real.exp 2 := by
    calc
      4 = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul htwo htwo (by norm_num) (Real.exp_nonneg 1)
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hinv : 1 / modeAmplitudeAccuracy L ε = 2 * (L + 1) * (1 / ε) := by
    unfold modeAmplitudeAccuracy
    field_simp
  rw [hinv]
  calc
    _ ≤ 4 * Real.exp P * Real.exp P := by
      have hfactor : 2 * (L + 1) ≤ 4 * Real.exp P := by linarith
      exact mul_le_mul hfactor hεP (by positivity) (by positivity)
    _ ≤ Real.exp 2 * Real.exp P * Real.exp P := by gcongr
    _ = Real.exp (2 * P + 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SelectedResidueConstantMean
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem selectedResidueSmoothPMF_discard_error {K I J : Type*}
    [Fintype K] [Fintype I] [Fintype J]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (w : (K × I → ℤ) → ℂ) (c : J → ℂ) (u : J → (K × I → ℤ) → ℂ)
    (keep : J → Prop) [DecidablePred keep] {C τ : ℝ}
    (hc : (∑ j, ‖c j‖) ≤ C) (hτ : 0 ≤ τ)
    (hdiscard : ∀ j, ¬keep j →
      ‖∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * (w x * u j x)‖ ≤ τ) :
    ‖(∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * (w x * ∑ j, c j * u j x)) -
      ∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) *
        (w x * ∑ j, if keep j then c j * u j x else 0)‖ ≤ C * τ := by
  simp_rw [selectedResidueSmoothPMF_toReal] at hdiscard ⊢
  exact normalized_finite_weight_discard_error _ (rectangularWeightIndices 0 V 1)
    (selectedResidueSmoothWeight_nonneg modulus G V)
    (selectedResidueSmoothWeight_zero_off modulus G V hV) hZ w c u keep hc hτ hdiscard

end Erdos3

end

section

namespace Erdos3

theorem selectedResidueSmoothPMF_const {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x) (c : ℂ) :
    (∑' x, ((selectedResidueSmoothPMF modulus G V hV hZ x).toReal : ℂ) * c) = c := by
  simp_rw [selectedResidueSmoothPMF_toReal]
  rw [← finiteSupportProbability_complexMean _ (rectangularWeightIndices 0 V 1)
    (selectedResidueSmoothWeight_nonneg modulus G V)
    (selectedResidueSmoothWeight_zero_off modulus G V hV) hZ (fun _ => c)]
  exact FiniteProbabilityWeights.complexMean_const _ c

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerMatrixRealDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped Matrix

variable {O J : Type*} [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J]
variable (A : Matrix O J ℤ) (s : O ↪ J) (hA : (A.submatrix id s).det ≠ 0)

noncomputable def integerMatrixRealDensity (f : (J → ℝ) → ℝ) : (O → ℝ) → ℝ :=
  selectedCoefficientDensity A s hA (fun _ => 1) (fun _ => 1)
    (fun _ => zero_lt_one) (fun _ => zero_lt_one) f

theorem integerMatrixRealDensity_measurable {f : (J → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (integerMatrixRealDensity A s hA f) :=
  pivotOutputDensity_measurable _ _
    (hf.comp (selectedCoefficientMeasurableEquiv s).measurable)

theorem integerMatrixRealDensity_nonneg {f : (J → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : O → ℝ) : 0 ≤ integerMatrixRealDensity A s hA f x :=
  pivotOutputDensity_nonneg _ _ (selectedCoefficientProfile_nonneg s hf) x

theorem integerMatrixRealDensity_integrable {f : (J → ℝ) → ℝ} (hf : Integrable f) :
    Integrable (integerMatrixRealDensity A s hA f) :=
  pivotOutputDensity_integrable _ _ (selectedCoefficientProfile_integrable s hf)

theorem integerMatrixRealDensity_integral {f : (J → ℝ) → ℝ} (hf : Integrable f) :
    (∫ x, integerMatrixRealDensity A s hA f x) = ∫ x, f x :=
  (pivotOutputDensity_integral _ _ (selectedCoefficientProfile_integrable s hf)).trans
    (selectedCoefficientProfile_integral s f)

theorem integerMatrixRealDensity_law {f : (J → ℝ) → ℝ}
    (hf : Integrable f) (hf0 : ∀ x, 0 ≤ f x) :
    (realDensityMeasure volume f).map (fun x => A.map (Int.cast : ℤ → ℝ) *ᵥ x) =
      realDensityMeasure volume (integerMatrixRealDensity A s hA f) := by
  have h := selectedCoefficientDensity_law A s hA (fun _ => 1) (fun _ => 1)
    (fun _ => zero_lt_one) (fun _ => zero_lt_one) f hf hf0
  simpa only [normalizedIntegerColumns, inv_one, Matrix.diagonal_one,
    Matrix.one_mul, Matrix.mul_one, Int.coe_castRingHom, integerMatrixRealDensity] using h

omit [DecidableEq J] in
theorem affineCoefficientProduct_density (c w : J → ℝ) (hw : ∀ j, 0 < w j) :
    Measure.pi (fun j => affineCoefficientMeasure (c j) (w j)) =
      realDensityMeasure volume (affineProductProfile c w) :=
  independentCoordinateDensity_measure (fun j => affineProbabilityProfile (c j) (w j))
    (fun j => affineProbabilityProfile_integrable (c j) (hw j))
    (fun j => affineProbabilityProfile_nonneg (c j) (hw j))
    (fun j => affineProbabilityProfile_integral (c j) (hw j))

theorem integerMatrixRealDensity_affine_law (c w : J → ℝ) (hw : ∀ j, 0 < w j) :
    (Measure.pi (fun j => affineCoefficientMeasure (c j) (w j))).map
      (fun x => A.map (Int.cast : ℤ → ℝ) *ᵥ x) =
    realDensityMeasure volume (integerMatrixRealDensity A s hA (affineProductProfile c w)) := by
  rw [affineCoefficientProduct_density c w hw]
  exact integerMatrixRealDensity_law A s hA (affineProductProfile_integrable c w hw)
    (affineProductProfile_nonneg c w hw)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.LogCharacterBudget
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open CircleFourier

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def logCharacter (η : L →ₗ[ℝ] ℝ) (g : NilpotentLieBCHGroup L s hnil) : ℂ :=
  character (η g.coord : CircleFourier.Circle)

theorem logCharacter_norm (η : L →ₗ[ℝ] ℝ) (g : NilpotentLieBCHGroup L s hnil) :
    ‖logCharacter η g‖ = 1 := norm_character _

theorem logCharacter_mul (η : L →ₗ[ℝ] ℝ) (g h : NilpotentLieBCHGroup L s hnil)
    (hgh : ⁅g.coord, h.coord⁆ = 0) :
    logCharacter η (g * h) = logCharacter η g * logCharacter η h := by
  simp only [logCharacter, coord_mul, lieBCH_eq_add_of_lie_eq_zero hnil hgh,
    map_add, AddCircle.coe_add, character_add]

theorem logCharacter_inv_mul (η : L →ₗ[ℝ] ℝ) (g : NilpotentLieBCHGroup L s hnil) :
    logCharacter η g⁻¹ * logCharacter η g = 1 := by
  simp only [logCharacter, coord_inv, map_neg, AddCircle.coe_neg, ← character_add,
    neg_add_cancel, character_zero]

theorem logCharacter_of_integral (η : L →ₗ[ℝ] ℝ) (g : NilpotentLieBCHGroup L s hnil)
    (hg : ∃ n : ℤ, η g.coord = n) : logCharacter η g = 1 := by
  obtain ⟨n, hn⟩ := hg
  apply (character_eq_one_iff _).mpr
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  exact ⟨n, by simpa only [zsmul_eq_mul, mul_one] using hn.symm⟩

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem logCharacter_norm_sub_eq_relative (η : L →ₗ[ℝ] ℝ)
    (x y γ : NilpotentLieBCHGroup L s hnil)
    (hx : ∀ v : L, ⁅x.coord, v⁆ = 0) (hy : ∀ v : L, ⁅y.coord, v⁆ = 0)
    (hγ : logCharacter η γ = 1) :
    ‖logCharacter η x - logCharacter η y‖ =
      ‖logCharacter η (y * γ * x⁻¹) - 1‖ := by
  have hzero : ⁅(y * γ).coord, x.coord⁆ = 0 := by rw [← lie_skew, hx, neg_zero]
  have hright : ⁅(y * γ).coord, x⁻¹.coord⁆ = 0 := by
    simp only [coord_inv, lie_neg, hzero, neg_zero]
  have hprod : logCharacter η (y * γ * x⁻¹) * logCharacter η x = logCharacter η y := by
    rw [logCharacter_mul η (y * γ) x⁻¹ hright,
      logCharacter_mul η y γ (hy γ.coord), hγ, mul_one, mul_assoc, logCharacter_inv_mul, mul_one]
  calc
    _ = ‖logCharacter η y - logCharacter η x‖ := norm_sub_rev _ _
    _ = ‖(logCharacter η (y * γ * x⁻¹) - 1) * logCharacter η x‖ := by
      rw [sub_mul, one_mul, hprod]
    _ = _ := by rw [norm_mul, logCharacter_norm, mul_one]

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open scoped NNReal

noncomputable def logCharacterMetricConstant (s d H : ℕ) (A : ℝ≥0) : ℝ≥0 :=
  (2 + CircleFourier.characterLipConstant * A) * bchLogMetricConstant s d H 1

namespace NilpotentLieBCHGroup

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem logCharacter_dist_one_le (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (η : L →ₗ[ℝ] ℝ) (A : ℝ≥0) (hη : ∀ x, |η x| ≤ A * ‖e.equivFun x‖)
    (g : NilpotentLieBCHGroup L s hnil) :
    letI := rightMetricSpace (hnil := hnil) e
    ‖logCharacter η g - 1‖ ≤ logCharacterMetricConstant s (Fintype.card ι) H A * dist 1 g := by
  let := rightMetricSpace (hnil := hnil) e
  let C := bchLogMetricConstant s (Fintype.card ι) H 1
  change ‖logCharacter η g - 1‖ ≤
    (2 + (CircleFourier.characterLipConstant : ℝ) * A) * C * dist 1 g
  by_cases hnear : (C : ℝ) * dist 1 g < 1
  · have hcoord := norm_coordinates_le_of_near_one e c hstructure hc 1 le_rfl g hnear
    have hchar := norm_character_real_sub_one_le (η g.coord)
    have hlinear := hη g.coord
    have hscale := mul_le_mul_of_nonneg_left hcoord A.coe_nonneg
    change ‖e.equivFun g.coord‖ ≤ (C : ℝ) * dist 1 g at hcoord
    have hbound : |η g.coord| ≤ A * ((C : ℝ) * dist 1 g) := hlinear.trans hscale
    apply hchar.trans
    have h := mul_le_mul_of_nonneg_left hbound CircleFourier.characterLipConstant.coe_nonneg
    nlinarith [C.coe_nonneg, dist_nonneg (x := (1 : NilpotentLieBCHGroup L s hnil)) (y := g)]
  · have hfar : 1 ≤ (C : ℝ) * dist 1 g := le_of_not_gt hnear
    apply (CircleFourier.norm_character_sub_one_le_two _).trans
    nlinarith [CircleFourier.characterLipConstant.coe_nonneg, A.coe_nonneg,
      C.coe_nonneg, dist_nonneg (x := (1 : NilpotentLieBCHGroup L s hnil)) (y := g),
      mul_nonneg CircleFourier.characterLipConstant.coe_nonneg A.coe_nonneg]

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem bchLogMetricConstant_le_inverse (s d H : ℕ) :
    bchLogMetricConstant s d H 1 ≤ bchInverseBoxConstant s d H 1 := by
  change bchBoxCoordinateBound s d H 1 + 1 ≤
    (bchBoxCoordinateBound s d H 1 + 2 * 1) * (bchBoxCoordinateBound s d H 1 + 1)
  have h := bchBoxCoordinateBound_nonneg s d H (by norm_num : (0 : ℝ) ≤ 1)
  nlinarith

theorem exists_logCharacterMetricConstant_exp_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (d H : ℕ) (A : ℝ≥0) (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (A : ℝ) ≤ Real.exp p →
      ((2 * logCharacterMetricConstant s d H A : ℝ≥0) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨a, _, hbound⟩ := exists_bchInverseBoxConstant_exp_bound s 0
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget (X + 11 + (X + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro d H A p hp hd hH hA
  have hlog : (bchLogMetricConstant s d H 1 : ℝ) ≤ Real.exp ((p + a) ^ a) :=
    (show (bchLogMetricConstant s d H 1 : ℝ) ≤ bchInverseBoxConstant s d H 1 from
      bchLogMetricConstant_le_inverse s d H).trans
      (hbound d H 1 p hp hd hH (by simp only [NNReal.coe_one, pow_zero]; exact Real.one_le_exp zero_le_one))
  have hfront : 2 + (CircleFourier.characterLipConstant : ℝ) * A ≤ Real.exp (p + 10) := by
    have hpi : (CircleFourier.characterLipConstant : ℝ) ≤ 8 := by
      rw [CircleFourier.coe_characterLipConstant]
      linarith [Real.pi_lt_four]
    have hten : (10 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
    have hone := Real.one_le_exp hp
    rw [Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_right hpi A.coe_nonneg]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsmall : ((2 * logCharacterMetricConstant s d H A : ℝ≥0) : ℝ) ≤
      Real.exp (p + 11 + (p + a) ^ a) := by
    change 2 * ((2 + (CircleFourier.characterLipConstant : ℝ) * A) *
      (bchLogMetricConstant s d H 1 : ℝ)) ≤ _
    calc
      _ ≤ Real.exp 1 * (Real.exp (p + 10) * Real.exp ((p + a) ^ a)) :=
        mul_le_mul htwo (mul_le_mul hfront hlog (by positivity) (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  apply hsmall.trans (Real.exp_le_exp.mpr ?_)
  simpa [X, Polynomial.eval₂_pow] using hpoly p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.MixedOutputGrid
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem norm_masked_density_sum_sub_le {X : Type*} (s : Finset X)
    (a b mask : X → ℝ) (φ : X → ℂ) {G : ℝ} (_hG : 0 ≤ G)
    (hm : ∀ x ∈ s, |mask x| ≤ G) (hφ : ∀ x ∈ s, ‖φ x‖ ≤ 1) :
    ‖(∑ x ∈ s, ((mask x*a x : ℝ) : ℂ)*φ x)-
      (∑ x ∈ s, ((mask x*b x : ℝ) : ℂ)*φ x)‖ ≤ G*(∑ x ∈ s, |a x-b x|) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro x hx
  have he : ((mask x*a x : ℝ) : ℂ)*φ x-((mask x*b x : ℝ) : ℂ)*φ x =
      ((mask x*(a x-b x) : ℝ) : ℂ)*φ x := by push_cast; ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ |mask x| * |a x-b x| * 1 := mul_le_mul_of_nonneg_left (hφ x hx) (by positivity)
    _ ≤ G*|a x-b x| := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (hm x hx) (abs_nonneg _)

noncomputable def gridDensityTest {J : Type*} [Fintype J]
    (f : (J → ℝ) → ℝ) (a S : J → ℝ) (s : Finset (J → ℤ))
    (mask : (J → ℤ) → ℝ) (φ : (J → ℤ) → ℂ) : ℂ :=
  (∑ k ∈ s, ((mask k*f (rectangularLatticePoint a S k) : ℝ) : ℂ)*φ k) / ((∏ j, S j : ℝ) : ℂ)

theorem gridDensityTest_l1_bound {J : Type*} [Fintype J]
    (f g : (J → ℝ) → ℝ) {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) {R δ G : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, 1/S j ≤ δ)
    (hfs : ∀ x, R < ‖x‖ → f x = 0) (hgs : ∀ x, R < ‖x‖ → g x = 0)
    (s : Finset (J → ℤ)) (mask : (J → ℤ) → ℝ) (φ : (J → ℤ) → ℂ)
    (hG : 0 ≤ G) (hm : ∀ k ∈ s, |mask k| ≤ G) (hφ : ∀ k ∈ s, ‖φ k‖ ≤ 1) :
    ‖gridDensityTest f a S s mask φ-gridDensityTest g a S s mask φ‖ ≤
      G*((∫ x, |f x-g x|)+(2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ) := by
  have hprod : 0 < ∏ j, S j := Finset.prod_pos (fun j _ => hS j)
  unfold gridDensityTest
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hprod.le]
  calc
    _ ≤ (G*(∑ k ∈ s, |f (rectangularLatticePoint a S k)-g (rectangularLatticePoint a S k)|))/(∏ j, S j) :=
      div_le_div_of_nonneg_right (norm_masked_density_sum_sub_le s _ _ mask φ hG hm hφ) hprod.le
    _ = G*((∑ k ∈ s, |f (rectangularLatticePoint a S k)-g (rectangularLatticePoint a S k)|)/(∏ j, S j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rectangular_density_finite_l1_le f g hf hg a S hS hR hδ hδ1 hmesh hfs hgs s) hG

theorem gridDensityTest_error {J : Type*} [Fintype J]
    (f g : (J → ℝ) → ℝ) {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) {R δ G ε : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, 1/S j ≤ δ)
    (hfs : ∀ x, R < ‖x‖ → f x = 0) (hgs : ∀ x, R < ‖x‖ → g x = 0)
    (s : Finset (J → ℤ)) (mask : (J → ℤ) → ℝ) (φ : (J → ℤ) → ℂ)
    (hG : 0 ≤ G) (hm : ∀ k ∈ s, |mask k| ≤ G) (hφ : ∀ k ∈ s, ‖φ k‖ ≤ 1)
    (he : (∫ x, |f x-g x|) ≤ ε) :
    ‖gridDensityTest f a S s mask φ-gridDensityTest g a S s mask φ‖ ≤
      G*(ε+(2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ) :=
  (gridDensityTest_l1_bound f g hf hg a S hS hR hδ hδ1 hmesh hfs hgs s mask φ hG hm hφ).trans
    (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) hG)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem frozen_gridDensityTest_error {Z J : Type*} [Fintype Z] [Fintype J]
    (p : FiniteProbabilityWeights Z) (f g : Z → (J → ℝ) → ℝ)
    {Kf Kg : ℝ≥0}
    (hf : ∀ z, p.weight z ≠ 0 → LipschitzWith Kf (f z))
    (hg : ∀ z, p.weight z ≠ 0 → LipschitzWith Kg (g z))
    (a S : Z → J → ℝ) (hS : ∀ z j, 0 < S z j) {R δ G ε : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z j, 1/S z j ≤ δ)
    (hfs : ∀ z, p.weight z ≠ 0 → ∀ x, R < ‖x‖ → f z x = 0)
    (hgs : ∀ z, p.weight z ≠ 0 → ∀ x, R < ‖x‖ → g z x = 0)
    (s : Z → Finset (J → ℤ)) (mask : Z → (J → ℤ) → ℝ) (φ : Z → (J → ℤ) → ℂ)
    (hG : 0 ≤ G)
    (hm : ∀ z, p.weight z ≠ 0 → ∀ k ∈ s z, |mask z k| ≤ G)
    (hφ : ∀ z, p.weight z ≠ 0 → ∀ k ∈ s z, ‖φ z k‖ ≤ 1)
    (he : p.mean (fun z => ∫ x, |f z x-g z x|) ≤ ε) :
    ‖p.complexMean (fun z => gridDensityTest (f z) (a z) (S z) (s z) (mask z) (φ z))-
      p.complexMean (fun z => gridDensityTest (g z) (a z) (S z) (s z) (mask z) (φ z))‖ ≤
      G*(ε+(2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ) := by
  let E := (2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ
  calc
    _ ≤ p.mean (fun z => G*((∫ x, |f z x-g z x|)+E)) :=
      p.norm_complexMean_sub_le _ _ _ (fun z hz => gridDensityTest_l1_bound
        (f z) (g z) (hf z hz) (hg z hz) (a z) (S z) (hS z) hR hδ hδ1 (hmesh z)
        (hfs z hz) (hgs z hz) (s z) (mask z) (φ z) hG (hm z hz) (hφ z hz))
    _ = G*(p.mean (fun z => ∫ x, |f z x-g z x|)+E) := by
      rw [p.mean_const_mul, p.mean_add, p.mean_const]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add he le_rfl) hG

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {Q : Type*} [Fintype Q] (I : Q → Type*) [∀ q, Fintype (I q)]

theorem sigmaAxisCoordinates_norm (v : (Σ q, I q) → ℝ) :
    ‖sigmaAxisCoordinates I v‖ = ‖v‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
      (fun q => sigmaAxisProjection_norm_apply_le I q v)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (sigmaAxisCoordinates I v))).mpr
    intro a
    exact (norm_le_pi_norm (sigmaAxisCoordinates I v a.1) a.2).trans
      (norm_le_pi_norm (sigmaAxisCoordinates I v) a.1)

theorem sigmaAxisCoordinates_lipschitz : LipschitzWith 1 (sigmaAxisCoordinates I) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub, sigmaAxisCoordinates_norm]
  exact le_rfl

theorem grouped_gridDensityTest_error
    (f g : (∀ q, I q → ℝ) → ℝ) {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (a S : (Σ q, I q) → ℝ) (hS : ∀ j, 0 < S j) {R δ G ε : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, 1/S j ≤ δ)
    (hfs : ∀ v, R < ‖v‖ → f v = 0) (hgs : ∀ v, R < ‖v‖ → g v = 0)
    (s : Finset ((Σ q, I q) → ℤ)) (mask : ((Σ q, I q) → ℤ) → ℝ)
    (φ : ((Σ q, I q) → ℤ) → ℂ) (hG : 0 ≤ G)
    (hm : ∀ k ∈ s, |mask k| ≤ G) (hφ : ∀ k ∈ s, ‖φ k‖ ≤ 1)
    (he : (∫ v, |f v-g v|) ≤ ε) :
    ‖gridDensityTest (f ∘ sigmaAxisCoordinates I) a S s mask φ-
      gridDensityTest (g ∘ sigmaAxisCoordinates I) a S s mask φ‖ ≤
      G*(ε+(2*R+2)^Fintype.card (Σ q, I q)*((Kf : ℝ)+Kg)*δ) := by
  apply gridDensityTest_error (f ∘ sigmaAxisCoordinates I) (g ∘ sigmaAxisCoordinates I)
    (by simpa only [mul_one] using hf.comp (sigmaAxisCoordinates_lipschitz I))
    (by simpa only [mul_one] using hg.comp (sigmaAxisCoordinates_lipschitz I))
    a S hS hR hδ hδ1 hmesh
    (fun v hv => hfs _ (by simpa only [sigmaAxisCoordinates_norm] using hv))
    (fun v hv => hgs _ (by simpa only [sigmaAxisCoordinates_norm] using hv))
    s mask φ hG hm hφ
  have hi := (sigmaAxisCoordinates_measurePreserving I).integral_comp
    (sigmaAxisCoordinates I).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun v => |f v-g v|)
  exact hi.trans_le he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem sliced_gridDensityTest_error {Z J : Type*} [MeasurableSpace Z] [Fintype J]
    (μ : Measure Z) [IsFiniteMeasure μ] (f g : Z → (J → ℝ) → ℝ)
    {Kf Kg : ℝ≥0} (hf : ∀ z, LipschitzWith Kf (f z)) (hg : ∀ z, LipschitzWith Kg (g z))
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) {R δ G ε : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, 1/S j ≤ δ)
    (hfs : ∀ z x, R < ‖x‖ → f z x = 0) (hgs : ∀ z x, R < ‖x‖ → g z x = 0)
    (s : Finset (J → ℤ)) (mask : Z → (J → ℤ) → ℝ) (φ : Z → (J → ℤ) → ℂ)
    (hG : 0 ≤ G) (hm : ∀ z k, k ∈ s → |mask z k| ≤ G) (hφ : ∀ z k, k ∈ s → ‖φ z k‖ ≤ 1)
    (hL : Integrable (fun z => ∫ x, |f z x-g z x|) μ)
    (he : (∫ z, (∫ x, |f z x-g z x|) ∂μ) ≤ ε) :
    ‖∫ z, gridDensityTest (f z) a S s (mask z) (φ z)-gridDensityTest (g z) a S s (mask z) (φ z) ∂μ‖ ≤
      G*(ε+μ.real Set.univ*((2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ)) := by
  let E := (2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ
  have hi : Integrable (fun z => G*((∫ x, |f z x-g z x|)+E)) μ :=
    (hL.add (integrable_const E)).const_mul G
  calc
    _ ≤ ∫ z, ‖gridDensityTest (f z) a S s (mask z) (φ z)-gridDensityTest (g z) a S s (mask z) (φ z)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, G*((∫ x, |f z x-g z x|)+E) ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hi
        (Filter.Eventually.of_forall (fun z => gridDensityTest_l1_bound (f z) (g z) (hf z) (hg z)
          a S hS hR hδ hδ1 hmesh (hfs z) (hgs z) s (mask z) (φ z) hG (hm z) (hφ z)))
    _ = G*((∫ z, (∫ x, |f z x-g z x|) ∂μ)+μ.real Set.univ*E) := by
      rw [integral_const_mul, integral_add hL (integrable_const E), integral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add he le_rfl) hG

theorem partial_gridDensityTest_error {Z J : Type*} [MeasurableSpace Z] [Fintype J]
    (μ : Measure Z) [IsFiniteMeasure μ] (f g : Z → (J → ℝ) → ℝ)
    {Kf Kg : ℝ≥0} (hf : ∀ z, LipschitzWith Kf (f z)) (hg : ∀ z, LipschitzWith Kg (g z))
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) {R δ G ε : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, 1/S j ≤ δ)
    (hfs : ∀ z x, R < ‖x‖ → f z x = 0) (hgs : ∀ z x, R < ‖x‖ → g z x = 0)
    (s : Finset (J → ℤ)) (mask : Z → (J → ℤ) → ℝ) (φ : Z → (J → ℤ) → ℂ)
    (hG : 0 ≤ G) (hm : ∀ z k, k ∈ s → |mask z k| ≤ G) (hφ : ∀ z k, k ∈ s → ‖φ z k‖ ≤ 1)
    (hfg : Integrable (fun p : Z × (J → ℝ) => f p.1 p.2-g p.1 p.2) (μ.prod volume))
    (he : (∫ p : Z × (J → ℝ), |f p.1 p.2-g p.1 p.2| ∂μ.prod volume) ≤ ε) :
    ‖∫ z, gridDensityTest (f z) a S s (mask z) (φ z)-gridDensityTest (g z) a S s (mask z) (φ z) ∂μ‖ ≤
      G*(ε+μ.real Set.univ*((2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ)) := by
  have habs : Integrable (fun p : Z × (J → ℝ) => |f p.1 p.2-g p.1 p.2|) (μ.prod volume) := by
    simpa only [Real.norm_eq_abs] using hfg.norm
  apply sliced_gridDensityTest_error μ f g hf hg a S hS hR hδ hδ1 hmesh hfs hgs s mask φ hG hm hφ
    habs.integral_prod_left
  rw [← integral_prod _ habs]
  exact he

end Erdos3

end

section

namespace Erdos3

open scoped NNReal BigOperators

theorem FiniteProbabilityWeights.mean_lipschitz {Ω X : Type*} [Fintype Ω] [PseudoMetricSpace X]
    (p : FiniteProbabilityWeights Ω) (f : Ω → X → ℝ) {K : ℝ≥0}
    (hf : ∀ a, p.weight a ≠ 0 → LipschitzWith K (f a)) :
    LipschitzWith K (fun x => p.mean (fun a => f a x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← p.mean_sub]
  apply p.abs_mean_le_on_support
  intro a ha
  exact (hf a ha).dist_le_mul x y

theorem gridDensityTest_mean {Ω J : Type*} [Fintype Ω] [Fintype J]
    (p : FiniteProbabilityWeights Ω) (f : Ω → (J → ℝ) → ℝ)
    (a S : J → ℝ) (s : Finset (J → ℤ)) (mask : (J → ℤ) → ℝ) (φ : (J → ℤ) → ℂ) :
    gridDensityTest (fun x => p.mean (fun t => f t x)) a S s mask φ =
      p.complexMean (fun t => gridDensityTest (f t) a S s mask φ) := by
  unfold gridDensityTest FiniteProbabilityWeights.complexMean FiniteProbabilityWeights.mean
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_div, mul_div_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro k _
  ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem partial_gridDensityTest_error_ae {Z J : Type*} [MeasurableSpace Z] [Fintype J]
    (μ : Measure Z) [IsFiniteMeasure μ] (f g : Z → (J → ℝ) → ℝ)
    {Kf Kg : ℝ≥0} (a S : J → ℝ) (hS : ∀ j, 0 < S j) {R δ G ε : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, 1/S j ≤ δ)
    (hgood : ∀ᵐ z ∂μ, LipschitzWith Kf (f z) ∧ LipschitzWith Kg (g z) ∧
      (∀ x, R < ‖x‖ → f z x = 0) ∧ (∀ x, R < ‖x‖ → g z x = 0))
    (s : Finset (J → ℤ)) (mask : Z → (J → ℤ) → ℝ) (φ : Z → (J → ℤ) → ℂ)
    (hG : 0 ≤ G) (hm : ∀ z k, k ∈ s → |mask z k| ≤ G) (hφ : ∀ z k, k ∈ s → ‖φ z k‖ ≤ 1)
    (hfg : Integrable (fun p : Z × (J → ℝ) => f p.1 p.2-g p.1 p.2) (μ.prod volume))
    (he : (∫ p : Z × (J → ℝ), |f p.1 p.2-g p.1 p.2| ∂μ.prod volume) ≤ ε) :
    ‖∫ z, gridDensityTest (f z) a S s (mask z) (φ z)-gridDensityTest (g z) a S s (mask z) (φ z) ∂μ‖ ≤
      G*(ε+μ.real Set.univ*((2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ)) := by
  let E := (2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ
  have habs : Integrable (fun p : Z × (J → ℝ) => |f p.1 p.2-g p.1 p.2|) (μ.prod volume) := by
    simpa only [Real.norm_eq_abs] using hfg.norm
  have hL := habs.integral_prod_left
  have hi : Integrable (fun z => G*((∫ x, |f z x-g z x|)+E)) μ :=
    (hL.add (integrable_const E)).const_mul G
  have hiter : (∫ z, (∫ x, |f z x-g z x|) ∂μ) ≤ ε := by
    rw [← integral_prod _ habs]
    exact he
  calc
    _ ≤ ∫ z, ‖gridDensityTest (f z) a S s (mask z) (φ z)-gridDensityTest (g z) a S s (mask z) (φ z)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, G*((∫ x, |f z x-g z x|)+E) ∂μ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hi
      filter_upwards [hgood] with z hz
      exact gridDensityTest_l1_bound (f z) (g z) hz.1 hz.2.1 a S hS hR hδ hδ1 hmesh
        hz.2.2.1 hz.2.2.2 s (mask z) (φ z) hG (hm z) (hφ z)
    _ = G*((∫ z, (∫ x, |f z x-g z x|) ∂μ)+μ.real Set.univ*E) := by
      rw [integral_const_mul, integral_add hL (integrable_const E), integral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hiter le_rfl) hG

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem finiteSource_gridDensityTest_error {Ω T J : Type*} [Fintype Ω]
    [MeasurableSpace T] [Fintype J]
    (p : FiniteProbabilityWeights Ω) (F : Ω → T) (μ : Measure T) [IsProbabilityMeasure μ]
    (U : Set T) (hF : ∀ a, F a ∈ U) (hμ : ∀ᵐ t ∂μ, t ∈ U)
    (ρ : T → (J → ℝ) → ℝ) (hρ : Measurable (Function.uncurry ρ))
    (H K : ℝ≥0) (hcap : ∀ t ∈ U, ∀ v, ρ t v ∈ Set.Icc (0 : ℝ) H)
    (hlip : ∀ t ∈ U, LipschitzWith K (ρ t))
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) {R δ G ε : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, 1 / S j ≤ δ)
    (hs : ∀ t ∈ U, ∀ v, R < ‖v‖ → ρ t v = 0)
    (s : Finset (J → ℤ)) (mask : (J → ℤ) → ℝ) (φ : (J → ℤ) → ℂ)
    (hG : 0 ≤ G) (hm : ∀ k ∈ s, |mask k| ≤ G) (hφ : ∀ k ∈ s, ‖φ k‖ ≤ 1)
    (he : (∫ v, |p.mean (fun t => ρ (F t) v) - densityMixture μ ρ v|) ≤ ε) :
    ‖p.complexMean (fun t => gridDensityTest (ρ (F t)) a S s mask φ) -
      gridDensityTest (densityMixture μ ρ) a S s mask φ‖ ≤
        G * (ε + (2 * R + 2)^Fintype.card J * ((K : ℝ) + K) * δ) := by
  have hmean := p.mean_lipschitz (fun t => ρ (F t)) (fun t _ => hlip _ (hF t))
  have hmix := densityMixture_uniform_bound μ ρ H K
    (fun v => (hρ.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (hμ.mono (fun t ht => ⟨hcap t ht, hlip t ht⟩))
  have hfs (v) (hv : R < ‖v‖) : p.mean (fun t => ρ (F t) v) = 0 := by
    have hz : (fun t => ρ (F t) v) = fun _ => 0 := funext (fun t => hs _ (hF t) v hv)
    rw [hz, p.mean_const]
  have hgs (v) (hv : R < ‖v‖) : densityMixture μ ρ v = 0 :=
    integral_eq_zero_of_ae (hμ.mono (fun t ht => hs t ht v hv))
  rw [← gridDensityTest_mean]
  exact gridDensityTest_error _ _ hmean hmix.2 a S hS hR hδ hδ1 hmesh hfs hgs
    s mask φ hG hm hφ he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem partial_gridDensityTest_family_error_ae {Z J : Type*} [MeasurableSpace Z] [Fintype J]
    (μ : Measure Z) [IsFiniteMeasure μ] (f g : Z → (J → ℝ) → ℝ)
    {Kf Kg : ℝ≥0} (a S : Z → J → ℝ) (hS : ∀ z j, 0 < S z j) {R δ G ε : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z j, 1/S z j ≤ δ)
    (hgood : ∀ᵐ z ∂μ, LipschitzWith Kf (f z) ∧ LipschitzWith Kg (g z) ∧
      (∀ x, R < ‖x‖ → f z x = 0) ∧ (∀ x, R < ‖x‖ → g z x = 0))
    (s : Z → Finset (J → ℤ)) (mask : Z → (J → ℤ) → ℝ) (φ : Z → (J → ℤ) → ℂ)
    (hG : 0 ≤ G) (hm : ∀ z k, k ∈ s z → |mask z k| ≤ G) (hφ : ∀ z k, k ∈ s z → ‖φ z k‖ ≤ 1)
    (hfg : Integrable (fun p : Z × (J → ℝ) => f p.1 p.2-g p.1 p.2) (μ.prod volume))
    (he : (∫ p : Z × (J → ℝ), |f p.1 p.2-g p.1 p.2| ∂μ.prod volume) ≤ ε) :
    ‖∫ z, gridDensityTest (f z) (a z) (S z) (s z) (mask z) (φ z)-gridDensityTest (g z) (a z) (S z) (s z) (mask z) (φ z) ∂μ‖ ≤
      G*(ε+μ.real Set.univ*((2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ)) := by
  let E := (2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ
  have habs : Integrable (fun p : Z × (J → ℝ) => |f p.1 p.2-g p.1 p.2|) (μ.prod volume) := by
    simpa only [Real.norm_eq_abs] using hfg.norm
  have hL := habs.integral_prod_left
  have hi : Integrable (fun z => G*((∫ x, |f z x-g z x|)+E)) μ :=
    (hL.add (integrable_const E)).const_mul G
  have hiter : (∫ z, (∫ x, |f z x-g z x|) ∂μ) ≤ ε := by
    rw [← integral_prod _ habs]
    exact he
  calc
    _ ≤ ∫ z, ‖gridDensityTest (f z) (a z) (S z) (s z) (mask z) (φ z)-gridDensityTest (g z) (a z) (S z) (s z) (mask z) (φ z)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, G*((∫ x, |f z x-g z x|)+E) ∂μ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hi
      filter_upwards [hgood] with z hz
      exact gridDensityTest_l1_bound (f z) (g z) hz.1 hz.2.1 (a z) (S z) (hS z) hR hδ hδ1 (hmesh z)
        hz.2.2.1 hz.2.2.2 (s z) (mask z) (φ z) hG (hm z) (hφ z)
    _ = G*((∫ z, (∫ x, |f z x-g z x|) ∂μ)+μ.real Set.univ*E) := by
      rw [integral_const_mul, integral_add hL (integrable_const E), integral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hiter le_rfl) hG

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem image_comparison_on_output_grid {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (U V : Ω → (J → ℝ)) (hU : Measurable U) (hV : Measurable V)
    (f g : (J → ℝ) → ℝ) {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hUf : μ.map U = realDensityMeasure volume f) (hVg : μ.map V = realDensityMeasure volume g)
    {ε : ℝ} (he : ∀ φ : (J → ℝ) → ℝ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      |mappedTest μ U φ-mappedTest μ V φ| ≤ ε)
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) {R δ G : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, 1/S j ≤ δ)
    (hfs : ∀ x, R < ‖x‖ → f x = 0) (hgs : ∀ x, R < ‖x‖ → g x = 0)
    (s : Finset (J → ℤ)) (mask : (J → ℤ) → ℝ) (φ : (J → ℤ) → ℂ)
    (hG : 0 ≤ G) (hm : ∀ k ∈ s, |mask k| ≤ G) (hφ : ∀ k ∈ s, ‖φ k‖ ≤ 1) :
    ‖gridDensityTest f a S s mask φ-gridDensityTest g a S s mask φ‖ ≤
      G*(ε+(2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ) := by
  apply gridDensityTest_error f g hf hg a S hS hR hδ hδ1 hmesh hfs hgs s mask φ hG hm hφ
  exact imageComparison_density_l1 μ volume U V hU hV f g hf.continuous.measurable hg.continuous.measurable
    (compactBox_integrable f hf.continuous R hfs) (compactBox_integrable g hg.continuous R hgs)
    hf0 hg0 hUf hVg he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem partial_image_comparison_on_output_grid {Ω Z J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [Fintype J]
    (μ : Measure Ω) (ν : Measure Z) [IsFiniteMeasure ν]
    (U V : Ω → Z × (J → ℝ)) (hU : Measurable U) (hV : Measurable V)
    (f g : Z → (J → ℝ) → ℝ)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (hfi : Integrable (Function.uncurry f) (ν.prod volume))
    (hgi : Integrable (Function.uncurry g) (ν.prod volume))
    (hf0 : ∀ z x, 0 ≤ f z x) (hg0 : ∀ z x, 0 ≤ g z x)
    (hUf : μ.map U = realDensityMeasure (ν.prod volume) (Function.uncurry f))
    (hVg : μ.map V = realDensityMeasure (ν.prod volume) (Function.uncurry g))
    {ε : ℝ} (he : ∀ φ : Z × (J → ℝ) → ℝ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      |mappedTest μ U φ-mappedTest μ V φ| ≤ ε)
    {Kf Kg : ℝ≥0} (hf : ∀ z, LipschitzWith Kf (f z)) (hg : ∀ z, LipschitzWith Kg (g z))
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) {R δ G : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, 1/S j ≤ δ)
    (hfs : ∀ z x, R < ‖x‖ → f z x = 0) (hgs : ∀ z x, R < ‖x‖ → g z x = 0)
    (s : Finset (J → ℤ)) (mask : Z → (J → ℤ) → ℝ) (φ : Z → (J → ℤ) → ℂ)
    (hG : 0 ≤ G) (hm : ∀ z k, k ∈ s → |mask z k| ≤ G) (hφ : ∀ z k, k ∈ s → ‖φ z k‖ ≤ 1) :
    ‖∫ z, gridDensityTest (f z) a S s (mask z) (φ z)-gridDensityTest (g z) a S s (mask z) (φ z) ∂ν‖ ≤
      G*(ε+ν.real Set.univ*((2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ)) := by
  apply partial_gridDensityTest_error ν f g hf hg a S hS hR hδ hδ1 hmesh hfs hgs s mask φ hG hm hφ
    (hfi.sub hgi)
  exact imageComparison_density_l1 μ (ν.prod volume) U V hU hV (Function.uncurry f) (Function.uncurry g)
    hfm hgm hfi hgi (fun p => hf0 p.1 p.2) (fun p => hg0 p.1 p.2) hUf hVg he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem mixed_output_grid_error {W I J : Type*} [MeasurableSpace W]
    [Fintype I] [Fintype J] (select : J ↪ I) (μ : Measure W) [IsProbabilityMeasure μ]
    (f g : W → (I → ℝ) → ℝ) {Kf Kg : ℝ≥0} (R : ℝ≥0)
    (hgood : ∀ᵐ w ∂μ, LipschitzWith Kf (f w) ∧ LipschitzWith Kg (g w) ∧
      (∀ v, (R : ℝ) < ‖v‖ → f w v = 0) ∧ (∀ v, (R : ℝ) < ‖v‖ → g w v = 0))
    (hfg : Integrable (fun p : W × (I → ℝ) => f p.1 p.2-g p.1 p.2) (μ.prod volume))
    {ε : ℝ} (he : (∫ p : W × (I → ℝ), |f p.1 p.2-g p.1 p.2| ∂μ.prod volume) ≤ ε)
    (a S : W × (UnselectedColumn select → ℝ) → J → ℝ)
    (hS : ∀ p j, 0 < S p j) {mesh M : ℝ}
    (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1) (hmesh : ∀ p j, 1/S p j ≤ mesh)
    (grid : W × (UnselectedColumn select → ℝ) → Finset (J → ℤ)) (mask : W × (UnselectedColumn select → ℝ) → (J → ℤ) → ℝ)
    (φ : W × (UnselectedColumn select → ℝ) → (J → ℤ) → ℂ)
    (hM : 0 ≤ M) (hmask : ∀ p k, k ∈ grid p → |mask p k| ≤ M)
    (hφ : ∀ p k, k ∈ grid p → ‖φ p k‖ ≤ 1) :
    ‖∫ p : W × (UnselectedColumn select → ℝ),
      gridDensityTest (selectedOutputSlice select (f p.1) p.2) (a p) (S p) (grid p) (mask p) (φ p)-
      gridDensityTest (selectedOutputSlice select (g p.1) p.2) (a p) (S p) (grid p) (mask p) (φ p) ∂μ.prod volume‖ ≤
      M*(ε+(2*(R : ℝ))^Fintype.card (UnselectedColumn select)*
        ((2*(R : ℝ)+2)^Fintype.card J*((Kf : ℝ)+Kg)*mesh)) := by
  let ν := μ.prod (continuousOutputBoxMeasure (UnselectedColumn select) R)
  let F := fun p : W × (UnselectedColumn select → ℝ) => selectedOutputSlice select (f p.1) p.2
  let G := fun p : W × (UnselectedColumn select → ℝ) => selectedOutputSlice select (g p.1) p.2
  let test := fun p => gridDensityTest (F p) (a p) (S p) (grid p) (mask p) (φ p)-
    gridDensityTest (G p) (a p) (S p) (grid p) (mask p) (φ p)
  have hsplit := selectedOutput_restricted_l1 select μ R
    (fun p => f p.1 p.2-g p.1 p.2) hfg he
  have hs : ∀ᵐ p ∂ν, LipschitzWith Kf (F p) ∧ LipschitzWith Kg (G p) ∧
      (∀ y, (R : ℝ) < ‖y‖ → F p y = 0) ∧ (∀ y, (R : ℝ) < ‖y‖ → G p y = 0) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgood] with p hp
    exact ⟨selectedOutputSlice_lipschitz select hp.1 p.2,
      selectedOutputSlice_lipschitz select hp.2.1 p.2,
      selectedOutputSlice_support_right select hp.2.2.1 p.2,
      selectedOutputSlice_support_right select hp.2.2.2 p.2⟩
  have hbound := partial_gridDensityTest_family_error_ae ν F G a S hS R.coe_nonneg
    hmesh0 hmesh1 hmesh hs grid mask φ hM hmask hφ hsplit.1 hsplit.2
  have hrestrict : (∫ p, test p ∂ν) = ∫ p, test p ∂μ.prod volume := by
    change (∫ p, test p ∂μ.prod (continuousOutputBoxMeasure (UnselectedColumn select) R)) = _
    rw [continuousOutputBoxMeasure_prod]
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgood] with p hp
    intro hout
    have hx : (R : ℝ) < ‖p.2‖ := lt_of_not_ge (fun hx => hout
      ⟨Set.mem_univ _, (continuousOutputBox_mem_iff R p.2).mpr hx⟩)
    have hF : F p = 0 := funext (fun y => selectedOutputSlice_support_left select hp.2.2.1 p.2 y hx)
    have hG : G p = 0 := funext (fun y => selectedOutputSlice_support_left select hp.2.2.2 p.2 y hx)
    simp only [test, hF, hG, sub_self]
  change ‖∫ p, test p ∂μ.prod volume‖ ≤ _
  rw [← hrestrict]
  simpa only [ν, continuousOutputBoxMeasure_prod_mass] using hbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UnitCoefficientSourceMarginal
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

noncomputable def unitCoefficientSource (I : Type*) [Fintype I] : Measure (I → ℝ) :=
  realDensityMeasure volume (smoothProductProfile I)

instance unitCoefficientSource_probability (I : Type*) [Fintype I] :
    IsProbabilityMeasure (unitCoefficientSource I) :=
  realDensityMeasure_probability volume _
    ((smoothProductProfile_contDiff I).continuous.integrable_of_hasCompactSupport (smoothProductProfile_compact I))
    (fun r => (smoothProductProfile_range I r).1) (smoothProductProfile_integral I)

theorem unitCoefficientSource_norm_le (I : Type*) [Fintype I] :
    ∀ᵐ r ∂unitCoefficientSource I, ‖r‖ ≤ 1 := by
  have hi : Integrable (smoothProductProfile I) := (smoothProductProfile_contDiff I).continuous.integrable_of_hasCompactSupport
    (smoothProductProfile_compact I)
  have hnull : unitCoefficientSource I {r | 1 < ‖r‖} = 0 := by
    rw [unitCoefficientSource, realDensityMeasure_apply volume _ hi
      (fun r => (smoothProductProfile_range I r).1) (measurableSet_lt measurable_const measurable_norm)]
    have hz : (∫ r in {r : I → ℝ | 1 < ‖r‖}, smoothProductProfile I r) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      exact fun r hr => smoothProductProfile_zero_outside I r hr
    rw [hz, ENNReal.ofReal_zero]
  exact (ae_iff.mpr (by simpa only [not_le] using hnull))

theorem unitCoefficientSource_affine_law {I : Type*} [Fintype I]
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) :
    (unitCoefficientSource I).map (fun r i => c i+w i*r i) =
      realDensityMeasure volume (affineProductProfile c w) :=
  affineProductProfile_law c w hw

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Matrix

theorem unitCoefficientSource_pi (I : Type*) [Fintype I] :
    unitCoefficientSource I = Measure.pi (fun _ : I => realDensityMeasure volume smoothProbabilityProfile) := by
  symm
  exact realDensityMeasure_pi (fun _ => volume) (fun _ => smoothProbabilityProfile)
    (fun _ => smoothProbabilityProfile_contDiff.continuous.integrable_of_hasCompactSupport
      smoothProbabilityProfile_compact) (fun _ r => (smoothProbabilityProfile_range r).1)

theorem unitCoefficientSource_reindex {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) :
    (unitCoefficientSource I).map (fun r => r ∘ e.symm) = unitCoefficientSource J := by
  let : IsProbabilityMeasure (realDensityMeasure volume smoothProbabilityProfile) :=
    realDensityMeasure_probability volume _
      (smoothProbabilityProfile_contDiff.continuous.integrable_of_hasCompactSupport
        smoothProbabilityProfile_compact)
      (fun r => (smoothProbabilityProfile_range r).1) smoothProbabilityProfile_integral
  rw [unitCoefficientSource_pi, unitCoefficientSource_pi]
  have he : (MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e : (I → ℝ) → J → ℝ) =
      fun r => r ∘ e.symm := by
    funext r j
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [← he]
  exact Measure.pi_map_piCongrLeft e (fun _ => realDensityMeasure volume smoothProbabilityProfile)

theorem affineCoefficientProduct_unit_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (c w : J → ℝ) (hw : ∀ j, 0 < w j) :
    (unitCoefficientSource I).map (fun r j => c j+w j*r (e.symm j)) =
      Measure.pi (fun j => affineCoefficientMeasure (c j) (w j)) := by
  have hm : Measurable (fun r : J → ℝ => fun j => c j+w j*r j) := by fun_prop
  have he : Measurable (fun r : I → ℝ => r ∘ e.symm) := by fun_prop
  change (unitCoefficientSource I).map
    ((fun r : J → ℝ => fun j => c j+w j*r j) ∘ (fun r => r ∘ e.symm)) = _
  rw [← Measure.map_map hm he, unitCoefficientSource_reindex,
    unitCoefficientSource_affine_law c w hw, affineCoefficientProduct_density c w hw]

theorem normalizedIntegerColumns_one_mulVec {O J : Type*}
    [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J]
    (A : Matrix O J ℤ) (S v : J → ℝ) :
    A.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => S j*v j) =
      normalizedIntegerColumns A S (fun _ => 1) *ᵥ v := by
  ext i
  change (∑ j, (A i j : ℝ)*(S j*v j)) = ∑ j, normalizedIntegerColumns A S (fun _ => 1) i j*v j
  simp only [normalizedIntegerColumns_entry_div, div_one]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem affineCoefficientProduct_scaled_image {I J O : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype O] [DecidableEq O]
    (e : I ≃ J) (A : Matrix O J ℤ) (c w S : J → ℝ)
    (hw : ∀ j, 0 < w j) (hS : ∀ j, 0 < S j) :
    (Measure.pi (fun j => affineCoefficientMeasure (S j*c j) (S j*w j))).map
      (fun a => A.map (Int.cast : ℤ → ℝ) *ᵥ a) =
      (unitCoefficientSource I).map (fun r =>
        normalizedIntegerColumns (A.submatrix id e) (S ∘ e) (fun _ => 1) *ᵥ
          (fun i => c (e i)+w (e i)*r i)) := by
  have hsample : Measurable (fun r : I → ℝ => fun j => S j*c j+S j*w j*r (e.symm j)) := by fun_prop
  have hmatrix : Measurable (fun a => A.map (Int.cast : ℤ → ℝ) *ᵥ a) :=
    (matrixSupCLM _).continuous.measurable
  rw [← affineCoefficientProduct_unit_reindex e _ _ (fun j => mul_pos (hS j) (hw j)),
    Measure.map_map hmatrix hsample]
  congr 1
  funext r
  let v : I → ℝ := fun i => S (e i)*(c (e i)+w (e i)*r i)
  have hv : (fun j => S j*c j+S j*w j*r (e.symm j)) = v ∘ e.symm := by
    funext j
    simp only [v, Function.comp_apply, e.apply_symm_apply]
    ring
  change A.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => S j*c j+S j*w j*r (e.symm j)) = _
  have hr := Matrix.submatrix_mulVec_equiv (A.map (Int.cast : ℤ → ℝ)) v id e
  simp only [Function.comp_id] at hr
  rw [hv, ← hr]
  exact normalizedIntegerColumns_one_mulVec (A.submatrix id e) (S ∘ e) _

end Erdos3

end

section

namespace Erdos3

open MeasureTheory ProbabilityTheory

theorem unitCoefficientProjection_measurable {I J : Type*} (e : I → J) :
    Measurable (fun r : J → ℝ => r ∘ e) :=
  Measurable.of_eval (fun index => measurable_pi_apply (e index))

theorem unitCoefficientSource_marginal {I J : Type*} [Fintype I] [Fintype J]
    (e : I ↪ J) :
    (unitCoefficientSource J).map (fun r => r ∘ e) = unitCoefficientSource I := by
  let ν : Measure ℝ := realDensityMeasure volume smoothProbabilityProfile
  have : IsProbabilityMeasure ν :=
    realDensityMeasure_probability volume _
      (smoothProbabilityProfile_contDiff.continuous.integrable_of_hasCompactSupport
        smoothProbabilityProfile_compact)
      (fun r => (smoothProbabilityProfile_range r).1) smoothProbabilityProfile_integral
  rw [unitCoefficientSource_pi, unitCoefficientSource_pi]
  change (Measure.pi (fun _ : J => ν)).map (fun r => r ∘ e) =
    Measure.pi (fun _ : I => ν)
  have hind : iIndepFun (fun j : J => fun r : J → ℝ => r j)
      (Measure.pi (fun _ : J => ν)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have he := hind.precomp e.injective
  have hm := he.map_fun_eq_pi_map (fun i => (measurable_pi_apply (e i)).aemeasurable)
  change (Measure.pi (fun _ : J => ν)).map (fun r => r ∘ e) = _ at hm
  rw [hm]
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : J => ν) (e i)).map_eq

theorem unitCoefficientSource_marginal_preserving {I J : Type*} [Fintype I] [Fintype J]
    (e : I ↪ J) :
    MeasurePreserving (fun r : J → ℝ => r ∘ e)
      (unitCoefficientSource J) (unitCoefficientSource I) :=
  ⟨unitCoefficientProjection_measurable e, unitCoefficientSource_marginal e⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CentralOrbitMetric
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal ENNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem central_logCharacter_coset_dist_le (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ T : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)))
    (hT : ∀ z ∈ T, ∀ v : L, ⁅z.coord, v⁆ = 0)
    (η : L →ₗ[ℝ] ℝ) (A : ℝ≥0) (hη : ∀ x, |η x| ≤ A * ‖e.equivFun x‖)
    (hint : ∀ γ ∈ Γ, ∃ n : ℤ, η γ.coord = n) (x y : T) :
    letI := quotientMetricSpace e Γ hΓ
    dist (logCharacter η x.val) (logCharacter η y.val) ≤
      logCharacterMetricConstant s (Fintype.card ι) H A *
        dist (QuotientGroup.mk x.val : _ ⧸ Γ) (QuotientGroup.mk y.val) := by
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace_isIsometricSMul (hnil := hnil) e
  let := quotientMetricSpace e Γ hΓ
  let K := logCharacterMetricConstant s (Fintype.card ι) H A
  have hdist (γ : Γ) : dist (logCharacter η x.val) (logCharacter η y.val) ≤
      K * dist x.val (y.val * γ.val) := by
    rw [dist_eq_norm, logCharacter_norm_sub_eq_relative η x.val y.val γ.val
      (hT x.val x.property) (hT y.val y.property) (logCharacter_of_integral η γ.val (hint γ.val γ.property))]
    have h := logCharacter_dist_one_le e c hstructure hc η A hη (y.val * γ.val * x.val⁻¹)
    have heq : dist (1 : NilpotentLieBCHGroup L s hnil) (y.val * γ.val * x.val⁻¹) =
        dist x.val (y.val * γ.val) := by
      simpa only [mul_inv_cancel] using dist_mul_right x.val (y.val * γ.val) x.val⁻¹
    exact h.trans_eq (congrArg (fun r : ℝ => (K : ℝ) * r) heq)
  have he : edist (logCharacter η x.val) (logCharacter η y.val) ≤
      (K : ℝ≥0∞) * edist (QuotientGroup.mk x.val : _ ⧸ Γ) (QuotientGroup.mk y.val) := by
    rw [quotientMetricSpace_edist_mk, ENNReal.mul_iInf (by simp)]
    apply le_iInf
    intro γ
    simpa only [edist_dist, ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_le_ofReal (hdist γ)
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)) he
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg] using h

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.BooleanCanonicalLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def productMinorEntryLog (q h : ℕ) (P : ℝ) : ℝ := P+h+(h : ℝ)*q
def productMinorPartialLog (q h : ℕ) (P : ℝ) : ℝ := P+2*h+(h : ℝ)*q
def productMinorInverseLog (j q h : ℕ) (P E : ℝ) : ℝ :=
  j+(j : ℝ)^2+(j-1 : ℕ)*productMinorEntryLog q h P+E
def productMinorDerivativeLog (n j q h : ℕ) (P : ℝ) : ℝ :=
  n+j+productMinorPartialLog q h P
def productMinorDeterminantLog (n j q h : ℕ) (P : ℝ) : ℝ :=
  n+(j : ℝ)^2+j+productMinorPartialLog q h P+j*(productMinorEntryLog q h P+1)

theorem productMinorEntryBound_le_exp (q h : ℕ) {C P : ℝ}
    (hC : 0 ≤ C) (hCP : C ≤ Real.exp P) :
    productMinorEntryBound q h C 1 ≤ Real.exp (productMinorEntryLog q h P) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq : (q : ℝ)+1 ≤ Real.exp q := Real.add_one_le_exp _
  have hp : ((q : ℝ)+1)^(h-1) ≤ ((q : ℝ)+1)^h :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]) (Nat.sub_le _ _)
  unfold productMinorEntryBound
  rw [mul_one]
  calc
    _ ≤ C*((2 : ℝ)^h*((q : ℝ)+1)^h) := by gcongr
    _ ≤ Real.exp P*((Real.exp 1)^h*(Real.exp q)^h) := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [productMinorEntryLog, mul_one]
      ring

theorem productMinorPartialBound_le_exp (q h : ℕ) {C P : ℝ}
    (_hC : 0 ≤ C) (hCP : C ≤ Real.exp P) :
    productMinorPartialBound q h C 1 ≤ Real.exp (productMinorPartialLog q h P) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq : (q : ℝ)+1 ≤ Real.exp q := Real.add_one_le_exp _
  have hh : (h : ℝ) ≤ Real.exp h := by linarith [Real.add_one_le_exp (h : ℝ)]
  unfold productMinorPartialBound
  rw [mul_one]
  calc
    _ ≤ Real.exp P*((Real.exp 1)^h*(Real.exp h*(Real.exp q)^h)) := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [productMinorPartialLog, mul_one]
      ring

theorem productMinorInverseBound_le_exp (j q h : ℕ) {C κ P E : ℝ}
    (hC : 0 ≤ C) (hκ : 0 < κ) (hCP : C ≤ Real.exp P) (hκE : κ⁻¹ ≤ Real.exp E) :
    productMinorInverseBound j q h C 1 κ ≤ Real.exp (productMinorInverseLog j q h P E) := by
  have hj : (j : ℝ) ≤ Real.exp j := by linarith [Real.add_one_le_exp (j : ℝ)]
  have hf := factorial_le_exp_sq j
  have he := productMinorEntryBound_le_exp q h hC hCP
  have he0 := productMinorEntryBound_nonneg q h hC zero_le_one
  unfold productMinorInverseBound
  rw [div_eq_mul_inv]
  calc
    _ ≤ Real.exp j*(Real.exp ((j : ℝ)^2)*(Real.exp (productMinorEntryLog q h P))^(j-1)*Real.exp E) := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold productMinorInverseLog
      ring

theorem productMinorDerivativeBound_le_exp (n j q h : ℕ) {C P : ℝ}
    (hC : 0 ≤ C) (hCP : C ≤ Real.exp P) :
    productMinorDerivativeBound n j q h C 1 ≤ Real.exp (productMinorDerivativeLog n j q h P) := by
  have hn : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  have hj : (j : ℝ) ≤ Real.exp j := by linarith [Real.add_one_le_exp (j : ℝ)]
  have hb := productMinorPartialBound_le_exp q h hC hCP
  have hb0 := productMinorPartialBound_nonneg q h hC zero_le_one
  calc
    _ ≤ Real.exp n*(Real.exp j*Real.exp (productMinorPartialLog q h P)) := by
      unfold productMinorDerivativeBound
      gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; unfold productMinorDerivativeLog; ring

theorem productMinorDeterminantDerivativeBound_le_exp (n j q h : ℕ) {C P : ℝ}
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hCP : C ≤ Real.exp P) :
    productMinorDeterminantDerivativeBound n j q h C 1 ≤ Real.exp (productMinorDeterminantLog n j q h P) := by
  have hn : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  have hj : (j : ℝ) ≤ Real.exp j := by linarith [Real.add_one_le_exp (j : ℝ)]
  have hf := factorial_le_exp_sq j
  have hb := productMinorPartialBound_le_exp q h hC hCP
  have hb0 := productMinorPartialBound_nonneg q h hC zero_le_one
  have he := one_add_le_exp_succ (show 0 ≤ productMinorEntryLog q h P by unfold productMinorEntryLog; positivity)
    (productMinorEntryBound_le_exp q h hC hCP)
  have he0 := productMinorEntryBound_nonneg q h hC zero_le_one
  calc
    _ ≤ Real.exp n*(Real.exp ((j : ℝ)^2)*(Real.exp j*Real.exp (productMinorPartialLog q h P)*
        (Real.exp (productMinorEntryLog q h P+1))^j)) := by
      unfold productMinorDeterminantDerivativeBound
      gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold productMinorDeterminantLog
      ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

variable {D α : Type*} [Fintype D] [Fintype α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]

noncomputable def jointBooleanInverseBudget (h : D → ℕ) (C κ : D → ℝ) : ℝ≥0 :=
  ∑ d, Real.toNNReal (productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
    (h d) (C d) 1 (κ d))

noncomputable def jointBooleanDerivativeBudget (h : D → ℕ) (C : D → ℝ) : ℝ≥0 :=
  ∑ d, Real.toNNReal (productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
    (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1)

omit [∀ d, Fintype (B d)] in
theorem jointBooleanInverseBudget_le (h : D → ℕ) (C κ : D → ℝ) (d : D) :
    productMinorInverseBound (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 (κ d) ≤
      jointBooleanInverseBudget (O := O) (α := α) h C κ := by
  classical
  apply (Real.le_coe_toNNReal _).trans
  exact_mod_cast (Finset.single_le_sum (f := fun e => Real.toNNReal
    (productMinorInverseBound (Fintype.card (O e)) (Fintype.card α) (h e) (C e) 1 (κ e)))
      (fun _ _ => zero_le) (Finset.mem_univ d))

theorem jointBooleanDerivativeBudget_le (h : D → ℕ) (C : D → ℝ) (d : D) :
    productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
      (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤
        jointBooleanDerivativeBudget (B := B) (O := O) (α := α) h C := by
  classical
  apply (Real.le_coe_toNNReal _).trans
  exact_mod_cast (Finset.single_le_sum (f := fun e => Real.toNNReal
    (productMinorDerivativeBound (Fintype.card (BlockParameter (B e) (Fin (h e)) α))
      (Fintype.card (O e)) (Fintype.card α) (h e) (C e) 1))
        (fun _ _ => zero_le) (Finset.mem_univ d))

end Erdos3

end

section

namespace Erdos3

def cubeMinorConstantLog (j q h N d : ℕ) : ℝ :=
  (j : ℝ)*h*((q : ℝ)+1)^2+3*N+(d+1 : ℝ)+d*(8+(d+1 : ℝ))

def cubeMinorScaleLog (j N d : ℕ) (P : ℝ) : ℝ := (N : ℝ)*d+j*P

def cubeMinorThresholdLog (m j q h N d : ℕ) (P E : ℝ) : ℝ :=
  cubeMinorScaleLog j N d P+2+(N*d : ℕ)*(cubeMinorConstantLog j q h N d+m+E+2)

theorem cubeMinorProbabilityConstant_le_exp (O α : Type*) [Fintype O] [Fintype α] [DecidableEq α]
    (h N d : ℕ) (hN : 0 < N) (hd : 0 < d) :
    cubeMinorProbabilityConstant O α h N d ≤
      Real.exp (cubeMinorConstantLog (Fintype.card O) (Fintype.card α) h N d) := by
  have hden := scalarCubeDomainDensity_le_exp α
  have hden0 := (scalarCubeDomainDensity_pos α).le
  have hc := multivariateSublevelConstant_le_exp N d hd
  have hc0 := (multivariateSublevelConstant_pos hN d).le
  unfold cubeMinorProbabilityConstant
  calc
    _ ≤ (Real.exp (((Fintype.card α : ℝ)+1)^2))^Fintype.card (O × Fin h)*
        Real.exp (3*(N : ℝ)+(d+1 : ℝ)+d*(8+(d+1 : ℝ))) := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, cubeMinorConstantLog]
      ring

theorem cubeMinorProbabilityScale_le_exp (O : Type*) [Fintype O] (N d : ℕ)
    {c₀ P : ℝ} (hc₀ : 0 < c₀) (hcP : c₀⁻¹ ≤ Real.exp P) :
    cubeMinorProbabilityScale O N d c₀ ≤ Real.exp (cubeMinorScaleLog (Fintype.card O) N d P) := by
  have hd : (d : ℝ)+1 ≤ Real.exp d := Real.add_one_le_exp _
  unfold cubeMinorProbabilityScale
  rw [div_eq_mul_inv, ← inv_pow]
  calc
    _ ≤ (Real.exp d)^N*(Real.exp P)^Fintype.card O := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; rfl

theorem cubeMinorThreshold_inverse_le_exp (J O α : Type*)
    [Fintype J] [Fintype O] [Fintype α] [DecidableEq α]
    (h N d : ℕ) (hN : 0 < N) (hd : 0 < d) {c₀ η P E : ℝ}
    (hc₀ : 0 < c₀) (hη : 0 < η) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hcP : c₀⁻¹ ≤ Real.exp P) (hηE : η⁻¹ ≤ Real.exp E) :
    (cubeMinorThreshold J O α h N d c₀ η)⁻¹ ≤
      Real.exp (cubeMinorThresholdLog (Fintype.card J) (Fintype.card O) (Fintype.card α) h N d P E) := by
  exact polynomialSublevelThreshold_inverse_le_exp (N*d) (Fintype.card J)
    (cubeMinorProbabilityConstant_pos O α h hN d).le (cubeMinorProbabilityScale_pos O N d hc₀).le hη
    (by unfold cubeMinorConstantLog; positivity) (by unfold cubeMinorScaleLog; positivity) hE
    (cubeMinorProbabilityConstant_le_exp O α h N d hN hd)
    (cubeMinorProbabilityScale_le_exp O N d hc₀ hcP) hηE

theorem canonicalCubeMinorThreshold_inverse_le_exp (J O α : Type*)
    [Fintype J] [Fintype O] [Nonempty O] [Fintype α] [DecidableEq α]
    (h : ℕ) (hh : 0 < h) {c₀ η P E : ℝ}
    (hc₀ : 0 < c₀) (hη : 0 < η) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hcP : c₀⁻¹ ≤ Real.exp P) (hηE : η⁻¹ ≤ Real.exp E) :
    (canonicalCubeMinorThreshold J O α h c₀ η)⁻¹ ≤
      Real.exp (cubeMinorThresholdLog (Fintype.card J) (Fintype.card O) (Fintype.card α) h
        (cubeMinorVariableCount O α h) (cubeMinorDegree O h) P E) :=
  cubeMinorThreshold_inverse_le_exp J O α h (cubeMinorVariableCount O α h) (cubeMinorDegree O h)
    (boolean_minor_parameter_count_pos O α hh)
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hc₀ hη hP hE hcP hηE

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

def canonicalBooleanMinorLog (O α : Type*) [Fintype O] [Fintype α]
    (h : ℕ) (P E : ℝ) : ℝ :=
  cubeMinorThresholdLog 1 (Fintype.card O) (Fintype.card α) h
    (cubeMinorVariableCount O α h) (cubeMinorDegree O h) P E

noncomputable def jointBooleanInverseLog {D α : Type*} [Fintype D] [Fintype α]
    {O : D → Type*} [∀ d, Fintype (O d)] (h : D → ℕ) (P E : ℝ) : ℝ :=
  Fintype.card D+∑ d, productMinorInverseLog (Fintype.card (O d)) (Fintype.card α) (h d) P
    (canonicalBooleanMinorLog (O d) α (h d) P E)

noncomputable def jointBooleanDerivativeLog {D α : Type*} [Fintype D] [Fintype α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] (h : D → ℕ) (P : ℝ) : ℝ :=
  Fintype.card D+∑ d, productMinorDerivativeLog (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
    (Fintype.card (O d)) (Fintype.card α) (h d) P

def booleanAxisWeightLog (B O α : Type*) [Fintype B] [Fintype O] [Fintype α]
    (h : ℕ) (P E : ℝ) : ℝ :=
  (scalarCubeDerivativeLog (Fintype.card α) P+2*Fintype.card (B × Fin h)+E+1)+
  (Fintype.card (BlockParameter B (Fin h) α)+P+canonicalBooleanMinorLog O α h P E+
    productMinorDeterminantLog (Fintype.card (BlockParameter B (Fin h) α))
      (Fintype.card O) (Fintype.card α) h P)+1

noncomputable def jointBooleanWeightLog {D α : Type*} [Fintype D] [Fintype α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] (h : D → ℕ) (P E : ℝ) : ℝ :=
  Fintype.card D+∑ d, booleanAxisWeightLog (B d) (O d) α (h d) P E

theorem canonicalBooleanMinorLog_nonneg (O α : Type*) [Fintype O] [Fintype α]
    (h : ℕ) {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 ≤ canonicalBooleanMinorLog O α h P E := by
  unfold canonicalBooleanMinorLog cubeMinorThresholdLog cubeMinorScaleLog cubeMinorConstantLog
  positivity

theorem jointBooleanInverseLog_nonneg {D α : Type*} [Fintype D] [Fintype α]
    {O : D → Type*} [∀ d, Fintype (O d)] (h : D → ℕ) {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 ≤ jointBooleanInverseLog (O := O) (α := α) h P E := by
  apply add_nonneg (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro d _
  have hk := canonicalBooleanMinorLog_nonneg (O d) α (h d) hP hE
  unfold productMinorInverseLog productMinorEntryLog
  positivity

theorem jointBooleanDerivativeLog_nonneg {D α : Type*} [Fintype D] [Fintype α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ jointBooleanDerivativeLog (B := B) (O := O) (α := α) h P := by
  apply add_nonneg (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro d _
  unfold productMinorDerivativeLog productMinorPartialLog
  positivity

theorem jointBooleanInverseBudget_canonical_le_exp {D α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    {O : D → Type*} [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (c₀ C η : D → ℝ)
    (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d) (hη : ∀ d, 0 < η d)
    {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hcP : ∀ d, (c₀ d)⁻¹ ≤ Real.exp P) (hCP : ∀ d, C d ≤ Real.exp P)
    (hηE : ∀ d, (η d)⁻¹ ≤ Real.exp E) :
    (jointBooleanInverseBudget (O := O) (α := α) h C
      (fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d)) : ℝ) ≤
      Real.exp (jointBooleanInverseLog (O := O) (α := α) h P E) := by
  unfold jointBooleanInverseBudget jointBooleanInverseLog
  rw [NNReal.coe_sum]
  apply sum_le_exp_card_add_sum
  · intro d
    have hk := canonicalBooleanMinorLog_nonneg (O d) α (h d) hP hE
    unfold productMinorInverseLog productMinorEntryLog
    positivity
  · intro d
    apply coe_toNNReal_le_exp
    exact productMinorInverseBound_le_exp _ _ _ (hC d)
      (canonicalCubeMinorThreshold_pos Unit (O d) α (hh d) (hc₀ d) (hη d)) (hCP d)
      (canonicalCubeMinorThreshold_inverse_le_exp Unit (O d) α (h d) (hh d)
        (hc₀ d) (hη d) hP hE (hcP d) (hηE d))

theorem jointBooleanDerivativeBudget_le_exp {D α : Type*} [Fintype D] [Fintype α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) (C : D → ℝ) (hC : ∀ d, 0 ≤ C d) {P : ℝ} (hP : 0 ≤ P)
    (hCP : ∀ d, C d ≤ Real.exp P) :
    (jointBooleanDerivativeBudget (B := B) (O := O) (α := α) h C : ℝ) ≤
      Real.exp (jointBooleanDerivativeLog (B := B) (O := O) (α := α) h P) := by
  unfold jointBooleanDerivativeBudget jointBooleanDerivativeLog
  rw [NNReal.coe_sum]
  apply sum_le_exp_card_add_sum
  · intro d
    unfold productMinorDerivativeLog productMinorPartialLog
    positivity
  · intro d
    exact coe_toNNReal_le_exp (productMinorDerivativeBound_le_exp _ _ _ _ (hC d) (hCP d))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.RegularizedSigmaDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem retainedDensity_mappedTest {T Ω X : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure T) (ν : Measure Ω) (ξ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SFinite ξ]
    (U : T × Ω → X) (hU : Measurable U) (D : T → X → ℝ)
    (hD : Measurable (Function.uncurry D))
    (hprob : ∀ t, (∀ x, 0 ≤ D t x) ∧ Integrable (D t) ξ ∧ (∫ x, D t x ∂ξ) = 1)
    (hlaw : ∀ t, ν.map (fun a => U (t, a)) = realDensityMeasure ξ (D t))
    (φ : T × X → ℝ) (hφ : Measurable φ) {C : ℝ} (hbound : ∀ p, ‖φ p‖ ≤ C) :
    mappedTest (μ.prod ν) (fun p => (p.1, U p)) φ =
      ∫ p, D p.1 p.2*φ p ∂μ.prod ξ := by
  have hi : Integrable (fun p => φ (p.1, U p)) (μ.prod ν) :=
    (integrable_const C).mono' (hφ.comp (measurable_fst.prodMk hU)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hbound (p.1, U p)))
  have hDint := densityMixture_joint_integrable μ ξ D hD (Filter.Eventually.of_forall hprob)
  have hright : Integrable (fun p => D p.1 p.2*φ p) (μ.prod ξ) :=
    hDint.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  change (∫ p, φ (p.1, U p) ∂μ.prod ν) = _
  rw [integral_prod _ hi, integral_prod _ hright]
  apply integral_congr_ae
  filter_upwards [] with t
  exact mappedTest_eq_density ν ξ (fun a => U (t, a))
    (hU.comp (measurable_const.prodMk measurable_id)) (D t)
    (hD.comp (measurable_const.prodMk measurable_id)) (hprob t).1 (hlaw t)
    (fun x => φ (t, x)) (hφ.comp (measurable_const.prodMk measurable_id))

theorem retainedDensity_image_law {T Ω X : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure T) (ν : Measure Ω) (ξ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SFinite ξ]
    (U : T × Ω → X) (hU : Measurable U) (D : T → X → ℝ)
    (hD : Measurable (Function.uncurry D))
    (hprob : ∀ t, (∀ x, 0 ≤ D t x) ∧ Integrable (D t) ξ ∧ (∫ x, D t x ∂ξ) = 1)
    (hlaw : ∀ t, ν.map (fun a => U (t, a)) = realDensityMeasure ξ (D t)) :
    (μ.prod ν).map (fun p => (p.1, U p)) =
      realDensityMeasure (μ.prod ξ) (Function.uncurry D) := by
  have hi := densityMixture_joint_integrable μ ξ D hD (Filter.Eventually.of_forall hprob)
  have hnonneg : ∀ p, 0 ≤ Function.uncurry D p := fun p => (hprob p.1).1 p.2
  have hmap := measurable_fst.prodMk hU
  let : IsProbabilityMeasure ((μ.prod ν).map (fun p => (p.1, U p))) :=
    inferInstance
  let : IsFiniteMeasure (realDensityMeasure (μ.prod ξ) (Function.uncurry D)) :=
    realDensityMeasure_finite _ _ hi hnonneg
  ext s hs
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hb : ∀ p, ‖s.indicator (fun _ => (1 : ℝ)) p‖ ≤ 1 := by
    intro p
    by_cases hp : p ∈ s <;> simp [hp]
  have ht := retainedDensity_mappedTest μ ν ξ U hU D hD hprob hlaw
    (s.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hs) hb
  have himage : mappedTest (μ.prod ν) (fun p => (p.1, U p)) (s.indicator (fun _ => (1 : ℝ))) =
      ∫ p, s.indicator (fun _ => (1 : ℝ)) p ∂(μ.prod ν).map (fun p => (p.1, U p)) :=
    (integral_map hmap.aemeasurable (measurable_const.indicator hs).aestronglyMeasurable).symm
  rw [himage] at ht
  have hd := realDensityMeasure_integral (μ.prod ξ) (Function.uncurry D) hD hnonneg
    (s.indicator (fun _ => (1 : ℝ)))
  have heq := ht.trans hd.symm
  simpa only [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one] using heq

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem retained_density_l1_comparison {W Ω X : Type*}
    [MeasurableSpace W] [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure W) (ν : Measure Ω) (ξ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SFinite ξ]
    (U V : W × Ω → X) (hU : Measurable U) (hV : Measurable V)
    (f g : W → X → ℝ) (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (hf : ∀ w, (∀ x, 0 ≤ f w x) ∧ Integrable (f w) ξ ∧ (∫ x, f w x ∂ξ) = 1)
    (hg : ∀ w, (∀ x, 0 ≤ g w x) ∧ Integrable (g w) ξ ∧ (∫ x, g w x ∂ξ) = 1)
    (hUf : ∀ w, ν.map (fun a => U (w, a)) = realDensityMeasure ξ (f w))
    (hVg : ∀ w, ν.map (fun a => V (w, a)) = realDensityMeasure ξ (g w))
    {ε : ℝ} (he : ∀ φ : W × X → ℝ, Measurable φ → (∀ p, ‖φ p‖ ≤ 1) →
      |mappedTest (μ.prod ν) (fun p => (p.1, U p)) φ-
        mappedTest (μ.prod ν) (fun p => (p.1, V p)) φ| ≤ ε) :
    (∫ p, |f p.1 p.2-g p.1 p.2| ∂μ.prod ξ) ≤ ε :=
  imageComparison_density_l1 (μ.prod ν) (μ.prod ξ) _ _
    (measurable_fst.prodMk hU) (measurable_fst.prodMk hV) _ _ hfm hgm
    (densityMixture_joint_integrable μ ξ f hfm (Filter.Eventually.of_forall hf))
    (densityMixture_joint_integrable μ ξ g hgm (Filter.Eventually.of_forall hg))
    (fun p => (hf p.1).1 p.2) (fun p => (hg p.1).1 p.2)
    (retainedDensity_image_law μ ν ξ U hU f hfm hf hUf)
    (retainedDensity_image_law μ ν ξ V hV g hgm hg hVg) he

theorem retained_density_grid_comparison {W Ω J : Type*}
    [MeasurableSpace W] [MeasurableSpace Ω] [Fintype J]
    (μ : Measure W) (ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U V : W × Ω → (J → ℝ)) (hU : Measurable U) (hV : Measurable V)
    (f g : W → (J → ℝ) → ℝ) (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (hf : ∀ w, (∀ x, 0 ≤ f w x) ∧ Integrable (f w) ∧ (∫ x, f w x) = 1)
    (hg : ∀ w, (∀ x, 0 ≤ g w x) ∧ Integrable (g w) ∧ (∫ x, g w x) = 1)
    (hUf : ∀ w, ν.map (fun a => U (w, a)) = realDensityMeasure volume (f w))
    (hVg : ∀ w, ν.map (fun a => V (w, a)) = realDensityMeasure volume (g w))
    {ε : ℝ} (he : ∀ φ : W × (J → ℝ) → ℝ, Measurable φ → (∀ p, ‖φ p‖ ≤ 1) →
      |mappedTest (μ.prod ν) (fun p => (p.1, U p)) φ-
        mappedTest (μ.prod ν) (fun p => (p.1, V p)) φ| ≤ ε)
    {Kf Kg : ℝ≥0} (hfLip : ∀ w, LipschitzWith Kf (f w)) (hgLip : ∀ w, LipschitzWith Kg (g w))
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) {R δ G : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, 1/S j ≤ δ)
    (hfs : ∀ w x, R < ‖x‖ → f w x = 0) (hgs : ∀ w x, R < ‖x‖ → g w x = 0)
    (s : Finset (J → ℤ)) (mask : W → (J → ℤ) → ℝ) (φ : W → (J → ℤ) → ℂ)
    (hG : 0 ≤ G) (hm : ∀ w k, k ∈ s → |mask w k| ≤ G) (hφ : ∀ w k, k ∈ s → ‖φ w k‖ ≤ 1) :
    ‖∫ w, gridDensityTest (f w) a S s (mask w) (φ w)-
      gridDensityTest (g w) a S s (mask w) (φ w) ∂μ‖ ≤
      G*(ε+(2*R+2)^Fintype.card J*((Kf : ℝ)+Kg)*δ) := by
  have hl1 := retained_density_l1_comparison μ ν volume U V hU hV f g hfm hgm hf hg hUf hVg he
  have hfi := densityMixture_joint_integrable μ volume f hfm (Filter.Eventually.of_forall hf)
  have hgi := densityMixture_joint_integrable μ volume g hgm (Filter.Eventually.of_forall hg)
  simpa only [probReal_univ, one_mul] using
    partial_gridDensityTest_error μ f g hfLip hgLip a S hS hR hδ hδ1 hmesh hfs hgs s mask φ hG hm hφ
      (hfi.sub hgi) hl1

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem affineProductProfile_measurable_center {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (c x : Ω → I → ℝ) (w : I → ℝ)
    (hc : ∀ i, Measurable (fun a => c a i)) (hx : ∀ i, Measurable (fun a => x a i)) :
    Measurable (fun a => affineProductProfile (c a) w (x a)) := by
  unfold affineProductProfile affineProbabilityProfile
  apply Finset.measurable_prod
  intro i _
  exact measurable_const.mul (smoothProbabilityProfile_contDiff.continuous.measurable.comp
    (((hx i).sub (hc i)).div_const (w i)))

def regularizedImageMap {Ω I : Type*} (δ : ℝ≥0) (U : Ω → I → ℝ)
    (p : Ω × (I → ℝ)) : I → ℝ := U p.1 + (δ : ℝ) • p.2

noncomputable def regularizedImageDensity {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (U : Ω → I → ℝ) (δ : ℝ≥0) : (I → ℝ) → ℝ :=
  densityMixture μ (fun a => affineProductProfile (U a) (fun _ => (δ : ℝ)))

theorem regularizedImageMap_measurable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (δ : ℝ≥0) (U : Ω → I → ℝ) (hU : Measurable U) : Measurable (regularizedImageMap δ U) :=
  (hU.comp measurable_fst).add (measurable_snd.const_smul (δ : ℝ))

theorem regularizedImageDensity_joint_measurable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (U : Ω → I → ℝ) (hU : Measurable U) (δ : ℝ≥0) :
    Measurable (fun p : Ω × (I → ℝ) => affineProductProfile (U p.1) (fun _ => (δ : ℝ)) p.2) :=
  affineProductProfile_measurable_center _ _ _
    (fun i => (measurable_pi_apply i).comp (hU.comp measurable_fst))
    (fun i => (measurable_pi_apply i).comp measurable_snd)

theorem regularizedImageDensity_measurable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [SFinite μ] (U : Ω → I → ℝ) (hU : Measurable U) (δ : ℝ≥0) :
    Measurable (regularizedImageDensity μ U δ) :=
  (regularizedImageDensity_joint_measurable U hU δ).stronglyMeasurable.integral_prod_left'.measurable

theorem regularizedImageDensity_probability {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → I → ℝ) (hU : Measurable U)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    (∀ x, 0 ≤ regularizedImageDensity μ U δ x) ∧ Integrable (regularizedImageDensity μ U δ) ∧
      (∫ x, regularizedImageDensity μ U δ x) = 1 := by
  apply densityMixture_probability_density μ volume _ (regularizedImageDensity_joint_measurable U hU δ)
  exact Filter.Eventually.of_forall (fun a =>
    ⟨affineProductProfile_nonneg (U a) _ (fun _ => hδ),
      affineProductProfile_integrable (U a) _ (fun _ => hδ),
      affineProductProfile_integral (U a) _ (fun _ => hδ)⟩)

theorem regularizedImageDensity_bounds {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → I → ℝ) (hU : Measurable U)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    (∀ x, regularizedImageDensity μ U δ x ∈ Set.Icc (0 : ℝ) (δ⁻¹ ^ Fintype.card I : ℝ≥0)) ∧
      LipschitzWith (affineProductProfileLip I δ) (regularizedImageDensity μ U δ) := by
  apply densityMixture_uniform_bound μ _ (δ⁻¹ ^ Fintype.card I) (affineProductProfileLip I δ)
  · intro x
    exact ((regularizedImageDensity_joint_measurable U hU δ).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro a
    refine ⟨?_, affineProductProfile_lipschitz (U a) (fun _ => (δ : ℝ)) hδ (fun _ => le_rfl)⟩
    intro x
    have hn := affineProductProfile_nonneg (U a) (fun _ => (δ : ℝ)) (fun _ => hδ) x
    have hc := affineProductProfile_cap (U a) (fun _ => (δ : ℝ)) hδ (fun _ => le_rfl) x
    rw [Real.norm_of_nonneg hn] at hc
    exact ⟨hn, hc⟩

theorem regularizedImageDensity_image_law {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → I → ℝ) (hU : Measurable U)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    (μ.prod (unitCoefficientSource I)).map (regularizedImageMap δ U) =
      realDensityMeasure volume (regularizedImageDensity μ U δ) := by
  apply densityMixture_image_law μ (unitCoefficientSource I) volume _
    (regularizedImageMap_measurable δ U hU)
    (fun a => affineProductProfile (U a) (fun _ => (δ : ℝ)))
    (regularizedImageDensity_joint_measurable U hU δ)
  · intro a
    exact ⟨affineProductProfile_nonneg (U a) _ (fun _ => hδ),
      affineProductProfile_integrable (U a) _ (fun _ => hδ),
      affineProductProfile_integral (U a) _ (fun _ => hδ)⟩
  · intro a
    exact unitCoefficientSource_affine_law (U a) (fun _ => (δ : ℝ)) (fun _ => hδ)

theorem regularizedImageDensity_support {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (U : Ω → I → ℝ) (δ : ℝ≥0) (hδ : 0 < δ)
    {R : ℝ} (hR : 0 ≤ R) (hU : ∀ᵐ a ∂μ, ‖U a‖ ≤ R) :
    ∀ x, R+δ < ‖x‖ → regularizedImageDensity μ U δ x = 0 := by
  intro x hx
  apply integral_eq_zero_of_ae
  filter_upwards [hU] with a ha
  apply affineProductProfile_zero_outside (U a) (fun _ => (δ : ℝ)) (fun _ => hδ)
    (add_nonneg hR δ.coe_nonneg) _ x hx
  intro i
  exact add_le_add ((Real.norm_eq_abs (U a i)).symm.trans_le ((norm_le_pi_norm (U a) i).trans ha)) le_rfl

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem conditionalRegularizedDensity_measurable {W X I : Type*}
    [MeasurableSpace W] [MeasurableSpace X] [Fintype I]
    (ν : Measure X) [SFinite ν] (U : W × X → I → ℝ) (hU : Measurable U) (δ : ℝ≥0) :
    Measurable (fun p : W × (I → ℝ) => regularizedImageDensity ν (fun x => U (p.1, x)) δ p.2) := by
  have hm := affineProductProfile_measurable_center
    (fun p : (W × (I → ℝ)) × X => U (p.1.1, p.2)) (fun p => p.1.2) (fun _ => (δ : ℝ))
    (fun i => (measurable_pi_apply i).comp (hU.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
    (fun i => (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem conditionalRegularizedDensity_image_law {W X I : Type*}
    [MeasurableSpace W] [MeasurableSpace X] [Fintype I]
    (μ : Measure W) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U : W × X → I → ℝ) (hU : Measurable U) (δ : ℝ≥0) (hδ : 0 < δ) :
    (μ.prod (ν.prod (unitCoefficientSource I))).map
      (fun p => (p.1, U (p.1, p.2.1)+(δ : ℝ) • p.2.2)) =
      realDensityMeasure (μ.prod volume)
        (fun p => regularizedImageDensity ν (fun x => U (p.1, x)) δ p.2) := by
  have hmap : Measurable (fun p : W × (X × (I → ℝ)) => U (p.1, p.2.1)+(δ : ℝ) • p.2.2) :=
    (hU.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
      ((measurable_snd.comp measurable_snd).const_smul (δ : ℝ))
  apply retainedDensity_image_law μ (ν.prod (unitCoefficientSource I)) volume _ hmap
    (fun w => regularizedImageDensity ν (fun x => U (w, x)) δ)
    (conditionalRegularizedDensity_measurable ν U hU δ)
  · intro w
    exact regularizedImageDensity_probability ν _ (hU.comp (measurable_const.prodMk measurable_id)) δ hδ
  · intro w
    exact regularizedImageDensity_image_law ν _ (hU.comp (measurable_const.prodMk measurable_id)) δ hδ

theorem conditionalRegularizedDensity_test_error {W X I : Type*}
    [MeasurableSpace W] [MeasurableSpace X] [Fintype I]
    (μ : Measure W) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U : W × X → I → ℝ) (hU : Measurable U) (δ : ℝ≥0) (hδ : 0 < δ) {ε : ℝ}
    (herr : ∀ᵐ w ∂μ, ∀ f : (I → ℝ) → ℝ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
      |(∫ y, regularizedImageDensity ν (fun x => U (w, x)) δ y*f y)-
        mappedTest ν (fun x => U (w, x)) f| ≤ ε)
    (φ : W × (I → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ p, ‖φ p‖ ≤ 1) :
    |(∫ p, regularizedImageDensity ν (fun x => U (p.1, x)) δ p.2*φ p ∂μ.prod volume) -
      ∫ p, φ (p.1, U p) ∂μ.prod ν| ≤ ε := by
  have hD := conditionalRegularizedDensity_measurable ν U hU δ
  have hp (w) := regularizedImageDensity_probability ν (fun x => U (w, x))
    (hU.comp (measurable_const.prodMk measurable_id)) δ hδ
  have hj := densityMixture_joint_integrable μ volume
    (fun w => regularizedImageDensity ν (fun x => U (w, x)) δ) hD (Filter.Eventually.of_forall hp)
  have hd : Integrable (fun p : W × (I → ℝ) =>
      regularizedImageDensity ν (fun x => U (p.1, x)) δ p.2*φ p) (μ.prod volume) :=
    hj.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hi := mappedTest_integrable (μ.prod ν) (fun p => (p.1, U p))
    (measurable_fst.prodMk hU) φ hφ hbound
  rw [integral_prod _ hd, integral_prod _ hi,
    ← integral_sub hd.integral_prod_left hi.integral_prod_left]
  have hb : ∀ᵐ w ∂μ, ‖(∫ y, regularizedImageDensity ν (fun x => U (w, x)) δ y*φ (w, y))-
      ∫ x, φ (w, U (w, x)) ∂ν‖ ≤ ε := by
    filter_upwards [herr] with w hw
    exact hw (fun y => φ (w, y)) (hφ.comp (measurable_const.prodMk measurable_id)) (fun y => hbound (w, y))
  have he := norm_integral_le_of_norm_le (integrable_const ε (μ := μ)) hb
  simpa only [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] using he

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped NNReal

theorem conditionalRegularizedDensity_comparison {W X I : Type*}
    [MeasurableSpace W] [MeasurableSpace X] [Fintype I]
    (μ : Measure W) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U V : W × X → I → ℝ) (hU : Measurable U) (hV : Measurable V) (δ : ℝ≥0) (hδ : 0 < δ) {ε : ℝ}
    (herr : ∀ᵐ w ∂μ, ∀ f : (I → ℝ) → ℝ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
      |(∫ y, regularizedImageDensity ν (fun x => U (w, x)) δ y*f y)-
        mappedTest ν (fun x => V (w, x)) f| ≤ ε)
    (φ : W × (I → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ p, ‖φ p‖ ≤ 1) :
    |(∫ p, regularizedImageDensity ν (fun x => U (p.1, x)) δ p.2*φ p ∂μ.prod volume) -
      ∫ p, φ (p.1, V p) ∂μ.prod ν| ≤ ε := by
  have hD := conditionalRegularizedDensity_measurable ν U hU δ
  have hp (w) := regularizedImageDensity_probability ν (fun x => U (w, x))
    (hU.comp (measurable_const.prodMk measurable_id)) δ hδ
  have hj := densityMixture_joint_integrable μ volume
    (fun w => regularizedImageDensity ν (fun x => U (w, x)) δ) hD (Filter.Eventually.of_forall hp)
  have hd : Integrable (fun p : W × (I → ℝ) =>
      regularizedImageDensity ν (fun x => U (p.1, x)) δ p.2*φ p) (μ.prod volume) :=
    hj.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hi := mappedTest_integrable (μ.prod ν) (fun p => (p.1, V p))
    (measurable_fst.prodMk hV) φ hφ hbound
  rw [integral_prod _ hd, integral_prod _ hi,
    ← integral_sub hd.integral_prod_left hi.integral_prod_left]
  have hb : ∀ᵐ w ∂μ, ‖(∫ y, regularizedImageDensity ν (fun x => U (w, x)) δ y*φ (w, y))-
      ∫ x, φ (w, V (w, x)) ∂ν‖ ≤ ε := by
    filter_upwards [herr] with w hw
    exact hw (fun y => φ (w, y)) (hφ.comp (measurable_const.prodMk measurable_id)) (fun y => hbound (w, y))
  have he := norm_integral_le_of_norm_le (integrable_const ε (μ := μ)) hb
  simpa only [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] using he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

theorem unitCoefficientSource_sigma {D : Type*} [Fintype D]
    (I : D → Type*) [∀ d, Fintype (I d)] :
    unitCoefficientSource (Σ d, I d) = sigmaAxisMeasure (fun d => unitCoefficientSource (I d)) := by
  let : IsProbabilityMeasure (realDensityMeasure volume smoothProbabilityProfile) :=
    realDensityMeasure_probability volume _
      (smoothProbabilityProfile_contDiff.continuous.integrable_of_hasCompactSupport
        smoothProbabilityProfile_compact)
      (fun r => (smoothProbabilityProfile_range r).1) smoothProbabilityProfile_integral
  unfold sigmaAxisMeasure
  simp only [unitCoefficientSource_pi]
  exact (sigmaProductMeasure_flatten
    (fun _ : Σ d, I d => realDensityMeasure volume smoothProbabilityProfile)).symm

theorem regularizedImageDensity_sigma {D : Type*} [Fintype D]
    {I O : D → Type*} [∀ d, Fintype (I d)] [∀ d, Fintype (O d)]
    (μ : ∀ d, Measure (I d → ℝ)) [∀ d, IsProbabilityMeasure (μ d)]
    (U : ∀ d, (I d → ℝ) → (O d → ℝ)) (δ : ℝ≥0) (v : (Σ d, O d) → ℝ) :
    regularizedImageDensity (sigmaAxisMeasure μ) (sigmaAxisSampler U) δ v =
      ∏ d, regularizedImageDensity (μ d) (U d) δ (fun o => v ⟨d, o⟩) := by
  unfold regularizedImageDensity densityMixture
  rw [sigmaAxisMeasure_integral]
  have he (x : ∀ d, I d → ℝ) :
      affineProductProfile (sigmaAxisSampler U ((sigmaAxisCoordinates I).symm x))
        (fun _ => (δ : ℝ)) v =
      ∏ d, affineProductProfile (U d (x d)) (fun _ => (δ : ℝ)) (fun o => v ⟨d, o⟩) := by
    simp only [affineProductProfile, Fintype.prod_sigma]
    rfl
  simp_rw [he]
  exact integral_fintype_prod_eq_prod (μ := μ)
    (fun d x => affineProductProfile (U d x) (fun _ => (δ : ℝ)) (fun o => v ⟨d, o⟩))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.JointBooleanRegularization
noncomputable section
namespace OAI

section

namespace Erdos3

variable {D : Type*} [Fintype D] {I O : D → Type*}
  [∀ d, Fintype (I d)] [∀ d, Fintype (O d)]

noncomputable def sigmaAxisOperatorMap :
    (∀ d, (I d → ℝ) →L[ℝ] (O d → ℝ)) →L[ℝ]
      (((Σ d, I d) → ℝ) →L[ℝ] ((Σ d, O d) → ℝ)) :=
  ({ toFun := sigmaAxisOperator
     map_add' := by
       intro A B
       ext x s
       simp only [sigmaAxisOperator_apply, Pi.add_apply, add_apply]
     map_smul' := by
       intro t A
       ext x s
       simp only [sigmaAxisOperator_apply, Pi.smul_apply, smul_apply, RingHom.id_apply] } :
    (∀ d, (I d → ℝ) →L[ℝ] (O d → ℝ)) →ₗ[ℝ]
      (((Σ d, I d) → ℝ) →L[ℝ] ((Σ d, O d) → ℝ))).mkContinuous 1 (fun A => by
        rw [one_mul]
        exact sigmaAxisOperator_norm_le A (norm_nonneg A) (norm_le_pi_norm A))

theorem sigmaAxisOperatorMap_apply (A : ∀ d, (I d → ℝ) →L[ℝ] (O d → ℝ)) :
    sigmaAxisOperatorMap A = sigmaAxisOperator A := rfl

theorem sigmaAxisOperatorMap_norm_le_one :
    ‖sigmaAxisOperatorMap (I := I) (O := O)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  exact sigmaAxisOperator_norm_le A (norm_nonneg A) (norm_le_pi_norm A)

theorem sigmaAxisFamily_fderiv_norm_le {E : D → Type*}
    [∀ d, NormedAddCommGroup (E d)] [∀ d, NormedSpace ℝ (E d)]
    (f : ∀ d, (I d → ℝ) → E d) (x : (Σ d, I d) → ℝ)
    (hf : ∀ d, DifferentiableAt ℝ (f d) (sigmaAxisProjection I d x))
    {H : ℝ} (hH : 0 ≤ H)
    (hbound : ∀ d, ‖fderiv ℝ (f d) (sigmaAxisProjection I d x)‖ ≤ H) :
    ‖fderiv ℝ (fun y d => f d (sigmaAxisProjection I d y)) x‖ ≤ H := by
  have hd := hasFDerivAt_pi.mpr (fun d =>
    (hf d).hasFDerivAt.comp x (sigmaAxisProjection I d).hasFDerivAt)
  simp only [Function.comp_def] at hd
  rw [hd.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ hH
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hH (norm_nonneg v))).mpr
  intro d
  change ‖fderiv ℝ (f d) (sigmaAxisProjection I d x) (sigmaAxisProjection I d v)‖ ≤ H * ‖v‖
  exact ((fderiv ℝ (f d) (sigmaAxisProjection I d x)).le_opNorm _).trans
    (mul_le_mul (hbound d) (sigmaAxisProjection_norm_apply_le I d v) (norm_nonneg _) hH)

theorem sigmaAxisOperatorFamily_fderiv_norm_le
    (A : ∀ d, (I d → ℝ) → ((O d → ℝ) →L[ℝ] (O d → ℝ))) (x : (Σ d, I d) → ℝ)
    (hA : ∀ d, DifferentiableAt ℝ (A d) (sigmaAxisProjection I d x))
    {H : ℝ} (hH : 0 ≤ H)
    (hbound : ∀ d, ‖fderiv ℝ (A d) (sigmaAxisProjection I d x)‖ ≤ H) :
    ‖fderiv ℝ (fun y => sigmaAxisOperator (fun d => A d (sigmaAxisProjection I d y))) x‖ ≤ H := by
  let F := fun y d => A d (sigmaAxisProjection I d y)
  let L : (∀ d, (O d → ℝ) →L[ℝ] (O d → ℝ)) →L[ℝ]
      (((Σ d, O d) → ℝ) →L[ℝ] ((Σ d, O d) → ℝ)) := sigmaAxisOperatorMap
  have hF : DifferentiableAt ℝ F x := differentiableAt_pi.mpr (fun d =>
    (hA d).comp x (sigmaAxisProjection I d).differentiableAt)
  have he : (fun y => sigmaAxisOperator (fun d => A d (sigmaAxisProjection I d y))) =
      L ∘ F := rfl
  rw [he, fderiv_comp x L.differentiableAt hF, L.fderiv]
  have hL : ‖L‖ ≤ 1 := sigmaAxisOperatorMap_norm_le_one
  have hfbound : ‖fderiv ℝ F x‖ ≤ H := sigmaAxisFamily_fderiv_norm_le A x hA hH hbound
  have hnF : 0 ≤ ‖fderiv ℝ F x‖ := norm_nonneg (fderiv ℝ F x)
  calc
    _ ≤ ‖L‖ * ‖fderiv ℝ F x‖ := L.opNorm_comp_le _
    _ ≤ 1 * H := mul_le_mul hL hfbound hnF zero_le_one
    _ = H := one_mul H

theorem sigmaAxisSampler_selected_fderiv_norm_le
    (U : ∀ d, (I d → ℝ) → (O d → ℝ)) (hU : ∀ d, ContDiff ℝ 2 (U d))
    (J : ∀ d, (O d → ℝ) →L[ℝ] (I d → ℝ)) (x : (Σ d, I d) → ℝ)
    {H : ℝ} (hH : 0 ≤ H)
    (hbound : ∀ d, ‖fderiv ℝ (selectedDerivative (U d) (J d)) (sigmaAxisProjection I d x)‖ ≤ H) :
    ‖fderiv ℝ (selectedDerivative (sigmaAxisSampler U) (sigmaAxisOperator J)) x‖ ≤ H := by
  have he : selectedDerivative (sigmaAxisSampler U) (sigmaAxisOperator J) =
      fun y => sigmaAxisOperator (fun d => selectedDerivative (U d) (J d) (sigmaAxisProjection I d y)) := by
    funext y
    exact sigmaAxisSampler_selectedDerivative U J y (fun d => (hU d).differentiable (by norm_num) _)
  rw [he]
  apply sigmaAxisOperatorFamily_fderiv_norm_le _ x _ hH hbound
  intro d
  have hc : ContDiff ℝ 1 (selectedDerivative (U d) (J d)) :=
    ((hU d).fderiv_right (by norm_num)).clm_comp contDiff_const
  exact hc.differentiable one_ne_zero _

end Erdos3

end

section

namespace Erdos3

variable {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

theorem jointBoolean_selected_inverse_bound {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α)
    (hcard : ∀ d o, (sets d o).card ≤ h d) (x : JointBlockParameter B h α → ℝ)
    (C R κ : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hR : ∀ d, 0 ≤ R d) (hκ : ∀ d, 0 < κ d)
    (hc : ∀ d o, |c d (block d o)| ≤ C d) (hx : ∀ s, |x s| ≤ R s.1)
    (hdet : ∀ d, κ d ≤ |booleanMinorDeterminant (c d) (sets d) (block d) (v d) (sel d)
      (fun i => x ⟨d, i⟩)|)
    {K : ℝ} (hK : 0 ≤ K)
    (hcap : ∀ d, productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
      (h d) (C d) (R d) (κ d) ≤ K) :
    (selectedDerivative (jointBooleanSampler h c sets) (jointBooleanInjection block v sel) x).IsInvertible ∧
      ‖(selectedDerivative (jointBooleanSampler h c sets) (jointBooleanInjection block v sel) x).inverse‖ ≤ K := by
  have haxis (d : D) := boolean_selected_inverse_bound (c d) (sets d) (block d) (v d) (sel d)
    (hcard d) (fun i => x ⟨d, i⟩) (hC d) (hR d) (hc d) (fun i => hx ⟨d, i⟩) (hκ d) (hdet d)
  exact sigmaAxisSampler_inverse_bound _ _ x
    (fun d => (booleanSamplerMap_contDiff (c d) (sets d)).differentiable (by norm_num) _)
    (fun d => (haxis d).1) hK (fun d => (haxis d).2.trans (hcap d))

end Erdos3

end

section

namespace Erdos3

variable {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

theorem jointBoolean_selected_derivative_bound {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α)
    (hcard : ∀ d o, (sets d o).card ≤ h d) (x : JointBlockParameter B h α → ℝ)
    (C R : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hR : ∀ d, 1 ≤ R d)
    (hc : ∀ d o, |c d (block d o)| ≤ C d) (hx : ∀ s, |x s| ≤ R s.1)
    {H : ℝ} (hH : 0 ≤ H)
    (hcap : ∀ d, productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
      (Fintype.card (O d)) (Fintype.card α) (h d) (C d) (R d) ≤ H) :
    ‖fderiv ℝ (selectedDerivative (jointBooleanSampler h c sets) (jointBooleanInjection block v sel)) x‖ ≤ H := by
  apply sigmaAxisSampler_selected_fderiv_norm_le _
    (fun d => (booleanSamplerMap_contDiff (c d) (sets d)).of_le (by norm_num)) _ x hH
  intro d
  exact (boolean_selected_derivative_bound (c d) (sets d) (block d) (v d) (sel d)
    (hcard d) (fun i => x ⟨d, i⟩) (hC d) (hR d) (hc d) (fun i => hx ⟨d, i⟩)).trans (hcap d)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem regularizedImageMap_mappedTest {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (U : Ω → I → ℝ) (hU : Measurable U) (δ : ℝ≥0)
    (φ : (I → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    mappedTest (μ.prod (unitCoefficientSource I)) (regularizedImageMap δ U) φ =
      ∫ r, mappedTest μ U (fun x => φ (x+(δ : ℝ) • r)) ∂unitCoefficientSource I := by
  have hi := mappedTest_integrable (μ.prod (unitCoefficientSource I)) (regularizedImageMap δ U)
    (regularizedImageMap_measurable δ U hU) φ hφ hbound
  change (∫ p, φ (U p.1+(δ : ℝ) • p.2) ∂μ.prod (unitCoefficientSource I)) = _
  exact (integral_prod _ hi).trans (integral_integral_swap hi)

theorem regularizedImageMap_error {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → I → ℝ) (hU : Measurable U)
    (δ H : ℝ≥0) (η : ℝ) (φ : (I → ℝ) → ℝ) (hφ : Measurable φ)
    (hbound : ∀ x, ‖φ x‖ ≤ 1)
    (hmove : ∀ z, |mappedTest μ U (fun x => φ (x+z))-mappedTest μ U φ| ≤ η+H*dist z 0) :
    |mappedTest (μ.prod (unitCoefficientSource I)) (regularizedImageMap δ U) φ - mappedTest μ U φ| ≤
      η+H*δ := by
  let F := fun r : I → ℝ => mappedTest μ U (fun x => φ (x+(δ : ℝ) • r))
  have hfm : Measurable F := (mappedTest_shift_measurable μ U hU φ hφ).comp
    (measurable_id.const_smul (δ : ℝ))
  have hfi : Integrable F (unitCoefficientSource I) :=
    (integrable_const (μ.real Set.univ)).mono' hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun r => mappedTest_norm_le μ U _ (fun x => hbound _)))
  have heq : mappedTest (μ.prod (unitCoefficientSource I)) (regularizedImageMap δ U) φ - mappedTest μ U φ =
      ∫ r, F r-mappedTest μ U φ ∂unitCoefficientSource I := by
    rw [regularizedImageMap_mappedTest μ U hU δ φ hφ hbound,
      integral_sub hfi (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul, F]
  have hb : ∀ᵐ r ∂unitCoefficientSource I, ‖F r-mappedTest μ U φ‖ ≤ η+(H : ℝ)*δ := by
    filter_upwards [unitCoefficientSource_norm_le I] with r hr
    have hd : dist ((δ : ℝ) • r) 0 ≤ (δ : ℝ) := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg δ.coe_nonneg]
      exact mul_le_of_le_one_right δ.coe_nonneg hr
    exact (hmove ((δ : ℝ) • r)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd H.coe_nonneg))
  have hi := norm_integral_le_of_norm_le (integrable_const (η+(H : ℝ)*δ)) hb
  rw [integral_const, probReal_univ, one_smul, Real.norm_eq_abs] at hi
  rw [heq]
  exact hi

theorem regularizedImageDensity_test_error {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → I → ℝ) (hU : Measurable U)
    (δ : ℝ≥0) (hδ : 0 < δ) (H : ℝ≥0) (η : ℝ)
    (φ : (I → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1)
    (hmove : ∀ z, |mappedTest μ U (fun x => φ (x+z))-mappedTest μ U φ| ≤ η+H*dist z 0) :
    |(∫ x, regularizedImageDensity μ U δ x*φ x)-mappedTest μ U φ| ≤ η+H*δ := by
  have he := mappedTest_eq_density (μ.prod (unitCoefficientSource I)) volume (regularizedImageMap δ U)
    (regularizedImageMap_measurable δ U hU) (regularizedImageDensity μ U δ)
    (regularizedImageDensity_measurable μ U hU δ) (regularizedImageDensity_probability μ U hU δ hδ).1
    (regularizedImageDensity_image_law μ U hU δ hδ) φ hφ
  rw [← he]
  exact regularizedImageMap_error μ U hU δ H η φ hφ hbound hmove

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

theorem jointBoolean_selected_inverse_perturbation {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α)
    (hcard : ∀ d o, (sets d o).card ≤ h d) (x : JointBlockParameter B h α → ℝ)
    (C R κ : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hR : ∀ d, 0 ≤ R d) (hκ : ∀ d, 0 < κ d)
    (hc : ∀ d o, |c d (block d o)| ≤ C d) (hx : ∀ s, |x s| ≤ R s.1)
    (hdet : ∀ d, κ d ≤ |booleanMinorDeterminant (c d) (sets d) (block d) (v d) (sel d)
      (fun i => x ⟨d, i⟩)|)
    (K : ℝ≥0)
    (hcap : ∀ d, productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
      (h d) (C d) (R d) (κ d) ≤ K)
    (V : (JointBlockParameter B h α → ℝ) → ((Σ d, O d) → ℝ))
    (hsmall : (K : ℝ) * ‖fderiv ℝ V x - fderiv ℝ (jointBooleanSampler h c sets) x‖ ≤ 1 / 2) :
    (selectedDerivative V (jointBooleanInjection block v sel) x).IsInvertible ∧
      ‖(selectedDerivative V (jointBooleanInjection block v sel) x).inverse‖ ≤ 2 * K := by
  obtain ⟨hinv, hbound⟩ := jointBoolean_selected_inverse_bound c sets block v sel hcard x
    C R κ hC hR hκ hc hx hdet K.coe_nonneg hcap
  have hJ := jointBooleanInjection_norm_le block hblock v sel
  apply selected_inverse_perturbation (jointBooleanSampler h c sets) V
    (jointBooleanInjection block v sel) x hinv K hbound
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hJ (norm_nonneg _)) K.coe_nonneg)
  simpa only [mul_one] using hsmall

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

theorem jointBoolean_divergence_bound {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α)
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (C R κ : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hR : ∀ d, 1 ≤ R d) (hκ : ∀ d, 0 < κ d)
    (hc : ∀ d o, |c d (block d o)| ≤ C d)
    (K H : ℝ≥0)
    (hK : ∀ d, productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
      (h d) (C d) (R d) (κ d) ≤ K)
    (hH : ∀ d, productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
      (Fintype.card (O d)) (Fintype.card α) (h d) (C d) (R d) ≤ H)
    (w : (JointBlockParameter B h α → ℝ) → ℝ) (hw : ContDiff ℝ 1 w) (hs : HasCompactSupport w)
    (hbox : ∀ x ∈ tsupport w, ∀ s, |x s| ≤ R s.1)
    (hdet : ∀ x ∈ tsupport w, ∀ d, κ d ≤
      |booleanMinorDeterminant (c d) (sets d) (block d) (v d) (sel d) (fun i => x ⟨d, i⟩)|)
    (i : Σ d, O d) :
    (∫ x, |coordinateDivergence (fun j x => w x * selectedInverseField
      (jointBooleanSampler h c sets) (jointBooleanInjection block v sel) i j x) x|) ≤
      (K : ℝ) * (∑ j, ∫ x, |fderiv ℝ w x (Pi.single j 1)|) +
        (Fintype.card (JointBlockParameter B h α) : ℝ) * ((K : ℝ) ^ 2 * H) * ∫ x, |w x| := by
  let U := jointBooleanSampler h c sets
  let J := jointBooleanInjection block v sel
  have hU : ContDiff ℝ 2 U := (jointBooleanSampler_contDiff h c sets).of_le (by norm_num)
  have hinfo (x) (hx : x ∈ tsupport w) := jointBoolean_selected_inverse_bound
    c sets block v sel hcard x C R κ hC (fun d => zero_le_one.trans (hR d)) hκ hc
    (hbox x hx) (hdet x hx) K.coe_nonneg hK
  have hder (x) (hx : x ∈ tsupport w) := jointBoolean_selected_derivative_bound
    c sets block v sel hcard x C R hC hR hc (hbox x hx) H.coe_nonneg hH
  have hbase := selected_inverse_divergence_bound U J w hw hs
    (fun _ _ => hU.contDiffAt) (fun x hx => (hinfo x hx).1) K H
    (fun x hx => (hinfo x hx).2) hder i
  have hJ : ‖J‖ ≤ 1 := jointBooleanInjection_norm_le block hblock v sel
  have hS : 0 ≤ ∑ j, ∫ x, |fderiv ℝ w x (Pi.single j 1)| :=
    Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => abs_nonneg _))
  have hW : 0 ≤ ∫ x, |w x| := integral_nonneg (fun _ => abs_nonneg _)
  apply hbase.trans
  have hJK : ‖J‖ * (K : ℝ) ≤ K := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ K.coe_nonneg
  have hJKH : ‖J‖ * (K : ℝ) ^ 2 * H ≤ (K : ℝ) ^ 2 * H := by
    have ht := mul_le_mul_of_nonneg_right hJ (sq_nonneg (K : ℝ))
    rw [one_mul] at ht
    exact mul_le_mul_of_nonneg_right ht H.coe_nonneg
  exact add_le_add (mul_le_mul_of_nonneg_right hJK hS)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJKH (Nat.cast_nonneg _)) hW)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem cutoff_translation_error {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : Ω → ℝ) (hw : Measurable w) (hw01 : ∀ a, w a ∈ Set.Icc (0 : ℝ) 1)
    (U : Ω → I → ℝ) (hU : Measurable U) (H : ℝ≥0)
    (hmove : ImageTranslationBound (realDensityMeasure μ w) U H)
    {η : ℝ} (hcut : (∫ a, 1-w a ∂μ) ≤ η)
    (φ : (I → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) (z : I → ℝ) :
    |mappedTest μ U (fun x => φ (x+z))-mappedTest μ U φ| ≤ 2*η+H*dist z 0 := by
  have hshift := (mappedTest_cutoff_error μ w hw hw01 U hU (fun x => φ (x+z))
    (hφ.comp (measurable_id.add_const z)) (fun x => hbound (x+z))).trans hcut
  have hbase := (mappedTest_cutoff_error μ w hw hw01 U hU φ hφ hbound).trans hcut
  have hmiddle := hmove φ hφ hbound z
  have ht := abs_sub_le (mappedTest μ U (fun x => φ (x+z)))
    (mappedTest (realDensityMeasure μ w) U (fun x => φ (x+z))) (mappedTest μ U φ)
  have hu := abs_sub_le (mappedTest (realDensityMeasure μ w) U (fun x => φ (x+z)))
    (mappedTest (realDensityMeasure μ w) U φ) (mappedTest μ U φ)
  rw [abs_sub_comm (mappedTest (realDensityMeasure μ w) U φ) (mappedTest μ U φ)] at hu
  linarith

theorem regularizedImageDensity_cutoff_error {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : Ω → ℝ) (hw : Measurable w) (hw01 : ∀ a, w a ∈ Set.Icc (0 : ℝ) 1)
    (U : Ω → I → ℝ) (hU : Measurable U) (H : ℝ≥0)
    (hmove : ImageTranslationBound (realDensityMeasure μ w) U H)
    {η : ℝ} (hcut : (∫ a, 1-w a ∂μ) ≤ η) (δ : ℝ≥0) (hδ : 0 < δ)
    (φ : (I → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |(∫ x, regularizedImageDensity μ U δ x*φ x)-mappedTest μ U φ| ≤ 2*η+H*δ :=
  regularizedImageDensity_test_error μ U hU δ hδ H (2*η) φ hφ hbound
    (cutoff_translation_error μ w hw hw01 U hU H hmove hcut φ hφ hbound)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem regularizedImageDensity_test_integral {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → I → ℝ) (hU : Measurable U)
    (δ : ℝ≥0) (hδ : 0 < δ) (φ : (I → ℝ) → ℝ) (hφ : Measurable φ) :
    (∫ x, regularizedImageDensity μ U δ x*φ x) =
      mappedTest (μ.prod (unitCoefficientSource I)) (regularizedImageMap δ U) φ :=
  (mappedTest_eq_density (μ.prod (unitCoefficientSource I)) volume (regularizedImageMap δ U)
    (regularizedImageMap_measurable δ U hU) (regularizedImageDensity μ U δ)
    (regularizedImageDensity_measurable μ U hU δ) (regularizedImageDensity_probability μ U hU δ hδ).1
    (regularizedImageDensity_image_law μ U hU δ hδ) φ hφ).symm

theorem regularizedImageDensity_translate_test {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → I → ℝ) (hU : Measurable U)
    (δ : ℝ≥0) (hδ : 0 < δ) (b : I → ℝ) (φ : (I → ℝ) → ℝ) (hφ : Measurable φ) :
    (∫ x, regularizedImageDensity μ (fun a => b+U a) δ x*φ x) =
      ∫ x, regularizedImageDensity μ U δ x*φ (b+x) := by
  rw [regularizedImageDensity_test_integral μ (fun a => b+U a) (measurable_const.add hU) δ hδ φ hφ,
    regularizedImageDensity_test_integral μ U hU δ hδ (fun x => φ (b+x))
      (hφ.comp (measurable_const.add measurable_id))]
  simp only [mappedTest, regularizedImageMap, add_assoc]

theorem regularizedImageDensity_translate_error {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → I → ℝ) (hU : Measurable U)
    (δ : ℝ≥0) (hδ : 0 < δ) {ε : ℝ}
    (herr : ∀ φ : (I → ℝ) → ℝ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      |(∫ x, regularizedImageDensity μ U δ x*φ x)-mappedTest μ U φ| ≤ ε)
    (b : I → ℝ) (φ : (I → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |(∫ x, regularizedImageDensity μ (fun a => b+U a) δ x*φ x)-
      mappedTest μ (fun a => b+U a) φ| ≤ ε := by
  rw [regularizedImageDensity_translate_test μ U hU δ hδ b φ hφ]
  exact herr (fun x => φ (b+x)) (hφ.comp (measurable_const.add measurable_id)) (fun x => hbound (b+x))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

theorem jointBooleanGoodWeight_translation_bound {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α)
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (C : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hc : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 < r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 < κ d) (K H : ℝ≥0)
    (hK : ∀ d, productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
      (h d) (C d) 1 (κ d) ≤ K)
    (hH : ∀ d, productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
      (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤ H) :
    let n := fun d => Fintype.card (BlockParameter (B d) (Fin (h d)) α)
    let G := fun d => productMinorDeterminantDerivativeBound (n d) (Fintype.card (O d))
      (Fintype.card α) (h d) (C d) 1
    let S := ∑ d, ((∑ i, ((2 * 2 ^ Fintype.card α : ℕ) : ℝ) *
      ((Fintype.card α : ℝ) + 1) ^ 2 * T / r d i) + (n d : ℝ) * ((A : ℝ) / κ d * G d))
    ∃ L : ℝ≥0, (L : ℝ) = (Fintype.card (Σ d, O d) : ℝ) *
      ((K : ℝ) * S + (Fintype.card (JointBlockParameter B h α) : ℝ) * ((K : ℝ) ^ 2 * H)) ∧
      ImageTranslationBound
        (realDensityMeasure volume (jointBooleanGoodWeight c sets block v sel ψ r κ))
        (jointBooleanSampler h c sets) L := by
  let n := fun d => Fintype.card (BlockParameter (B d) (Fin (h d)) α)
  let G := fun d => productMinorDeterminantDerivativeBound (n d) (Fintype.card (O d))
    (Fintype.card α) (h d) (C d) 1
  let S := ∑ d, ((∑ i, ((2 * 2 ^ Fintype.card α : ℕ) : ℝ) *
    ((Fintype.card α : ℝ) + 1) ^ 2 * T / r d i) + (n d : ℝ) * ((A : ℝ) / κ d * G d))
  let w := jointBooleanGoodWeight c sets block v sel ψ r κ
  let U := jointBooleanSampler h c sets
  let J := jointBooleanInjection block v sel
  have hs := jointBooleanGoodWeight_spec c sets block v sel ψ hψ hrange hzero r hr κ hκ
  have hb := jointBooleanGoodWeight_derivative_budget c sets block v sel hcard C hC hc
    ψ hψ hrange hzero A T hLip hTransition r hr κ hκ
  have hS : 0 ≤ S := (Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => abs_nonneg _))).trans hb
  let Q : ℝ≥0 := ⟨(K : ℝ) * S + (Fintype.card (JointBlockParameter B h α) : ℝ) *
    ((K : ℝ) ^ 2 * H), by positivity⟩
  have hi (x) (hx : x ∈ tsupport w) := jointBoolean_selected_inverse_bound c sets block v sel
    hcard x C (fun _ => 1) κ hC (fun _ => zero_le_one) hκ hc (hs.2.2.2.2 x hx).1
    (hs.2.2.2.2 x hx).2 K.coe_nonneg hK
  have hdiv (i : Σ d, O d) :
      (∫ x, |coordinateDivergence (fun j x => w x * selectedInverseField U J i j x) x|) ≤ Q := by
    have hd := jointBoolean_divergence_bound c sets block hblock v sel hcard C (fun _ => 1) κ
      hC (fun _ => le_rfl) hκ hc K H hK hH w hs.1 hs.2.1
      (fun x hx => (hs.2.2.2.2 x hx).1) (fun x hx => (hs.2.2.2.2 x hx).2) i
    apply hd.trans
    exact add_le_add (mul_le_mul_of_nonneg_left hb K.coe_nonneg)
      (mul_le_of_le_one_right (by positivity) hs.2.2.2.1)
  refine ⟨∑ _ : Σ d, O d, Q, ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    rfl
  · exact imageTranslationBound_of_selected_inverse U
      ((jointBooleanSampler_contDiff h c sets).of_le (by norm_num)) J w hs.1 hs.2.1 hs.2.2.1
      (fun x hx => (hi x hx).1) (fun _ => Q) hdiv

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal ContDiff BigOperators

noncomputable def jointBooleanTranslationBudget {D α : Type*} [Fintype D] [Fintype α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) (C : D → ℝ) (A T : ℝ≥0)
    (r : ∀ d, B d × Fin (h d) → ℝ) (κ : D → ℝ) : ℝ≥0 :=
  let K := jointBooleanInverseBudget (O := O) (α := α) h C κ
  let H := jointBooleanDerivativeBudget (B := B) (O := O) (α := α) h C
  Real.toNNReal ((Fintype.card (Σ d, O d) : ℝ) *
    ((K : ℝ)*jointBooleanWeightBudget (O := O) (α := α) h C A T r κ +
      (Fintype.card (JointBlockParameter B h α) : ℝ)*((K : ℝ)^2*H)))

theorem jointBooleanGoodWeight_translation_budget {D α : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)]
    (h : D → ℕ) (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α)
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (C : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hc : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 < r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 < κ d) :
    ImageTranslationBound (realDensityMeasure (jointBooleanSource h) (jointBooleanCutoff c sets block v sel ψ r κ))
      (jointBooleanSampler h c sets) (jointBooleanTranslationBudget (O := O) (α := α) h C A T r κ) := by
  rw [← jointBooleanGoodWeight_measure c sets block v sel ψ hψ hrange hzero r hr κ hκ]
  let K := jointBooleanInverseBudget (O := O) (α := α) h C κ
  let H := jointBooleanDerivativeBudget (B := B) (O := O) (α := α) h C
  obtain ⟨L, hL, htrans⟩ := jointBooleanGoodWeight_translation_bound c sets block hblock v sel hcard C hC hc
    ψ hψ hrange hzero A T hLip hTransition r hr κ hκ K H
    (jointBooleanInverseBudget_le h C κ) (jointBooleanDerivativeBudget_le h C)
  have hLbound : (L : ℝ) ≤ jointBooleanTranslationBudget (O := O) (α := α) h C A T r κ := by
    rw [hL]
    exact Real.le_coe_toNNReal _
  intro φ hφ hbound z
  exact (htrans φ hφ hbound z).trans (mul_le_mul_of_nonneg_right hLbound dist_nonneg)

theorem jointBooleanCutoff_loss {D α : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 < r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 < κ d) {η : ℝ}
    (hmass : 1-η ≤ ∫ x, jointBooleanGoodWeight c sets block v sel ψ r κ x) :
    (∫ x, 1-jointBooleanCutoff c sets block v sel ψ r κ x ∂jointBooleanSource h) ≤ η := by
  let : IsProbabilityMeasure (jointBooleanSource (B := B) (α := α) h) := jointBooleanSource_probability h
  have hs := jointBooleanGoodWeight_spec c sets block v sel ψ hψ hrange hzero r hr κ hκ
  have hwi : Integrable (jointBooleanGoodWeight c sets block v sel ψ r κ) :=
    hs.1.continuous.integrable_of_hasCompactSupport hs.2.1
  have hw0 : ∀ x, 0 ≤ jointBooleanGoodWeight c sets block v sel ψ r κ x := hs.2.2.1
  have hχ : Measurable (jointBooleanCutoff c sets block v sel ψ r κ) :=
    (jointBooleanCutoff_contDiff c sets block v sel ψ hψ r κ).continuous.measurable
  have hχ01 : ∀ x, jointBooleanCutoff c sets block v sel ψ r κ x ∈ Set.Icc (0 : ℝ) 1 :=
    jointBooleanCutoff_range c sets block v sel ψ hrange r κ
  have hlaw : realDensityMeasure volume (jointBooleanGoodWeight c sets block v sel ψ r κ) =
      realDensityMeasure (jointBooleanSource (B := B) (α := α) h) (jointBooleanCutoff c sets block v sel ψ r κ) :=
    jointBooleanGoodWeight_measure c sets block v sel ψ hψ hrange hzero r hr κ hκ
  exact cutoff_loss_of_density_mass (X := JointBlockParameter B h α → ℝ)
    (jointBooleanSource (B := B) (α := α) h) volume
    (jointBooleanCutoff c sets block v sel ψ r κ) (jointBooleanGoodWeight c sets block v sel ψ r κ)
    hχ hχ01 hwi hw0 hlaw hmass

theorem jointBoolean_regularization_error {D α : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)]
    (h : D → ℕ) (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α)
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (C : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hc : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 < r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 < κ d) {η : ℝ}
    (hmass : 1-η ≤ ∫ x, jointBooleanGoodWeight c sets block v sel ψ r κ x)
    (δ : ℝ≥0) (hδ : 0 < δ) (φ : ((Σ d, O d) → ℝ) → ℝ)
    (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |(∫ x, regularizedImageDensity (jointBooleanSource h) (jointBooleanSampler h c sets) δ x*φ x) -
      mappedTest (jointBooleanSource h) (jointBooleanSampler h c sets) φ| ≤
      2*η+jointBooleanTranslationBudget (O := O) (α := α) h C A T r κ*δ := by
  have htrans := jointBooleanGoodWeight_translation_budget h c sets block hblock v sel hcard C hC hc
    ψ hψ hrange hzero A T hLip hTransition r hr κ hκ
  have hcut := jointBooleanCutoff_loss c sets block v sel ψ hψ hrange hzero r hr κ hκ hmass
  exact regularizedImageDensity_cutoff_error (jointBooleanSource h) (jointBooleanCutoff c sets block v sel ψ r κ)
    (jointBooleanCutoff_contDiff c sets block v sel ψ hψ r κ).continuous.measurable
    (jointBooleanCutoff_range c sets block v sel ψ hrange r κ)
    (jointBooleanSampler h c sets) (jointBooleanSampler_contDiff h c sets).continuous.measurable
    (jointBooleanTranslationBudget (O := O) (α := α) h C A T r κ) htrans hcut δ hδ φ hφ hbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.FreeNilpotentLieAlgebra
noncomputable section
namespace OAI

section

namespace Erdos3

variable (X : Type*) (s : ℕ)

def FreeNilpotentLieAlgebra :=
  FreeLieAlgebra ℚ X ⧸ LieModule.lowerCentralSeries ℚ (FreeLieAlgebra ℚ X) (FreeLieAlgebra ℚ X) s

namespace FreeNilpotentLieAlgebra

noncomputable instance instLieRing : LieRing (FreeNilpotentLieAlgebra X s) :=
  inferInstanceAs (LieRing (FreeLieAlgebra ℚ X ⧸
    LieModule.lowerCentralSeries ℚ (FreeLieAlgebra ℚ X) (FreeLieAlgebra ℚ X) s))

noncomputable instance instLieAlgebra : LieAlgebra ℚ (FreeNilpotentLieAlgebra X s) :=
  inferInstanceAs (LieAlgebra ℚ (FreeLieAlgebra ℚ X ⧸
    LieModule.lowerCentralSeries ℚ (FreeLieAlgebra ℚ X) (FreeLieAlgebra ℚ X) s))

noncomputable def mk : FreeLieAlgebra ℚ X →ₗ⁅ℚ⁆ FreeNilpotentLieAlgebra X s :=
  lieQuotientMap (LieModule.lowerCentralSeries ℚ (FreeLieAlgebra ℚ X) (FreeLieAlgebra ℚ X) s)

theorem mk_surjective : Function.Surjective (mk X s) :=
  lieQuotientMap_surjective _

theorem mk_eq_zero (x : FreeLieAlgebra ℚ X) :
    mk X s x = 0 ↔ x ∈ LieModule.lowerCentralSeries ℚ (FreeLieAlgebra ℚ X) (FreeLieAlgebra ℚ X) s :=
  lieQuotientMap_eq_zero _ x

theorem lowerCentralSeries_eq_bot :
    LieModule.lowerCentralSeries ℚ (FreeNilpotentLieAlgebra X s) (FreeNilpotentLieAlgebra X s) s = ⊥ := by
  rw [← LieIdeal.lowerCentralSeries_map_eq s (mk_surjective X s), LieIdeal.map_eq_bot_iff]
  intro x hx
  exact (mk_eq_zero X s x).mpr hx

noncomputable def of (x : X) : FreeNilpotentLieAlgebra X s := mk X s (FreeLieAlgebra.of ℚ x)

variable {X s} {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem lowerCentralSeries_le_lift_ker (f : X → L)
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) :
    LieModule.lowerCentralSeries ℚ (FreeLieAlgebra ℚ X) (FreeLieAlgebra ℚ X) s ≤
      (FreeLieAlgebra.lift ℚ f).ker := by
  apply LieIdeal.map_eq_bot_iff.mp
  apply bot_unique
  rw [← hnil]
  exact LieIdeal.map_lowerCentralSeries_le s

noncomputable def lift (f : X → L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) :
    FreeNilpotentLieAlgebra X s →ₗ⁅ℚ⁆ L :=
  lieQuotientDescend _ (FreeLieAlgebra.lift ℚ f) (lowerCentralSeries_le_lift_ker f hnil)

theorem lift_mk (f : X → L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (x : FreeLieAlgebra ℚ X) : lift f hnil (mk X s x) = FreeLieAlgebra.lift ℚ f x := rfl

@[simp] theorem lift_of (f : X → L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (x : X) :
    lift f hnil (of X s x) = f x := FreeLieAlgebra.lift_of_apply _ _

theorem hom_ext {f g : FreeNilpotentLieAlgebra X s →ₗ⁅ℚ⁆ L}
    (h : ∀ x, f (of X s x) = g (of X s x)) : f = g := by
  have heq : f.comp (mk X s) = g.comp (mk X s) := FreeLieAlgebra.hom_ext h
  apply LieHom.ext
  intro x
  obtain ⟨y, rfl⟩ := mk_surjective X s x
  exact LieHom.congr_fun heq y

theorem mk_truncation (x : FreeLieAlgebra ℚ X) :
    mk X s (freeLieTruncation s x) = mk X s x := by
  have h := lift_freeLieTruncation ((mk X s) ∘ FreeLieAlgebra.of ℚ)
    (lowerCentralSeries_eq_bot X s) x
  simpa only [FreeLieAlgebra.lift_comp_of] using h

end FreeNilpotentLieAlgebra

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.JointBooleanRegularizationChoice
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff BigOperators

variable {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

theorem exists_joint_boolean_good_region
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (hsets : ∀ d, Function.Injective (sets d)) (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hc : ∀ d o, c₀ d ≤ |c d (block d o)|)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1) :
    ∃ sel : ∀ d, O d → Option α, ∀ η : D → ℝ, (∀ d, 0 < η d) →
      let κ := fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d)
      let r := fun d (_ : B d × Fin (h d)) =>
        scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2)
      let w := jointBooleanGoodWeight c sets block (fun d => ⟨0, hh d⟩) sel ψ r κ
      (∀ d, 0 < κ d ∧ κ d ≤ 1 / 2) ∧ ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
        (∀ x, 0 ≤ w x) ∧ 1 - ∑ d, η d ≤ (∫ x, w x) ∧ (∫ x, |w x|) ≤ 1 ∧
        ∀ x ∈ tsupport w, (∀ s, |x s| ≤ 1) ∧ ∀ d, κ d ≤
          |booleanMinorDeterminant (c d) (sets d) (block d) (⟨0, hh d⟩ : Fin (h d))
            (sel d) (fun i => x ⟨d, i⟩)| := by
  classical
  choose sel hsel using fun d => exists_cube_sampler_good_region
    (fun _ : Unit => c d) (sets d) (hsets d) (h d) (hh d) (hcard d)
    (fun _ => block d) (fun _ => hblock d) (hc₀ d) (fun _ => hc d)
    ψ hψ hrange hzero hone
  refine ⟨fun d => sel d (), ?_⟩
  intro η hη
  let κ := fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d)
  let r := fun d (_ : B d × Fin (h d)) =>
    scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2)
  let w := fun d => booleanCubeGoodWeight (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (⟨0, hh d⟩ : Fin (h d)) (fun _ => sel d ()) ψ (r d) (fun _ => κ d)
  have he (d : D) : sel d = fun _ => sel d () := by
    funext u
    cases u
    rfl
  have hm (d : D) : 1 - η d ≤ ∫ a, w d a := by
    have ht := hsel d (η d) (hη d)
    rw [he d] at ht
    exact ht.2.2.2.2.2.1
  have hκ (d : D) : 0 < κ d := canonicalCubeMinorThreshold_pos Unit (O d) α (hh d) (hc₀ d) (hη d)
  have hr (d : D) (i : B d × Fin (h d)) : 0 < r d i :=
    scalarCubeProductBoundaryRadius_pos (B d × Fin (h d)) α (half_pos (hη d))
  have haxis (d : D) := booleanCubeGoodWeight_spec (fun _ : Unit => c d) (sets d)
    (fun _ => block d) (⟨0, hh d⟩ : Fin (h d)) (fun _ => sel d ()) ψ hψ hrange hzero
    (r d) (hr d) (fun _ => κ d) (fun _ => hκ d)
  have hu (d : D) : (∫ a, w d a) ≤ 1 := by
    have hn (a) : |w d a| = w d a := abs_of_nonneg ((haxis d).2.2.1 a)
    have ht : (∫ a, |w d a|) ≤ 1 := (haxis d).2.2.2.1
    simpa only [hn] using ht
  have hs := jointBooleanGoodWeight_spec c sets block (fun d => ⟨0, hh d⟩)
    (fun d => sel d ()) ψ hψ hrange hzero r hr κ hκ
  refine ⟨fun d => ⟨hκ d, canonicalCubeMinorThreshold_le_half Unit (O d) α (hh d) (hc₀ d) (hη d)⟩,
    hs.1, hs.2.1, hs.2.2.1, ?_, hs.2.2.2.1, hs.2.2.2.2⟩
  exact sigmaAxisWeight_mass_loss w (fun d => (haxis d).2.2.1) hu η hm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff BigOperators

variable {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

theorem exists_joint_boolean_good_region_with_tests
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (hsets : ∀ d, Function.Injective (sets d)) (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hc : ∀ d o, c₀ d ≤ |c d (block d o)|)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1) :
    ∃ sel : ∀ d, O d → Option α, ∀ η : D → ℝ, (∀ d, 0 < η d) →
      let κ := fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d)
      let r := fun d (_ : B d × Fin (h d)) =>
        scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2)
      let w := jointBooleanGoodWeight c sets block (fun d => ⟨0, hh d⟩) sel ψ r κ
      (∀ d, 0 < κ d ∧ κ d ≤ 1 / 2) ∧ ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
        (∀ x, 0 ≤ w x) ∧ 1 - ∑ d, η d ≤ (∫ x, w x) ∧ (∫ x, |w x|) ≤ 1 ∧
        (∀ x ∈ tsupport w, (∀ s, |x s| ≤ 1) ∧ ∀ d, κ d ≤
          |booleanMinorDeterminant (c d) (sets d) (block d) (⟨0, hh d⟩ : Fin (h d))
            (sel d) (fun i => x ⟨d, i⟩)|) ∧
        ∀ f : (JointBlockParameter B h α → ℝ) → ℝ, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
          |(∫ x, f x ∂jointBooleanSource h) - ∫ x, w x * f x| ≤ ∑ d, η d := by
  obtain ⟨sel, hsel⟩ := exists_joint_boolean_good_region c sets hsets h hh hcard block hblock
    c₀ hc₀ hc ψ hψ hrange hzero hone
  refine ⟨sel, ?_⟩
  intro η hη
  obtain ⟨hκ, hw, hs, hn, hm, ha, hsupport⟩ := hsel η hη
  refine ⟨hκ, hw, hs, hn, hm, ha, hsupport, ?_⟩
  intro f hf hb
  exact jointBooleanGoodWeight_test_error c sets block (fun d => ⟨0, hh d⟩) sel ψ hψ hrange hzero
    _ (fun d _ => scalarCubeProductBoundaryRadius_pos (B d × Fin (h d)) α (half_pos (hη d)))
    _ (fun d => (hκ d).1) hm f hf hb

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal ContDiff BigOperators

noncomputable def jointBooleanRegularizationBudget {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) (c₀ C : D → ℝ) (A T : ℝ≥0) (η : D → ℝ) : ℝ≥0 :=
  jointBooleanTranslationBudget (B := B) (O := O) (α := α) h C A T
    (fun d _ => scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2))
    (fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d))

theorem jointBoolean_regularization_choice_error {D α : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (sets : ∀ d, O d → Finset α)
    (hsets : ∀ d, Function.Injective (sets d)) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (c : ∀ d, B d → ℝ) (hclow : ∀ d o, c₀ d ≤ |c d (block d o)|)
    (hcup : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (η : D → ℝ) (hη : ∀ d, 0 < η d) (δ : ℝ≥0) (hδ : 0 < δ)
    (φ : ((Σ d, O d) → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |(∫ x, regularizedImageDensity (jointBooleanSource h) (jointBooleanSampler h c sets) δ x*φ x) -
      mappedTest (jointBooleanSource h) (jointBooleanSampler h c sets) φ| ≤
      2*(∑ d, η d)+jointBooleanRegularizationBudget (B := B) (O := O) (α := α) h c₀ C A T η*δ := by
  obtain ⟨sel, hs⟩ := exists_joint_boolean_good_region c sets hsets h hh hcard block hblock c₀ hc₀ hclow
    ψ hψ hrange hzero hone
  have hgood := hs η hη
  exact jointBoolean_regularization_error h c sets block hblock (fun d => ⟨0, hh d⟩) sel hcard C hC hcup
    ψ hψ hrange hzero A T hLip hTransition
    (fun d _ => scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2))
    (fun d _ => scalarCubeProductBoundaryRadius_pos (B d × Fin (h d)) α (half_pos (hη d)))
    (fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d))
    (fun d => (hgood.1 d).1) hgood.2.2.2.2.1 δ hδ φ hφ hbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FreeLieTruncationKernel
noncomputable section
namespace OAI

section

namespace Erdos3

variable {X : Type*}

theorem freeLieTruncation_eq_zero_iff (s : ℕ) (p : FreeLieAlgebra ℚ X) :
    freeLieTruncation s p = 0 ↔
      p ∈ LieModule.lowerCentralSeries ℚ (FreeLieAlgebra ℚ X) (FreeLieAlgebra ℚ X) s := by
  constructor
  · intro hp
    apply (FreeNilpotentLieAlgebra.mk_eq_zero X s p).mp
    rw [← FreeNilpotentLieAlgebra.mk_truncation p, hp, map_zero]
  · exact freeLie_lowerCentralSeries_truncation_zero s p

theorem freeLieTruncation_ker (s : ℕ) :
    LinearMap.ker (freeLieTruncation (X := X) s) =
      (LieModule.lowerCentralSeries ℚ (FreeLieAlgebra ℚ X) (FreeLieAlgebra ℚ X) s).toSubmodule := by
  ext p
  exact freeLieTruncation_eq_zero_iff s p

theorem freeLie_lowerCentralSeries_iff_low_coeff_zero (s : ℕ) (p : FreeLieAlgebra ℚ X) :
    p ∈ LieModule.lowerCentralSeries ℚ (FreeLieAlgebra ℚ X) (FreeLieAlgebra ℚ X) s ↔
      ∀ w, w.length ≤ s → (freeLieWordExpansion p).coeff w = 0 := by
  rw [← freeLieTruncation_eq_zero_iff, ← wordTruncation_eq_zero_iff]
  constructor
  · intro hp
    rw [← freeLieTruncation_expansion, hp, map_zero]
  · intro hp
    apply freeLieWordExpansion_injective
    rw [freeLieTruncation_expansion, hp, map_zero]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.FiniteObservationRetraction
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def finiteObservation {X Z : Type*} (Q : Finset X) (hQ : Q.Nonempty)
    (ι : X → Z) : Z → Q := by
  letI : Nonempty Q := hQ.to_subtype
  exact Function.invFun (fun q : Q => ι q.val)

theorem finiteObservation_apply {X Z : Type*} (Q : Finset X) (hQ : Q.Nonempty)
    (ι : X → Z) (hι : Function.Injective ι) (q : Q) :
    finiteObservation Q hQ ι (ι q.val) = q := by
  let : Nonempty Q := hQ.to_subtype
  exact Function.leftInverse_invFun (hι.comp Subtype.val_injective) q

namespace FiniteProbabilityWeights

open scoped BigOperators Classical

theorem uniformFinset_weight {X : Type*} (Q : Finset X) (hQ : Q.Nonempty) (q : Q) :
    (uniformFinset Q hQ).weight q = (Q.card : ℝ)⁻¹ := by
  simp only [uniformFinset, uniform, Fintype.card_coe]

theorem fiberLaw_id {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X) :
    p.fiberLaw id = p := by
  apply eq_of_weight_eq
  intro x
  simp [fiberLaw_weight, fiberMean, mean, mul_ite, eq_comm]

theorem uniformFinset_observation_fiberLaw {X Z : Type*} (Q : Finset X) (hQ : Q.Nonempty)
    (ι : X → Z) (hι : Function.Injective ι) :
    (uniformFinset Q hQ).fiberLaw (fun q => finiteObservation Q hQ ι (ι q.val)) =
      uniformFinset Q hQ := by
  have he : (fun q : Q => finiteObservation Q hQ ι (ι q.val)) = id :=
    funext (fun q => finiteObservation_apply Q hQ ι hι q)
  rw [he, fiberLaw_id]

end FiniteProbabilityWeights
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ReweightedFiberDomination
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped Classical

theorem fiberLaw_mass_indicator {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FiniteProbabilityWeights X) (F : X → Y) (G : Finset Y) :
    (p.fiberLaw F).mass G = p.mean (fun x => if F x ∈ G then 1 else 0) := by
  rw [p.fiberLaw_mass_preimage, ← p.mean_indicator]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem reweightPositive_fiber_mass_le {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FiniteProbabilityWeights X) (F : X → Y) (D g : X → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD : 0 < p.mean D) {C ε a : ℝ}
    (ha : 0 < a) (hlower : a ≤ p.mean D) (hg : ∀ x, g x ≤ C)
    (G : Finset Y)
    (he : |p.mean (fun x => D x * (if F x ∈ G then 1 else 0)) -
      p.mean (fun x => g x * (if F x ∈ G then 1 else 0))| ≤ ε) :
    ((p.reweightPositive D hD0 hD).fiberLaw F).mass G ≤
      (C / a) * (p.fiberLaw F).mass G + ε / a := by
  rw [fiberLaw_mass_indicator, fiberLaw_mass_indicator]
  have hφ (x : X) : 0 ≤ (if F x ∈ G then 1 else 0 : ℝ) := by split_ifs <;> norm_num
  have hb := p.mean_mul_le_of_capped_comparison D g (fun x => if F x ∈ G then 1 else 0) hφ hg he
  have hn := p.reweightPositive_test_le D hD0 hD (fun x => if F x ∈ G then 1 else 0) hφ ha hlower hb
  convert hn using 1; ring

theorem reweightPositive_fiber_excess_le {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FiniteProbabilityWeights X) (F : X → Y) (D g : X → ℝ)
    (hD0 : ∀ x, 0 ≤ D x) (hD : 0 < p.mean D) {C ε a : ℝ}
    (ha : 0 < a) (hlower : a ≤ p.mean D) (hg : ∀ x, g x ≤ C)
    (he : ∀ G : Finset Y, |p.mean (fun x => D x * (if F x ∈ G then 1 else 0)) -
      p.mean (fun x => g x * (if F x ∈ G then 1 else 0))| ≤ ε) :
    (p.fiberLaw F).excessMass ((p.reweightPositive D hD0 hD).fiberLaw F) (C / a) ≤ ε / a := by
  apply excessMass_le_of_mass_le
  intro G
  exact p.reweightPositive_fiber_mass_le F D g hD0 hD ha hlower hg G (he G)

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SelectedResidueCenterMix
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem selectedResidueDensityPMF_normalizedDensityTest {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern K I modulus))
    (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hD : 0 < selectedResidueDensityMass modulus T W D) (f : (K × I → ℤ) → ℂ) :
    (∑' z, ((selectedResidueDensityPMF modulus T W hW hZ D hD0 hD z).toReal : ℂ)*f z) =
      (selectedResidueFiniteLaw modulus T W hW hZ).normalizedDensityTest
        (fun z => D z.val) (fun z => f z.val) := by
  rw [selectedResidueDensityPMF_complexMean, FiniteProbabilityWeights.normalizedDensityTest,
    selectedResidueFiniteLaw_densityMass,
    selectedResidueFiniteLaw_complexMean modulus T W hW hZ (fun z => (D z : ℂ)*f z)]

theorem selectedResidue_center_mixture_compare {C K I : Type*} [MeasurableSpace C]
    [Fintype K] [Fintype I] (μ : Measure C) [IsProbabilityMeasure μ]
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern K I modulus))
    (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (D : C → (K × I → ℤ) → ℝ) (hDm : ∀ z, Measurable (fun c => D c z))
    (hD0 : ∀ c z, 0 ≤ D c z) (hD : ∀ c, 0 < selectedResidueDensityMass modulus T W (D c))
    (F : C → (K × I → ℤ) → ℝ) (hF : ∀ z, Integrable (fun c => F c z) μ)
    (hFmass : ∀ z, (∫ c, F c z ∂μ) = 1)
    (f : (K × I → ℤ) → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) {ε : ℝ}
    (herror : ∀ c,
      ‖(∑' z, ((selectedResidueDensityPMF modulus T W hW hZ (D c) (hD0 c) (hD c) z).toReal : ℂ)*f z) -
        (∑' z, ((selectedResidueSmoothPMF modulus T W hW hZ z).toReal : ℂ)*(f z*(F c z : ℂ)))‖ ≤ ε) :
    ‖(∫ c, ∑' z, ((selectedResidueDensityPMF modulus T W hW hZ (D c) (hD0 c) (hD c) z).toReal : ℂ)*f z ∂μ) -
      (∑' z, ((selectedResidueSmoothPMF modulus T W hW hZ z).toReal : ℂ)*f z)‖ ≤ ε := by
  simp_rw [selectedResidueDensityPMF_normalizedDensityTest]
  rw [← selectedResidueFiniteLaw_complexMean modulus T W hW hZ f]
  apply FiniteProbabilityWeights.integral_normalizedDensityTest_compare
    (selectedResidueFiniteLaw modulus T W hW hZ) μ
    (fun c z => D c z.val) (fun z => hDm z.val) (fun c z => hD0 c z.val)
    (fun c => by rw [selectedResidueFiniteLaw_densityMass]; exact hD c)
    (fun c z => F c z.val) (fun z => hF z.val) (fun z => hFmass z.val)
    (fun z => f z.val) (fun z => hf z.val)
  intro c
  have h := herror c
  rw [selectedResidueDensityPMF_normalizedDensityTest,
    ← selectedResidueFiniteLaw_complexMean modulus T W hW hZ (fun z => f z*(F c z : ℂ))] at h
  exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FiniteCenteredKernel
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def joint (p : FiniteProbabilityWeights X) (q : X → FiniteProbabilityWeights Y) :
    FiniteProbabilityWeights (X × Y) where
  weight z := p.weight z.1 * (q z.1).weight z.2
  nonneg z := mul_nonneg (p.nonneg z.1) ((q z.1).nonneg z.2)
  total := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, total, mul_one]

theorem joint_mean (p : FiniteProbabilityWeights X) (q : X → FiniteProbabilityWeights Y)
    (f : X × Y → ℝ) :
    (p.joint q).mean f = p.mean (fun x => (q x).mean (fun y => f (x,y))) := by
  simp only [mean, joint, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem joint_complexMean (p : FiniteProbabilityWeights X) (q : X → FiniteProbabilityWeights Y)
    (f : X × Y → ℂ) :
    (p.joint q).complexMean f = p.complexMean (fun x => (q x).complexMean (fun y => f (x,y))) := by
  simp only [complexMean, joint, Fintype.sum_prod_type, Complex.ofReal_mul,
    Finset.mul_sum, mul_assoc]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped BigOperators

variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def centeredKernelMatrix (ν : FiniteProbabilityWeights Y)
    (K : X → FiniteProbabilityWeights Y) (x : X) (y : Y) : ℝ := (K x).weight y - ν.weight y

omit [Fintype X] in
theorem centeredKernelMatrix_apply (ν : FiniteProbabilityWeights Y)
    (K : X → FiniteProbabilityWeights Y) (f : Y → ℝ) (x : X) :
    (∑ y, centeredKernelMatrix ν K x y * f y) = (K x).mean f - ν.mean f := by
  simp only [centeredKernelMatrix, sub_mul, Finset.sum_sub_distrib, FiniteProbabilityWeights.mean]

theorem FiniteProbabilityWeights.mean_centered_sq (ν : FiniteProbabilityWeights Y) (f : Y → ℝ) :
    ν.mean (fun y => (f y - ν.mean f) ^ 2) = ν.mean (fun y => f y ^ 2) - (ν.mean f) ^ 2 := by
  calc
    _ = ν.mean (fun y => f y ^ 2 - (2 * ν.mean f) * f y + (ν.mean f) ^ 2) := by
      congr 1
      funext y
      ring
    _ = _ := by
      rw [ν.mean_add, ν.mean_sub, ν.mean_const_mul, ν.mean_const]
      ring

theorem centeredKernelMatrix_sq_le (μ : FiniteProbabilityWeights X) (ν : FiniteProbabilityWeights Y)
    (K : X → FiniteProbabilityWeights Y) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : Y → ℝ, ν.mean f = 0 →
      μ.mean (fun x => (K x).mean f ^ 2) ≤ C * ν.mean (fun y => f y ^ 2)) (f : Y → ℝ) :
    μ.mean (fun x => (∑ y, centeredKernelMatrix ν K x y * f y) ^ 2) ≤
      C * ν.mean (fun y => f y ^ 2) := by
  have hzero : ν.mean (fun y => f y - ν.mean f) = 0 := by
    rw [ν.mean_sub, ν.mean_const, sub_self]
  have hc := hbound (fun y => f y - ν.mean f) hzero
  have he (x : X) : (K x).mean (fun y => f y - ν.mean f) =
      ∑ y, centeredKernelMatrix ν K x y * f y := by
    rw [centeredKernelMatrix_apply, FiniteProbabilityWeights.mean_sub, FiniteProbabilityWeights.mean_const]
  simp_rw [he] at hc
  rw [ν.mean_centered_sq] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hC)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.WeightedTranslationIntegralCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial Module

private theorem integral_C_iff {τ : Type*} (c : ℚ) :
    (C c : MvPolynomial τ ℚ) ∈ integerCoefficientPolynomials τ ↔
      ∃ z : ℤ, c = (z : ℚ) := by
  classical
  constructor
  · intro h
    simpa [MvPolynomial.coeff_C] using
      (mem_integerCoefficientPolynomials_iff _).mp h 0
  · rintro ⟨z, rfl⟩
    exact integerCoefficientPolynomials_C z

private theorem integral_rename_iff {σ τ : Type*} (f : σ → τ)
    (hf : Function.Injective f) (P : MvPolynomial σ ℚ) :
    rename f P ∈ integerCoefficientPolynomials τ ↔
      P ∈ integerCoefficientPolynomials σ := by
  constructor
  · intro h
    apply (mem_integerCoefficientPolynomials_iff _).mpr
    intro a
    simpa only [coeff_rename_mapDomain f hf] using
      (mem_integerCoefficientPolynomials_iff _).mp h (a.mapDomain f)
  · intro h
    obtain ⟨Q, hQ⟩ := (mem_integerCoefficientPolynomials P).mp h
    apply (mem_integerCoefficientPolynomials _).mpr
    refine ⟨rename f Q, ?_⟩
    rw [MvPolynomial.map_rename, hQ]

namespace PolynomialTranslationLie

variable {σ : Type*} [Fintype σ]
variable (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)

theorem weightedShearEmbedding_integral_iff (x : weightedSubalgebra w d) :
    (∀ i, (weightedShearEmbedding w d x).val (X i) ∈
      integerCoefficientPolynomials (σ ⊕ Unit)) ↔
    (∀ i, ∃ z : ℤ, x.val.base i = (z : ℚ)) ∧
      x.val.polynomial ∈ integerCoefficientPolynomials σ := by
  have hgen (i : σ ⊕ Unit) : (weightedShearEmbedding w d x).val (X i) =
      shearDerivation x.val (X i) := rfl
  simp only [hgen]
  constructor
  · intro h
    constructor
    · intro i
      exact (integral_C_iff (τ := σ ⊕ Unit) _).mp (by simpa only [shearDerivation_X_inl] using h (Sum.inl i))
    · exact (integral_rename_iff (Sum.inl : σ → σ ⊕ Unit) Sum.inl_injective _).mp (by
        simpa only [shearDerivation_X_inr] using h (Sum.inr ()))
  · rintro ⟨hb, hp⟩ i
    cases i with
    | inl i =>
        rw [shearDerivation_X_inl]
        exact (integral_C_iff _).mpr (hb i)
    | inr u =>
        rw [shearDerivation_X_inr]
        exact (integral_rename_iff Sum.inl Sum.inl_injective _).mpr hp

theorem weightedBasis_integral_iff (x : weightedSubalgebra w d) :
    (∀ i, (weightedShearEmbedding w d x).val (X i) ∈
      integerCoefficientPolynomials (σ ⊕ Unit)) ↔
      ∀ a, ∃ z : ℤ, (weightedBasis w d hw).repr x a = (z : ℚ) := by
  rw [weightedShearEmbedding_integral_iff]
  constructor
  · rintro ⟨hb, hp⟩ a
    cases a with
    | inl i => simpa only [weightedBasis_repr_inl] using hb i
    | inr a => exact (mem_integerCoefficientPolynomials_iff _).mp hp a.val
  · intro h
    constructor
    · intro i
      simpa only [weightedBasis_repr_inl] using h (Sum.inl i)
    · apply (mem_integerCoefficientPolynomials_iff _).mpr
      intro a
      by_cases ha : Finsupp.weight w a < d
      · exact h (Sum.inr ⟨a, ha⟩)
      · refine ⟨0, ?_⟩
        apply not_ne_iff.mp
        intro hc
        have hs := x.property.2 (MvPolynomial.mem_support_iff.mpr hc)
        change Finsupp.weight w a + 1 ≤ d at hs
        omega

variable [Finite (WeightedBasisIndex w d)]

theorem weightedBasis_integralVector_iff (x : weightedSubalgebra w d) :
    (∀ i, (weightedShearEmbedding w d x).val (X i) ∈
      integerCoefficientPolynomials (σ ⊕ Unit)) ↔
      IntegralVector ((weightedBasis w d hw).equivFun x) := by
  rw [weightedBasis_integral_iff w d hw]
  constructor
  · intro h
    choose z hz using h
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩ a
    exact ⟨z a, hz a⟩

theorem weightedBasis_denominatorGrid_iff (B : ℕ) (x : weightedSubalgebra w d) :
    (weightedBasis w d hw).equivFun x ∈ denominatorGrid B ↔
      ∀ i, ((B : ℚ) • weightedShearEmbedding w d x).val (X i) ∈
        integerCoefficientPolynomials (σ ⊕ Unit) := by
  change IntegralVector ((B : ℚ) • (weightedBasis w d hw).equivFun x) ↔ _
  rw [← map_smul]
  simpa only [map_smul] using (weightedBasis_integralVector_iff w d hw ((B : ℚ) • x)).symm

theorem weightedBasis_scaledGrid_normalize (B : ℕ) (hB : 0 < B)
    (x : weightedSubalgebra w d)
    (hx : (weightedBasis w d hw).equivFun x ∈ scaledIntegerGrid B) :
    ∀ i, ((B : ℚ)⁻¹ • weightedShearEmbedding w d x).val (X i) ∈
      integerCoefficientPolynomials (σ ⊕ Unit) := by
  obtain ⟨z, hz⟩ := hx
  have hBq : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hi : IntegralVector ((weightedBasis w d hw).equivFun ((B : ℚ)⁻¹ • x)) := by
    refine ⟨z, ?_⟩
    have hv : (weightedBasis w d hw).equivFun ((B : ℚ)⁻¹ • x) =
        fun i => (z i : ℚ) := by
      rw [map_smul, hz, smul_smul, inv_mul_cancel₀ hBq, one_smul]
    exact congrFun hv
  simpa only [map_smul] using (weightedBasis_integralVector_iff w d hw _).mpr hi

end PolynomialTranslationLie
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MajorTranslationJointLower
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {U B : Type*}

theorem majorTranslationJointPolynomial_lower (w : B → ℕ)
    {d : ℕ} {D : MvPolynomial (U ⊕ B) ℝ}
    (hD : D ∈ weightedSupportLT (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ j, (A j).totalDegree ≤ w j) :
    majorTranslationJointPolynomial D A ∈
      weightedSupportLT (Sum.elim (fun _ : U => 1) w) d := by
  rw [majorTranslationJointPolynomial_eq_sub_aeval]
  apply (weightedSupportLT _ _).sub_mem hD
  apply weightedSupportLT_aeval _ _ _ _ hD
  intro i
  cases i with
  | inl i => exact Submodule.zero_mem _
  | inr j =>
      exact (weightedSupportLE _ _).sub_mem
        (weightedSupportLE_X (Sum.elim (fun _ : U => 1) w) (Sum.inr j))
        (majorParameterRename_degree (fun _ => 1) w
          ((mem_weightedSupportLE_one_iff (A j) (w j)).mpr (hA j)))

theorem majorTranslationJointPolynomial_sub
    (D E : MvPolynomial (U ⊕ B) ℝ) (A : B → MvPolynomial U ℝ) :
    majorTranslationJointPolynomial (D - E) A =
      majorTranslationJointPolynomial D A - majorTranslationJointPolynomial E A := by
  simp only [majorTranslationJointPolynomial_eq_sub_aeval, map_sub]
  abel

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.FrequencyProjectionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem frequency_projection_error_bound {p v M : ℝ} (hp : 0 ≤ p)
    (hM : M ≤ Real.exp v) :
    2 * Real.exp p * Real.exp (-(2 * p + 8)) + M * Real.exp (-(p + v + 8)) ≤
      Real.exp (-p) / 2 := by
  have parameterNonneg := hp
  have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hinv : Real.exp (-8 : ℝ) ≤ 1 / 8 := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h8
  have hfirst : 2 * Real.exp p * Real.exp (-(2 * p + 8)) =
      2 * Real.exp (-p) * Real.exp (-8) := by
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hsecond : Real.exp v * Real.exp (-(p + v + 8)) = Real.exp (-p) * Real.exp (-8) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hbound := mul_le_mul_of_nonneg_right hM (Real.exp_nonneg (-(p + v + 8)))
  rw [hsecond] at hbound
  rw [hfirst]
  have hsmall := mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg (-p))
  linarith [parameterNonneg, Real.exp_pos (-p)]

theorem frequency_code_count_bound {p v : ℝ} {D M : ℕ}
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hD : (D : ℝ) ≤ p) (hM : (M : ℝ) ≤ Real.exp v) :
    ((M : ℝ) + 1) ^ D ≤ Real.exp (p * (v + 1)) := by
  have parameterNonneg := hp
  have hbase : (M : ℝ) + 1 ≤ Real.exp (v + 1) := by
    simpa only [add_zero] using add_le_exp_add_one hv (le_refl (0 : ℝ)) hM
      (by simp : (1 : ℝ) ≤ Real.exp 0)
  calc
    _ ≤ (Real.exp (v + 1)) ^ D := pow_le_pow_left₀ (by positivity) hbase D
    _ = Real.exp ((D : ℝ) * (v + 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hD (by linarith [parameterNonneg]))

theorem mass_div_frequency_count {mass p v R : ℝ} {D M : ℕ}
    (hmass : 0 ≤ mass) (hp : 0 ≤ p) (hv : 0 ≤ v) (hD : (D : ℝ) ≤ p)
    (hM : (M : ℝ) ≤ Real.exp v) (hR : p * (v + 1) ≤ R) :
    mass * Real.exp (-R) ≤ mass / ((M : ℝ) + 1) ^ D := by
  have hden := (frequency_code_count_bound hp hv hD hM).trans (Real.exp_le_exp.mpr hR)
  have hi : Real.exp (-R) ≤ 1 / ((M : ℝ) + 1) ^ D := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hden
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hi hmass

end Erdos3

end

end OAI
end

