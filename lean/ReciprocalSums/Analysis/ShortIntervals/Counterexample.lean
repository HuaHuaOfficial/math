import ReciprocalSums.Analysis.ShortIntervals.Count

/-!
# Representation-Independent Obstruction to `ReciprocalSums.Analysis.ShortIntervals.Small` / `ReciprocalSums.Analysis.ShortIntervals.Counting`
# and a Repaired Residual Counting Criterion


-/

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums Finset Filter
open scoped Classical TensorProduct BigOperators

noncomputable section
namespace ReciprocalSums.Analysis.ShortIntervals
set_option autoImplicit false
set_option maxHeartbeats 2000000

attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

/-! ## Part 1: Representation-independent necessary condition for `ReciprocalSums.Analysis.ShortIntervals.Small` -/

lemma prefixCost_nonneg {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} (T : Test D) (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ) (p B : ℝ) (H a : ℕ) :
    0 ≤ prefixCost T ω hF η p B H a := by
  have h0 : (0 : ℝ) = boundedCost p B 0 (Factors T ω hF η a 0 B) := by
    unfold boundedCost
    split <;> simp
  rw [h0]
  exact Finset.le_sup'
    (s := range (H / a + 1))
    (fun h => boundedCost p B h (Factors T ω hF η a h B))
    (mem_range.mpr (Nat.succ_pos _))

lemma depth_pos (H : ℕ) : 1 ≤ depth H := by
  unfold depth
  exact Nat.one_le_pow _ _ (ReciprocalSums.FourierEstimates.one_upper H)

/-- Representation-independent necessary condition for `ReciprocalSums.Analysis.ShortIntervals.Small`:
for any dilation `d ∈ [1, depth H]` and any prefix length `t ≤ H / d`,
`(log H)^8 * ‖∑_{m=1}^t g(d * m)‖ ≤ cost r A (power r) H / 4`,
independent of the chosen model `M`, filtration weights `ω`, vertical frequency `η`,
budget `p`, or Vaughan cutoffs `U, V`. -/
theorem small_dilated_prefix_bound {r A H : ℕ} (hr : Need r) (hH : 1 ≤ H)
    {g : ZMod (6 * H + 1) → ℂ} (hs : Small (A := A) hr g)
    {d t : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ depth H) (ht : t ≤ H / d) :
    (Real.log H) ^ 8 * ‖∑ m ∈ Ioc 0 t, g ((d * m : ℕ) : ZMod (6 * H + 1))‖ ≤
      cost r A (power r) H / 4 := by
  obtain ⟨M, ω, hf, η, p, U, V, hp, hp', _hV, hη, hv, htot⟩ := hs
  let B : ℝ := (p + Iexp r hr) ^ Iexp r hr
  let b : ℕ → ℝ := prefixCost M.test ω hf η p B H
  let e : ℕ → ℝ := pairCost M.test η p ((p + IIexp r hr) ^ IIexp r hr) H U V
  have hlog : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH)
  have hb_nonneg : ∀ k, 0 ≤ b k := fun k => prefixCost_nonneg M.test ω hf η p B H k
  have hd_spec : TranslatedStepDropSpec.{0, 0} r (Iexp r hr) :=
    (Nat.find_spec (exists_translated_step_drop.{0, 0} r (ReciprocalSums.Analysis.BilinearSums.need_pos hr))).2
  have hpre : PrefixMajorant H (seq M.test) b :=
    prefixes_le hd_spec M.test ω hf η hp (M.complexity.mono hp') M.norm hη hv H
  have hsum_eq :
      (∑ m ∈ Ioc 0 t, g ((d * m : ℕ) : ZMod (6 * H + 1))) =
        ∑ m ∈ Ioc 0 t, seq M.test (d * m) := by
    refine sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ H / d := (mem_Ioc.mp hm).2.trans ht
    have hdm : d * m ≤ H := by
      have := Nat.mul_le_mul_left d hm_le
      exact this.trans (Nat.mul_div_le H d)
    rw [M.eval, M.test.evalCyclic_natCast _ (fun _ => d * m) (fun _ => by omega)]
    rfl
  have hbd : ‖∑ m ∈ Ioc 0 t, g ((d * m : ℕ) : ZMod (6 * H + 1))‖ ≤ b d := by
    rw [hsum_eq]
    exact hpre d (by omega) t ht
  have hterm : b d ≤ ∑ k ∈ Icc 1 (depth H), b k :=
    Finset.single_le_sum (fun k _ => hb_nonneg k) (mem_Icc.mpr ⟨hd1, hd2⟩)
  have h1 : 0 ≤ 2 * Real.log H * (∑ k ∈ Ioc 0 (min U H), b k) :=
    mul_nonneg (mul_nonneg (by norm_num) hlog) (sum_nonneg fun k _ => hb_nonneg k)
  have h2 : 0 ≤ Real.log H * (∑ k ∈ Ioc 0 (min (U * V) H), b k) :=
    mul_nonneg hlog (sum_nonneg fun k _ => hb_nonneg k)
  have h4 : 0 ≤ ∑ j ∈ range (Nat.log 2 H + 1),
      Real.sqrt ((↑(2 ^ (j + 1) : ℕ) : ℝ) * (1 + Real.log (2 ^ (j + 1) : ℕ)) ^ 3 *
        ((Real.log H) ^ 2 * e j)) :=
    sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have h3 : (Real.log H) ^ 8 * ‖∑ m ∈ Ioc 0 t, g ((d * m : ℕ) : ZMod (6 * H + 1))‖ ≤
      (Real.log H) ^ 8 * (∑ k ∈ Icc 1 (depth H), b k) :=
    mul_le_mul_of_nonneg_left (hbd.trans hterm) (pow_nonneg hlog 8)
  have htot' : (Real.log H) ^ 8 * (∑ k ∈ Icc 1 (depth H), b k) ≤ total H U V b e := by
    unfold total
    linarith only [h1, h2, h4]
  exact (h3.trans htot').trans htot

/-- Specialization of `small_dilated_prefix_bound` to `d = 1`, `t = H`. -/
theorem small_mean_bound {r A H : ℕ} (hr : Need r) (hH : 1 ≤ H)
    {g : ZMod (6 * H + 1) → ℂ} (hs : Small (A := A) hr g) :
    (Real.log H) ^ 8 * ‖∑ m ∈ Ioc 0 H, g (m : ZMod (6 * H + 1))‖ ≤
      cost r A (power r) H / 4 := by
  simpa using small_dilated_prefix_bound hr hH hs le_rfl (depth_pos H) (by simp)

/-! ## Part 2: Repaired Residual Counting Criterion and Sufficiency for `ReciprocalSums.IntegerRepresentation.Full` -/

/-- Repaired counting criterion allowing:
1. Subtraction of an interval-periodic approximation `approxSum p` with `∑ (p j).q ≤ √(R H)`
   (removing non-zero means and low-period resonant components before Vaughan/Type I-II).
2. Representing the centered residual `w = (against g - approxSum p) / 2` as a finite linear
   combination of vertical niltests `T_k` (each at its own effective step `s_k` with `2 ≤ s_k`
   or `s_k = 1` via a general `PrefixMajorant` / `correlations` bound).

Here we state the clean single-residual-model version with arbitrary effective step `s ≥ 2`
(a finite linear combination version follows identically by triangle inequality and Minkowski). -/
def ResidualSmall {r A H : ℕ} (g : ZMod (6 * H + 1) → ℂ) : Prop :=
  ∃ (J : ℕ) (p : Fin J → Piece H), (∑ j, ((p j).q : ℝ)) ≤ Real.sqrt (R H) ∧
  ∃ (w : ℕ → ℂ) (U V : ℕ) (b e : ℕ → ℝ), V ≤ H.sqrt ∧
    (∀ n ∈ Ioc 0 H, ‖w n‖ ≤ 1 ∧ against g n - approxSum p n = 2 * w n) ∧
    PrefixMajorant H w b ∧
    (∀ j, correlations H U V j w ≤ e j) ∧
    total H U V b e ≤ cost r A (power r) H / 32

def ResidualCounting : Prop :=
  ∀ r : ℕ, Need r → ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ g ∈ vertical r (6 * H + 1) (loss r A (power r) H),
      Oscillates H (loss r A (power r) H) g → ResidualSmall (r := r) (A := A) g

/-- Sufficiency of `ResidualCounting` for `ReciprocalSums.Analysis.BilinearSums.PlainInput vertical`. -/
theorem plain_of_residual_counting (h : ResidualCounting) : ReciprocalSums.Analysis.BilinearSums.PlainInput vertical := by
  intro r hr A
  filter_upwards [h r hr A] with H hh
  intro g hg ho
  obtain ⟨J, p, hp, w, U, V, b, e, hV, hw, hpre, hcorr, htot⟩ := hh g hg ho
  refine ⟨J, p, hp, w, U, V, b, hV, hw, hpre, ?_⟩
  exact (total_bounds H U V w b e hcorr).trans htot

/-- Sufficiency of `ResidualCounting` + `CTSk.Corollary13ii` for `ReciprocalSums.IntegerRepresentation.Full`. -/
theorem full_residual_counting (ct : G5.CTSk.Corollary13ii) (h : ResidualCounting) :
    ReciprocalSums.IntegerRepresentation.Full :=
  full_plain_vertical ct (plain_of_residual_counting h)

end ReciprocalSums.Analysis.ShortIntervals
