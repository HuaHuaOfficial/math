import ReciprocalSums.Analysis.Recurrence.Final
open ReciprocalSums.Analysis.DyadicTails ReciprocalSums.Analysis.Nilmanifolds Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open scoped Classical TensorProduct
noncomputable section
namespace ReciprocalSums.StrictRecurrence
set_option autoImplicit false
set_option maxHeartbeats 2000000
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff


/-- Only ordinary progression prefixes, with the ReciprocalSums.Analysis.BilinearSums Type I prices. -/
def prefixBill (H : ℕ) (b : ℕ → ℝ) :=
  let U := cut H
  2*Real.log H*(∑ d ∈ Ioc 0 (min U H), b d) +
    Real.log H*(∑ d ∈ Ioc 0 (min (U*U) H), b d) +
    (Real.log H)^8*(∑ d ∈ Icc 1 (ReciprocalSums.Analysis.BilinearSums.depth H), b d)

/-- Any globally subtracted periodic component in the ReciprocalSums.Analysis.CorrelationEstimates budget is allowed. -/
theorem periodic_main (r A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (w : ℕ → ℂ) (J : ℕ) (t : Fin J → Piece H),
    (∑ i, ((t i).q:ℝ)) ≤ Real.sqrt (R (cut H)) →
    (∀ n ∈ Ioc 0 H, ‖approxSum t n‖ ≤ 1) →
    (∀ n ∈ Ioc 0 H, ‖(w - approxSum t) n‖ ≤ 1) →
    ∀ b : ℕ → ℝ, PrefixMajorant H (w - approxSum t) b →
    prefixBill H b ≤ cost r A (power r) H / 64 →
    ‖ReciprocalSums.Analysis.CorrelationEstimates.main H (cut H) (cut H) w (ReciprocalSums.Analysis.CorrelationEstimates.liftRows (approxSum t))‖ ≤
      11 * cost r A (power r) H / 64 := by
  filter_upwards [ReciprocalSums.Analysis.CorrelationEstimates.drift,ReciprocalSums.Analysis.CorrelationEstimates.allowance_rows r A,charge_plain,loss_exp r A (power r),
    log_eventually 672,dominates 0 1,eventually_ge_atTop 4] with H hd ha hc he hl hR hh
  intro w J t hq hu hw b hp hb
  obtain ⟨_,hv,h4⟩ := cut_ok hh
  have hU : 1 ≤ cut H := by unfold cut; omega
  have hmain := hd (cut H) (cut H) J h4 hv t hq hu
  have hrow := ha _ hU h4
  have hplain := hc _ b hw hp (cut H) (cut H)
  simp only [pow_zero,mul_one] at hR
  have hr0 := Rpos H
  have hsmall : (H:ℝ)/R H ≤ (H:ℝ)/Real.sqrt (R H) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.sqrt_le_iff.mpr ⟨hr0.le,by nlinarith⟩)
  have hpow : 672 ≤ (Real.log H)^10 := hl.trans (le_self_pow₀ (by linarith) (by decide))
  have hn : (H:ℝ) ≤ ((6*H+1:ℕ):ℝ) := by exact_mod_cast (show H ≤ 6*H+1 by omega)
  have hx : 672*((H:ℝ)/Real.sqrt (R H)) ≤ cost r A (power r) H := by
    refine le_trans ?_ (mul_le_mul (mul_le_mul hn hpow (by norm_num) (by positivity)) he
      (by positivity) (by positivity))
    exact le_of_eq (by ring)
  have hm := (ReciprocalSums.Analysis.CorrelationEstimates.stable H (cut H) (cut H) (w - approxSum t) (approxSum t)).2
  rw [sub_add_cancel] at hm
  rw [hm]
  apply (norm_add_le _ _).trans
  unfold ReciprocalSums.Analysis.BilinearSums.bill ReciprocalSums.Analysis.BilinearSums.plain at hplain
  unfold prefixBill at hb
  linarith only [hb,hmain,hrow,hplain,hsmall,hx]

/-- No arithmetic weights appear in the estimates requested here. -/
def PrefixCase {r H : ℕ} (A : ℕ) (hr : Need r) (w : ℕ → ℂ) : Prop :=
  ∃ (J : ℕ) (t : Fin J → Piece H),
    (∑ i, ((t i).q:ℝ)) ≤ Real.sqrt (R (cut H)) ∧
    (∀ n ∈ Ioc 0 H, ‖approxSum t n‖ ≤ 1) ∧
    ∃ (g : ZMod (6*H+1) → ℂ) (M : NativeCyclicModel r (6*H+1) (loss r A (power r) H) g)
      (η : M.L →ₗ[ℚ] ℚ) (b : ℕ → ℝ),
      Vert M.test η ∧ (∀ n ∈ Ioc 0 H, (w - approxSum t) n = seq M.test n) ∧
      PrefixMajorant H (seq M.test) b ∧ prefixBill H b ≤ cost r A (power r) H / 64 ∧
      ¬ Obstruction (H:=H) A hr M η

theorem sparse_of_prefix {r : ℕ} (A : ℕ) (hr : Need r) :
    ∀ᶠ H : ℕ in atTop, ∀ w : ℕ → ℂ,
      PrefixCase (H:=H) A hr w → SparseCase (H:=H) A hr w := by
  filter_upwards [periodic_main r A] with H h
  rintro w ⟨J,t,hq,hu,g,M,η,b,hv,he,hp,hb,hno⟩
  have hw : ∀ n ∈ Ioc 0 H, ‖(w - approxSum t) n‖ ≤ 1 := by
    intro n hn
    rw [he n hn]
    exact unit_bound M.norm _
  have ht : PrefixMajorant H (w - approxSum t) b := by
    intro d hd s hs
    apply le_trans _ (hp d hd s hs)
    refine le_of_eq (congrArg norm (sum_congr rfl fun n hn => he _ ?_))
    have hpos := (mem_Ioc.mp hn).1
    have hle := (Nat.le_div_iff_mul_le hd).mp ((mem_Ioc.mp hn).2.trans hs)
    exact mem_Ioc.mpr ⟨by positivity,by rwa [Nat.mul_comm]⟩
  have hU : 1 ≤ cut H := by unfold cut; omega
  refine ⟨_,ReciprocalSums.Analysis.CorrelationEstimates.admissible hU t hq hu,g,M,η,hv,?_,h _ J t hq hu hw b ht hb,Or.inr hno⟩
  intro m n hm hn hmn
  exact he _ (mem_Ioc.mpr ⟨Nat.mul_pos (by omega) (by omega),hmn⟩)

def PrefixInput : Prop :=
  ∀ r : ℕ, ∀ hr : Need r, ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ g ∈ vertical r (6*H+1) (loss r A (power r) H),
      Oscillates H (loss r A (power r) H) g → ¬ Small (A:=A) hr g →
      PrefixCase (H:=H) A hr (against g) ∨
      ∃ U V : ℕ, V ≤ H.sqrt ∧ H ≤ V^4 ∧ ∃ G : Plan H V, legal G U ∧
        ‖fixedMain H U V (against g)‖ + fluctuation G U (against g) ≤ cost r A (power r) H / 4

theorem sparse_of_prefix_input (h : PrefixInput) : SparseInput := by
  intro r hr A
  filter_upwards [sparse_of_prefix A hr,h r hr A] with H hs hi
  intro g hg ho hn
  exact (hi g hg ho hn).imp (hs _) id

theorem full_prefix (geo : ReciprocalSums.Analysis.Nilmanifolds.Gap) (h : PrefixInput) : ReciprocalSums.IntegerRepresentation.Full :=
  full_sparse geo (sparse_of_prefix_input h)

end ReciprocalSums.StrictRecurrence
