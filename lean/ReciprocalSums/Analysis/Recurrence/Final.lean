import ReciprocalSums.Analysis.Recurrence.Obstruction
import ReciprocalSums.Analysis.Nilmanifolds.Assembly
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


theorem density_pos {H : ℕ} (hl : 2 ≤ Real.log H) (L : ℝ) : 0 < density L H := by
  have hx : 0 < Real.log H := by linarith
  unfold density
  positivity

/-- Scale of any pair supplied by a crowded exceptional layer. -/
theorem support (r A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ j n : ℕ,
      cut H < 2^(j+1) → cut H < H / 2^j →
      density (loss r A (power r) H) H / 2 * (2:ℝ)^j < n →
      R H ≤ (n:ℝ) ∧ R H ≤ ((H/2^j:ℕ):ℝ) ∧
      density (loss r A (power r) H) H / 4 * H ≤ (n:ℝ) * ((H/2^j:ℕ):ℝ) := by
  filter_upwards [R_eight,dominates 0 2,log_eventually 4,loss_exp r A (power r)]
    with H h8 h2 hl he
  simp only [pow_zero,mul_one] at h2
  intro j n hj hn hw
  let M := (2:ℝ)^j
  let N := H / 2^j
  let L := loss r A (power r) H
  let δ := density L H
  have hp := Rpos H
  have hc : (R H)^2 ≤ (cut H:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    rw [←pow_mul]
    exact h8.trans (by exact_mod_cast (lt_succ_sqrt_sqrt_pow_four H).le)
  have hM : (R H)^2 ≤ 2*M := by
    apply hc.trans
    rw [pow_succ'] at hj
    unfold M
    exact_mod_cast hj.le
  have hN : R H ≤ (N:ℝ) := by
    exact (show R H ≤ (R H)^2 by nlinarith).trans (hc.trans (Nat.cast_le.mpr hn.le))
  have hx : 0 < Real.log H := by linarith
  have hd : 0 < δ := density_pos (by linarith) _
  have hd' : 4 / R H ≤ δ := by
    have ht : (12288:ℝ) ≤ (Real.log H)^13 :=
      (by norm_num : (12288:ℝ) ≤ 4^13).trans (pow_le_pow_left₀ (by norm_num) hl 13)
    have hn' := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / Real.sqrt (R H)) he 2
    rw [div_pow,Real.sq_sqrt hp.le,one_pow] at hn'
    unfold δ density L
    exact le_trans (le_of_eq (by ring))
      (div_le_div_of_nonneg_right (mul_le_mul ht hn' (by positivity) (by positivity))
        (by norm_num : (0:ℝ) ≤ 3072))
  refine ⟨?_,hN,?_⟩
  · calc
      R H = (4/R H)/2*((R H)^2/2) := by field_simp; norm_num
      _ ≤ δ/2*M := mul_le_mul (by linarith only [hd']) (by linarith only [hM])
        (by positivity) (by positivity)
      _ ≤ _ := hw.le
  · have hMN : (H:ℝ) ≤ 2*M*(N:ℝ) := by
      have hp' : 0 < 2^j := by positivity
      have hlt : H < (N+1)*2^j := by
        apply (Nat.div_lt_iff_lt_mul hp').mp
        exact Nat.lt_succ_self N
      have hN' : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hn
      have ht : H ≤ 2*2^j*N := hlt.le.trans ((Nat.mul_le_mul_right (2^j)
        (show N+1 ≤ 2*N by omega)).trans_eq (by ring))
      unfold M
      exact_mod_cast ht
    calc
      _ ≤ δ/4*(2*M*(N:ℝ)) := mul_le_mul_of_nonneg_left hMN (by positivity)
      _ = δ/2*M*(N:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hw.le (Nat.cast_nonneg _)

def SparseCase {r H : ℕ} (A : ℕ) (hr : Need r) (w : ℕ → ℂ) : Prop :=
  let U := cut H
  ∃ (b : ℕ → ℕ → ℂ), ReciprocalSums.Analysis.CorrelationEstimates.Rows H U U b ∧
    ∃ (g : ZMod (6*H+1) → ℂ) (M : NativeCyclicModel r (6*H+1) (loss r A (power r) H) g)
      (η : M.L →ₗ[ℚ] ℚ), Vert M.test η ∧ Matches H U (ReciprocalSums.Analysis.CorrelationEstimates.rest w b) (seq M.test) ∧
      ‖ReciprocalSums.Analysis.CorrelationEstimates.main H U U w b‖ ≤ 11 * cost r A (power r) H / 64 ∧
      (aggregate H (exceptions (H:=H) A hr M η) ≤ limit (loss r A (power r) H) H ∨
        ¬ Obstruction (H:=H) A hr M η)

def SparseInput : Prop :=
  ∀ r : ℕ, ∀ hr : Need r, ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ g ∈ vertical r (6*H+1) (loss r A (power r) H),
      Oscillates H (loss r A (power r) H) g → ¬ Small (A:=A) hr g →
      SparseCase (H:=H) A hr (against g) ∨
      ∃ U V : ℕ, V ≤ H.sqrt ∧ H ≤ V^4 ∧ ∃ G : Plan H V, legal G U ∧
        ‖fixedMain H U V (against g)‖ + fluctuation G U (against g) ≤ cost r A (power r) H / 4

theorem to_strict (h : SparseInput) : StrictInput := by
  intro r hr A
  filter_upwards [h r hr A,log_eventually 2,eventually_ge_atTop 1] with H hi hl hh
  intro g hg ho hn
  rcases hi g hg ho hn with hs | hp
  · left
    obtain ⟨b,hb,t,M,η,hv,hm,hmain,he⟩ := hs
    refine ⟨b,hb,t,M,η,hv,hm,?_⟩
    have hcost : strictSum (H:=H) A hr M η ≤ cost r A (power r) H / 16 := by
      rcases he with he|he
      · exact strict_of_aggregate A hr M η hh hl he
      · exact le_of_not_gt (fun hx => he (strict_overflow (H:=H) A hr M η hh hl hx))
    linarith only [hcost,hmain]
  · exact Or.inr hp

theorem full_sparse (geo : ReciprocalSums.Analysis.Nilmanifolds.Gap) (h : SparseInput) : ReciprocalSums.IntegerRepresentation.Full :=
  ReciprocalSums.Analysis.Nilmanifolds.full geo (to_strict h)

end ReciprocalSums.StrictRecurrence
