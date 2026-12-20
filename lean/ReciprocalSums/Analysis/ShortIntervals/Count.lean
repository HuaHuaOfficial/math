import ReciprocalSums.Analysis.ShortIntervals.Mass
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums Finset Filter
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.ShortIntervals
set_option autoImplicit false
set_option maxHeartbeats 2000000
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

def power (r : ℕ) := exponent r (vertical r)

theorem order_ge {r : ℕ} (hr : Need r) : 2 ≤ r := by
  rcases hr with rfl | ⟨q,_,rfl⟩
  · decide
  · have := ReciprocalSums.FourierEstimates.response_min q
    omega

def Iexp (r : ℕ) (hr : Need r) :=
  Nat.find (exists_translated_step_drop.{0,0} r (ReciprocalSums.Analysis.BilinearSums.need_pos hr))
def IIexp (r : ℕ) (hr : Need r) :=
  Nat.find (correlations_le r (order_ge hr))

/-- A sufficient counting criterion for a particular vertical model.
When the top frequency is zero this criterion may be expensive. -/
def Small {r A H : ℕ} (hr : Need r) (g : ZMod (6*H+1) → ℂ) : Prop :=
  ∃ M : NativeCyclicModel r (6*H+1) (loss r A (power r) H) g,
    ∃ (ω : Fin M.dim → ℕ)
      (hf : ∀ j, M.model.filtration.layer j = Submodule.span ℚ (M.model.basis '' {i | j ≤ ω i}))
      (η : M.L →ₗ[ℚ] ℚ) (p : ℝ) (U V : ℕ),
      2 ≤ p ∧ loss r A (power r) H ≤ p ∧ V ≤ H.sqrt ∧
      (∀ i, rationalLogHeight (η (M.model.basis i)) ≤ p) ∧ Vert M.test η ∧
      total H U V
        (prefixCost M.test ω hf η p ((p+Iexp r hr)^Iexp r hr) H)
        (pairCost M.test η p ((p+IIexp r hr)^IIexp r hr) H U V) ≤ cost r A (power r) H / 4

theorem small_saving {r : ℕ} (hr : Need r) (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ g : ZMod (6*H+1) → ℂ, Small (A:=A) hr g →
      ‖pair H (against g)‖ < cost r A (power r) H / 2 := by
  filter_upwards [charge,charge_plain,room r A (power r),dominates 0 1,
    eventually_ge_atTop 1] with H h1 h2 hroom hR hH
  intro g hg
  obtain ⟨M,ω,hf,η,p,U,V,hp,hp',hV,hη,hv,hs⟩ := hg
  have ht := M.complexity.mono hp'
  have hd : TranslatedStepDropSpec.{0,0} r (Iexp r hr) :=
    (Nat.find_spec (exists_translated_step_drop.{0,0} r (ReciprocalSums.Analysis.BilinearSums.need_pos hr))).2
  have hpre := prefixes_le hd M.test ω hf η hp ht M.norm hη hv H
  have hpairs := (Nat.find_spec (correlations_le r (order_ge hr))).2
    M.test η hp ht M.norm hv H U V
  have hw : ∀ n ∈ Ioc 0 H, ‖seq M.test n‖ ≤ 1 := fun n _ => unit_bound M.norm n
  have hc := h1 _ hw U V hV
  have hb := h2 _ _ hw hpre U V
  have hbound := (total_bounds H U V _ _ _ hpairs).trans hs
  rw [link g M.test M.eval]
  simp only [pow_zero,mul_one] at hR
  have hr0 := Rpos H
  have he : (H:ℝ)/R H ≤ (H:ℝ)/Real.sqrt (R H) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.sqrt_le_iff.mpr ⟨hr0.le,by nlinarith⟩)
  have ht0 : 0 < (H:ℝ)/Real.sqrt (R H) := by positivity
  linarith only [hroom,hc,hb,hbound,he,ht0]

def Counting : Prop :=
  ∀ r : ℕ, ∀ hr : Need r, ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ g ∈ vertical r (6*H+1) (loss r A (power r) H),
      Oscillates H (loss r A (power r) H) g → Small (A:=A) hr g

/-- Retain signed cancellation only for tests failing both cheap criteria. -/
def Remaining : Prop :=
  ∀ r : ℕ, ∀ hr : Need r, ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ g ∈ vertical r (6*H+1) (loss r A (power r) H),
      Oscillates H (loss r A (power r) H) g → ¬ Small (A:=A) hr g →
      ‖pair H (against g)‖ < cost r A (power r) H / 2

theorem full_remaining (ct : G5.CTSk.Corollary13ii) (h : Remaining) : ReciprocalSums.IntegerRepresentation.Full := by
  apply full_vertical ct
  apply osc_local
  intro r hr A
  filter_upwards [h r hr A,small_saving hr A] with H hu he
  intro g hg ho
  by_cases hs : Small (A:=A) hr g
  · exact he g hs
  · exact hu g hg ho hs

theorem full_counting (ct : G5.CTSk.Corollary13ii) (h : Counting) : ReciprocalSums.IntegerRepresentation.Full := by
  apply full_remaining ct
  intro r hr A
  filter_upwards [h r hr A] with H hh
  exact fun g hg ho hn => (hn (hh g hg ho)).elim
end ReciprocalSums.Analysis.ShortIntervals
