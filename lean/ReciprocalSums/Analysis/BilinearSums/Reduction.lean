import ReciprocalSums.Analysis.BilinearSums.Bilinear
open Finset Filter ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.MeanValues.Lattice
open scoped Classical
noncomputable section
namespace ReciprocalSums.Analysis.BilinearSums
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The remaining test can be chosen after removing an interval-periodic part.
Scaling by two allows subtraction of two unit-bounded functions. -/
def TypeInput (T : ℕ → Family) : Prop :=
  ∀ r : ℕ, Need r → ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ g ∈ T r (6*H+1) (loss r A (exponent r (T r)) H),
    Oscillates H (loss r A (exponent r (T r)) H) g →
    ∃ (J : ℕ) (p : Fin J → Piece H), (∑ j, ((p j).q:ℝ)) ≤ Real.sqrt (R H) ∧
    ∃ (w : ℕ → ℂ) (U V : ℕ), V ≤ H.sqrt ∧
      (∀ n ∈ Ioc 0 H, ‖w n‖ ≤ 1 ∧ against g n - approxSum p n = 2*w n) ∧
      bill H U V w ≤ cost r A (exponent r (T r)) H / 8

theorem local_of_types {T : ℕ → Family} (h : TypeInput T) : LocalInput T := by
  intro r hr A
  let C := exponent r (T r)
  filter_upwards [cheap r A C,charge,room r A C,dominates 0 1,h r hr A,
    eventually_ge_atTop 1] with H hc hv hs hR hh hH
  intro g hg
  by_cases he : Oscillates H (loss r A C H) g
  · obtain ⟨J,p,hp,w,U,V,hv',hw,hb⟩ := hh g hg he
    refine ⟨J,p,hp,?_⟩
    have heq : pair H (against g - approxSum p) = 2 * pair H w := by
      unfold pair
      rw [Finset.mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [Pi.sub_apply,(hw n hn).2,mul_assoc]
    have hpair := hv w (fun n hn => (hw n hn).1) U V hv'
    simp only [pow_zero,mul_one] at hR
    have hr0 := Rpos H
    have hsmall : (H:ℝ)/R H ≤ (H:ℝ)/Real.sqrt (R H) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.sqrt_le_iff.mpr ⟨hr0.le,by nlinarith⟩)
    have hpos : 0 < (H:ℝ)/Real.sqrt (R H) := by positivity
    rw [heq,norm_mul,Complex.norm_ofNat]
    change bill H U V w ≤ cost r A C H / 8 at hb
    change _ < cost r A C H / 2
    linarith only [hb,hpair,hsmall,hpos,hs]
  · unfold Oscillates at he
    push Not at he
    obtain ⟨J,p,hp,he⟩ := he
    exact ⟨J,p,hp,hc _ he⟩

theorem full_types (ct : G5.CTSk.Corollary13ii) (T : ℕ → Family)
    (hi : ∀ r : ℕ, 1 ≤ r → ∃ C : ℕ, 2 ≤ C ∧ Inverse r C (T r))
    (ht : ∀ r, Bounded (T r)) (h : TypeInput T) : ReciprocalSums.IntegerRepresentation.Full :=
  full_local ct T hi ht (local_of_types h)

end ReciprocalSums.Analysis.BilinearSums
