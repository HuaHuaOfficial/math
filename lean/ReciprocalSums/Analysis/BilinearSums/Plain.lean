import ReciprocalSums.Analysis.BilinearSums.Divisor
import ReciprocalSums.Analysis.BilinearSums.Reduction
open Finset Filter ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.MeanValues.Lattice OAI.Problem337.Vaughan
open scoped Classical
noncomputable section
namespace ReciprocalSums.Analysis.BilinearSums
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem dilated_eq (H d : ℕ) (hd : 0 < d) (w : ℕ → ℂ) :
    dilated H d w = ∑ b ∈ Ioc 0 (H/d), w (d*b) := by
  rw [dilated,← sum_filter]
  symm
  refine sum_bij (fun b _ => d*b) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b hb
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hb
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by positivity,by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hu⟩,
      dvd_mul_right _ _⟩
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro n hn
    obtain ⟨hn,⟨b,rfl⟩⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact ⟨b,mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left hl, (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm];exact hu)⟩,rfl⟩

def PrefixMajorant (H : ℕ) (w : ℕ → ℂ) (b : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ t ≤ H/d, ‖∑ m ∈ Ioc 0 t, w (d*m)‖ ≤ b d

/-- Only dilation prefixes and correlations on finite multiplication tables. -/
def plain (H U V : ℕ) (w : ℕ → ℂ) (b : ℕ → ℝ) : ℝ :=
  2*Real.log H*(∑ d ∈ Ioc 0 (min U H), b d) +
  Real.log H*(∑ d ∈ Ioc 0 (min (U*V) H), b d) +
  (Real.log H)^8*(∑ d ∈ Icc 1 (depth H), b d) +
  ∑ j ∈ range (Nat.log 2 H + 1), Real.sqrt (energy H U V j w)

theorem charge_plain :
    ∀ᶠ H : ℕ in atTop, ∀ (w : ℕ → ℂ) (b : ℕ → ℝ), (∀ n ∈ Ioc 0 H, ‖w n‖ ≤ 1) →
      PrefixMajorant H w b → ∀ U V : ℕ, bill H U V w ≤ plain H U V w b + 4*((H:ℝ)/R H) := by
  filter_upwards [remove_model] with H hm
  intro w b hw hb U V
  have hi : ‖first H U w‖ ≤ 2*Real.log H*∑ d ∈ Ioc 0 (min U H), b d :=
    first_typeI_sum_bound w H U b (fun d h => hb d (mem_Ioc.mp h).1)
  have hj : ‖second H U V w‖ ≤ Real.log H*∑ d ∈ Ioc 0 (min (U*V) H), b d :=
    second_typeI_sum_bound w H U V b (fun d h => hb d (mem_Ioc.mp h).1 _ le_rfl)
  have hk : (∑ d ∈ Icc 1 (depth H), ‖dilated H d w‖) ≤ ∑ d ∈ Icc 1 (depth H), b d := by
    refine sum_le_sum fun d h => ?_
    have hd := (mem_Icc.mp h).1
    rw [dilated_eq _ _ hd]
    exact hb d hd _ le_rfl
  unfold bill plain
  linarith only [hi,hj,hm w hw,mul_le_mul_of_nonneg_left hk
    (show 0 ≤ (Real.log H)^8 by positivity), norm_sub_le (first H U w) (second H U V w),
    norm_sub_le (first H U w - second H U V w) (model H w)]

def PlainInput (T : ℕ → Family) : Prop :=
  ∀ r : ℕ, Need r → ∀ A : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ g ∈ T r (6*H+1) (loss r A (exponent r (T r)) H),
    Oscillates H (loss r A (exponent r (T r)) H) g →
    ∃ (J : ℕ) (p : Fin J → Piece H), (∑ j, ((p j).q:ℝ)) ≤ Real.sqrt (R H) ∧
    ∃ (w : ℕ → ℂ) (U V : ℕ) (b : ℕ → ℝ), V ≤ H.sqrt ∧
      (∀ n ∈ Ioc 0 H, ‖w n‖ ≤ 1 ∧ against g n - approxSum p n = 2*w n) ∧
      PrefixMajorant H w b ∧ plain H U V w b ≤ cost r A (exponent r (T r)) H / 32

theorem types_of_plain {T : ℕ → Family} (h : PlainInput T) : TypeInput T := by
  intro r hr A
  filter_upwards [charge_plain,room r A (exponent r (T r)),dominates 0 1,h r hr A]
    with H hc hs hR hh
  intro g hg he
  obtain ⟨J,p,hp,w,U,V,b,hv,hw,hb,hsmall⟩ := hh g hg he
  refine ⟨J,p,hp,w,U,V,hv,hw,?_⟩
  simp only [pow_zero,mul_one] at hR
  have hr0 := Rpos H
  have hle : (H:ℝ)/R H ≤ (H:ℝ)/Real.sqrt (R H) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.sqrt_le_iff.mpr ⟨hr0.le,by nlinarith⟩)
  linarith only [hc w b (fun n hn => (hw n hn).1) hb U V,hsmall,hs,hle,
    show 0 ≤ (H:ℝ)/Real.sqrt (R H) by positivity]

theorem full_plain (ct : G5.CTSk.Corollary13ii) (T : ℕ → Family)
    (hi : ∀ r : ℕ, 1 ≤ r → ∃ C : ℕ, 2 ≤ C ∧ Inverse r C (T r))
    (ht : ∀ r, Bounded (T r)) (h : PlainInput T) : ReciprocalSums.IntegerRepresentation.Full :=
  full_types ct T hi ht (types_of_plain h)
end ReciprocalSums.Analysis.BilinearSums
