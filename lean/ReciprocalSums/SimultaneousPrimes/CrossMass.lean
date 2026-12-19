import ReciprocalSums.SimultaneousPrimes.CrossFees
import ReciprocalSums.NumberFields.Gap

/-! One cutoff z has to work simultaneously for all six changes of weight.
The choice order is fixed: e,D,T,W,C₁ first, then q, P, then X, and
the actual support, row gates and prime tuple ledger last. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
noncomputable section
namespace ReciprocalSums.CrossKai
open ReciprocalSums.Transference ReciprocalSums.Count
open ReciprocalSums.PrimesInNumberFields (scale)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

variable {E : Type} [Field E] [NumberField E]

theorem save_tail (q X : ℕ) (V C₁ A₁ T : ℝ)
    (hx : 1 < X) (hlog : 648 < V * Real.log X)
    (hU : (256/3 / (q:ℝ)) * C₁ ≤ V / 108)
    (hM : V*(X:ℝ)^2/18 ≤ 3 * Real.log X * (Real.log X ^ 2)^6 * A₁)
    (hs : T ≤ (256/3 / (q:ℝ)) * (C₁*(X:ℝ)^2 / (Real.log X)^13)) :
    T < A₁ - 6*((X:ℝ)^2/(Real.log X)^14) := by
  have hx0 : (1:ℝ)<X := by exact_mod_cast hx
  have hl := Real.log_pos hx0
  have ht : T * (Real.log X)^13 ≤ V/108 * (X:ℝ)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hU (sq_nonneg (X:ℝ)))
    rw [mul_assoc,← le_div_iff₀ (pow_pos hl 13),mul_div_assoc]
    exact hs
  have hb := mul_lt_mul_of_pos_right hlog (by positivity : (0:ℝ)<(X:ℝ)^2)
  rw [lt_sub_iff_add_lt]
  field_simp
  nlinarith only [hb,mul_le_mul_of_nonneg_left ht hl.le,
    mul_le_mul_of_nonneg_left hM hl.le]

theorem mass_at_common_scale (e : ZBasis (𝓞 E)) (hE : Module.finrank ℚ E = 2)
    (D T : ℕ) (W C₁ : ℝ) (hW : 0 < W) :
    ∃ q : ℕ, 8 ≤ q ∧ ∃ P : ℕ, ∀ᶠ X : ℕ in atTop,
      ∀ (S : Finset (𝓞 E)) (c : Ideal (𝓞 E)) (r : Fin 6 → Plane)
        (d : Fin 6 → ℕ) (g : Fin 6 → ℤ → Prop) (Q R : Finset ℕ)
        (w : ℝ) (J F₀ : ℕ → ℝ) (Ω : Finset (Ideal (𝓞 E) × 𝓞 E)),
      c ≠ 0 → Ideal.absNorm c ≤ T →
      SixControl e c S r (fine d g X) (broad d g X R) D X q P →
      PrimeInput J e r d g c S (normCut e X) Q R (scale X) (W*(X:ℝ)^2) w F₀ Ω →
      FibreCap e S c r d g X q C₁ →
      ∃ z : ℕ, semiMass (normCut e X) z (targetWeight S (block e r (fine d g X)) c) <
        (total (normCut e X) z S c (block e r (fine d g X))).re := by
  obtain ⟨q,hq,hgap⟩ := ReciprocalSums.PrimesInNumberFields.choose_gap (C₁:=C₁) hW
  obtain ⟨P,hcmp⟩ := common_comparison e hE D T 14 (q:=q) (by omega)
  have ht := ReciprocalSums.PrimesInNumberFields.log_eventually ((Real.log 2 + Real.log ((normConstant e:ℝ)+1))*q)
  have hm := ReciprocalSums.PrimesInNumberFields.log_eventually (648/W)
  refine ⟨q,hq,P,?_⟩
  filter_upwards [hcmp,ht,hm,eventually_ge_atTop (normConstant e),
    eventually_gt_atTop 1] with X hcmp' hlog hmain hlarge hX
  obtain ⟨z,hz,hzx,hpow,hcomp⟩ := hcmp'
  intro S c r d g Q R w J F₀ Ω hc hT hsix hprime hcap
  have h1 := hcomp S c hc hT r (fine d g X) (broad d g X R) hsix
  have h2 := model_lower hprime hX (normCut_upper e hlarge) z
  have h3 := (ReciprocalSums.PrimesInNumberFields.tail_cost hE e hX hz hq hpow
    (targetWeight S (block e r (fine d g X)) c) (by
      linarith [Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX)])).trans
    (mul_le_mul_of_nonneg_left (hcap z hz hzx hpow) (by positivity))
  have hg : 648 < W * Real.log X := by
    rw [mul_comm]
    exact (div_lt_iff₀ hW).mp hmain
  exact ⟨z,(save_tail q X W C₁ _ _ hX hg hgap h2 h3).trans_le h1⟩

end ReciprocalSums.CrossKai
