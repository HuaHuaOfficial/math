import ReciprocalSums.NumberFields.Compare
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.DegreeOne Filter
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {K N L A B C a b X M z D P q : ℕ} {t η : ℚ} {H : ℝ}
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
variable {r : Fin 4 → Plane} {d : Fin 4 → ℕ}
variable {u v : Fin 4 → ℤ → ℝ}

/-! The gap parameter is selected from fixed sieve bounds before the
    Gowers saving, the cutoff and the individual X are specified. -/

theorem gap_of_pow (hX : 1 < X) (hz : 1 < z) (hq : 8 ≤ q)
    (hpow : X^(q-2) < z^q) :
    ((X:ℝ)^2) ^ ((1:ℝ)/2 - 2*(1/(2*(q:ℝ)))) ≤ z := by
  have hx : (1:ℝ)<X := by exact_mod_cast hX
  have hx0 : (0:ℝ)<X := by linarith
  have hz0 : (0:ℝ)<z := by exact_mod_cast (show (0:ℕ)<z by omega)
  have hq0 : (0:ℝ)<q := by exact_mod_cast (show (0:ℕ)<q by omega)
  have hb := Real.log_le_log (pow_pos hx0 (q-2))
    (show (X:ℝ)^(q-2) ≤ (z:ℝ)^q by exact_mod_cast hpow.le)
  rw [Real.log_pow,Real.log_pow,Nat.cast_sub (show 2 ≤ q by omega),Nat.cast_ofNat] at hb
  rw [← Real.log_le_log_iff (by positivity) hz0,Real.log_rpow (by positivity),
      Real.log_pow,Nat.cast_ofNat]
  apply le_of_mul_le_mul_left _ hq0
  convert hb using 1
  field_simp

theorem norm_cut_sqrt (e : ZBasis (𝓞 E)) (hX : 1 < X) :
    (((normCut e X).sqrt+1:ℕ):ℝ) ≤
      ((normConstant e:ℝ)+1) * ((X:ℝ)^2) ^ ((1:ℝ)/2) := by
  have ha : normCut e X ≤ (normConstant e * X)^2 := by
    unfold normCut
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hs := Nat.sqrt_le_sqrt ha
  rw [pow_two,Nat.sqrt_eq] at hs
  rw [← Real.sqrt_eq_rpow,Real.sqrt_sq (by positivity)]
  have he := Nat.add_le_add hs hX.le
  rw [add_mul,one_mul]
  exact_mod_cast he

theorem tail_cost (hE : Module.finrank ℚ E = 2) (e : ZBasis (𝓞 E))
    (hX : 1 < X) (hz : 1 < z) (hq : 8 ≤ q)
    (hpow : X^(q-2) < z^q) (W : Ideal (𝓞 E) → ℂ)
    (hlog : (Real.log 2 + Real.log ((normConstant e:ℝ)+1)) * q ≤ 2 * Real.log X) :
    semiMass (normCut e X) z W ≤ (256/3 / (q:ℝ)) * semiPeak (normCut e X) z W := by
  have hx : (1:ℝ)<X := by exact_mod_cast hX
  have hx1 := Real.log_pos hx
  have hq' : (8:ℝ)≤q := by exact_mod_cast hq
  have hq0 : (0:ℝ)<q := by linarith
  refine (quadratic_semiMass hE _ _ W ((X:ℝ)^2) ((normConstant e:ℝ)+1) (1/(2*(q:ℝ)))
    (one_lt_pow₀ hx (by decide)) (by simp) (by positivity) (by field_simp; linarith)
    (gap_of_pow hX hz hq hpow) (norm_cut_sqrt e hX)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (peak_nonneg _ _)
  rw [Real.log_pow,Nat.cast_ofNat]
  field_simp
  linarith

theorem choose_gap {V C₁ : ℝ} (hv : 0 < V) :
    ∃ q : ℕ, 8 ≤ q ∧ (256/3 / (q:ℝ)) * C₁ ≤ V / 108 := by
  obtain ⟨q,hq⟩ := exists_nat_gt (256 * 36 * C₁ / V)
  refine ⟨q+8,by omega,?_⟩
  have hq' := (div_lt_iff₀ hv).mp hq
  push_cast
  have he : (0:ℝ) < q+8 := by positivity
  field_simp
  linarith

theorem log_eventually (L : ℝ) :
    ∀ᶠ X : ℕ in atTop, L < Real.log X :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_gt_atTop L)

theorem save_tail (q X : ℕ) (V C₁ A₁ T : ℝ)
    (hx : 1 < X) (hlog : 432 < V * Real.log X)
    (hU : (256/3 / (q:ℝ)) * C₁ ≤ V / 108)
    (hM : V*(X:ℝ)^2/18 ≤ 3 * Real.log X * (Real.log X ^ 2)^4 * A₁)
    (hs : T ≤ (256/3 / (q:ℝ)) * (C₁*(X:ℝ)^2 / (Real.log X)^9)) :
    T < A₁ - 4*((X:ℝ)^2/(Real.log X)^10) := by
  have hx0 : (1:ℝ)<X := by exact_mod_cast hx
  have hl := Real.log_pos hx0
  have ht : T * (Real.log X)^9 ≤ V/108 * (X:ℝ)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hU (sq_nonneg (X:ℝ)))
    rw [mul_assoc,← le_div_iff₀ (pow_pos hl 9),mul_div_assoc]
    exact hs
  have hb := mul_lt_mul_of_pos_right hlog (by positivity : (0:ℝ)<(X:ℝ)^2)
  rw [lt_sub_iff_add_lt]
  field_simp
  nlinarith only [hb,mul_le_mul_of_nonneg_left ht hl.le,
    mul_le_mul_of_nonneg_left hM hl.le]

end ReciprocalSums.PrimesInNumberFields
