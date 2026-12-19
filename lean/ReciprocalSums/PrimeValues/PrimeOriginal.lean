import ReciprocalSums.PrimeValues.PrimeScale
import ReciprocalSums.Diophantine.CramerEndpoint

noncomputable section
open Finset Filter ReciprocalSums.MeanValues.Lattice ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.Diophantine.PrimePower
open scoped Classical BigOperators
namespace ReciprocalSums.Diophantine.PrimeProfile
open ReciprocalSums.CramerModel

variable {D X q : ℕ}

def endpointCoeff (D r : ℕ) :=
  (128:ℝ)^(2^(r+1)) * 2^(r+1) * (8*(D:ℝ)+1)^(r+1) * (6*64*(2*D))

theorem endpoint_price (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (hq : 2 ≤ q)
    (r A : ℕ) (hbig : endpointCoeff D r * (Real.log X)^(3*2^(r+1)+3+A) ≤ (q:ℝ)) :
    (2*(4*Real.log X)^3)^(2^(r+1)) * (2:ℝ)^(r+1) * (4*((2*D*X:ℕ):ℝ)+1)^(r+1) *
    (6*(4*Real.log X)^3*((2*D*X:ℕ):ℝ)/q) / (X:ℝ)^(r+2) ≤ 1/(Real.log X)^A := by
  have hX : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hq0 : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have hscale : 4*((2*D*X:ℕ):ℝ)+1 ≤ (8*(D:ℝ)+1)*X := by
    push_cast
    linarith
  have hL : 0 < Real.log X := by linarith
  calc
    _ ≤ (2*(4*Real.log X)^3)^(2^(r+1)) * (2:ℝ)^(r+1) * ((8*(D:ℝ)+1)*X)^(r+1) *
          (6*(4*Real.log X)^3*((2*D*X:ℕ):ℝ)/q) / (X:ℝ)^(r+2) := by gcongr
    _ = endpointCoeff D r * (Real.log X)^(3*2^(r+1)+3) / q := by
      rw [show 2*(4*Real.log X)^3 = 128*(Real.log X)^3 by ring,
        mul_pow (128:ℝ),mul_pow (8*(D:ℝ)+1),pow_add,pow_mul]
      unfold endpointCoeff
      push_cast
      rw [pow_succ (X:ℝ) (r+1)]
      field_simp
      <;> ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      rwa [pow_add _ _ A,←mul_assoc] at hbig

def spanN (D X : ℕ) : ℕ := 2*D*X
def openModel (D X : ℕ) := model (strict (spanN D X))
def fullModel (D X : ℕ) := model (closed (spanN D X))

theorem span_le (hD : 1 ≤ D) (X : ℕ) : X ≤ spanN D X :=
  Nat.le_mul_of_pos_left X (by positivity)

/-- The endpoint discrepancy between p<Q (Leng) and p≤Q (GS) is paid
without silently assuming that exp((log H)^(1/10)) is not a prime. -/
theorem endpoint_rapid (D r : ℕ) (hD : 1 ≤ D) :
    Rapid D r (spanN D) (fullModel D - openModel D) := by
  intro A
  have hh : 0 < endpointCoeff D r := by unfold endpointCoeff;positivity
  filter_upwards [model_cap,level_bounds D,log_eventually 1,eventually_ge_atTop 1,
    level_large (by norm_num : (0:ℝ)<2) 0,level_large hh (3*2^(r+1)+3+A)]
    with X hm hq hl hx h2 hbig
  let H := spanN D X
  have hH := span_le hD X
  have hu : closed H ≤ X := hq H hH le_rfl
  have hv : 2 ≤ closed H := by
    have hh := h2 H hH
    rw [pow_zero,mul_one] at hh
    exact_mod_cast hh
  have hb : (1:ℝ) ≤ (4*Real.log X)^3 := one_le_pow₀ (by linarith)
  exact (adjacent_difference le_rfl (strict_le H) (closed_le H) hv (hu.trans hH)
    hb (hm _ ((strict_le H).trans hu)) (hm _ hu) r).trans (endpoint_price hx hl hv r A (hbig H hH))

theorem rapid_physical (D r : ℕ) (F : ℕ → ℤ → ℝ) :
    Rapid D r (spanN D) F ↔
      ∀ A : ℕ, ∀ᶠ X : ℕ in atTop, profileMoment D X r (positive (F X)) ≤ 1/(Real.log X)^A := by
  simp_rw [transfer_native]
  rfl

theorem rapid_paper (D r : ℕ) (hD : 1 ≤ D) (F : ℕ → ℤ → ℝ) :
    Rapid D r (spanN D) F ↔ RapidPaper r (spanN D) F :=
  (rapid_physical _ _ F).trans (rapid_iff_interval D r hD F)

theorem span_eventually (hD : 1 ≤ D) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ spanN D X ∧ spanN D X ≤ 2*D*X := by
  filter_upwards [eventually_ge_atTop 1] with X hx
  exact ⟨hx.trans (span_le hD X),le_rfl⟩

/-- Exact convergence-equivalence through the real cutoffs and both normalizations. -/
theorem leng_to_original_iff (D r : ℕ) (hD : 1 ≤ D) :
    RapidPaper r (spanN D) (fun X => mangoldt - openModel D X) ↔
    (∀ A : ℕ, ∀ᶠ X : ℕ in atTop,
     profileMoment D X r (positive (theta - fullModel D X)) ≤ 1 / (Real.log X)^A) := by
  rw [←rapid_paper D r hD,←rapid_physical,
    ←prime_power_iff D r (span_eventually hD) (fullModel D)]
  constructor
  · intro h
    convert h.add (endpoint_rapid D r hD).neg using 1
    funext X x
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
    ring
  · intro h
    convert h.add (endpoint_rapid D r hD) using 1
    funext X x
    simp only [Pi.add_apply,Pi.sub_apply]
    ring

/-- One-bounded physical inputs for the sieve (globally, not just inside the box). -/
theorem weights_one (D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ X : ℕ in atTop, ReciprocalSums.MeanValues.OneBound
      (support (spanN D X) (centered theta (fullModel D X) ((Real.log X)^4))) := by
  filter_upwards [model_cap,level_bounds D,log_eventually 66,eventually_ge_atTop 1,
    log_eventually (2*(D:ℝ)+1).log] with X hm hu hl hx hd
  intro x
  let H := spanN D X
  have hH := span_le hD X
  have hh : Real.log H ≤ 2*Real.log X := log_cap hx (hx.trans hH) le_rfl hd
  have hp := hm (closed H) (hu H hH le_rfl) x
  change ‖((ReciprocalSums.MeanValues.Cube.restrict H (centered theta (fullModel D X)
    ((Real.log X)^4)) x:ℝ):ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_eq_abs,ReciprocalSums.MeanValues.Cube.restrict]
  split
  · rename_i hs
    have htop : (x.toNat:ℝ) ≤ H := by exact_mod_cast (show x.toNat ≤ H by omega)
    have hbot : (0:ℝ)<x.toNat := by exact_mod_cast (show 0 < x.toNat by omega)
    have ht : |theta x| ≤ 2*Real.log X := by
      unfold theta
      split
      · rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
        exact (Real.log_le_log hbot htop).trans hh
      · rw [abs_zero];linarith
    have hL : 0 < Real.log X := by linarith
    rw [centered,abs_div,abs_of_nonneg (pow_nonneg hL.le 4),div_le_iff₀ (by positivity),one_mul]
    refine (abs_sub _ _).trans ((add_le_add ht hp).trans ?_)
    have h3 : Real.log X ≤ Real.log X ^ 3 := le_self_pow₀ (by linarith) (by decide)
    nlinarith [mul_le_mul_of_nonneg_right hl (pow_nonneg hL.le 3)]
  · norm_num

end ReciprocalSums.Diophantine.PrimeProfile
