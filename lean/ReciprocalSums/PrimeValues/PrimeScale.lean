import ReciprocalSums.Diophantine.ProfilePhysical

noncomputable section
open Finset Filter ReciprocalSums.MeanValues.Lattice ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.Diophantine.PrimePower
open scoped Classical BigOperators
namespace ReciprocalSums.Diophantine.PrimeProfile
open ReciprocalSums.CramerModel

/-- Arbitrary polylogarithms are cheaper than a fixed stretched exponential. -/
theorem log_exp_growth {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, C*(Real.log X)^A ≤ Real.exp ((Real.log X)^c) := by
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ho := ((isLittleO_log_rpow_atTop hc).const_mul_left (A:ℝ)).bound
    (by norm_num : (0:ℝ)<1/2)
  filter_upwards [hlog.eventually ho, log_eventually 1,
    ((tendsto_rpow_atTop hc).comp hlog).eventually (eventually_ge_atTop (2*Real.log C))]
    with X hs hL hX
  have hl : 0 < Real.log X := by linarith
  change 2*Real.log C ≤ (Real.log X)^c at hX
  change ‖(A:ℝ)*Real.log (Real.log X)‖ ≤ 1/2*‖(Real.log X)^c‖ at hs
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hl.le c)] at hs
  rw [←Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,
       Real.log_mul hC.ne' (by positivity),Real.log_pow]
  linarith [le_abs_self ((A:ℝ)*Real.log (Real.log X))]

def level (H : ℕ) : ℝ := Real.exp ((Real.log H)^((1:ℝ)/10))
def closed (H : ℕ) := ⌊level H⌋₊
def strict (H : ℕ) := ⌈level H⌉₊ - 1

theorem level_pos (H : ℕ) : 1 ≤ level H :=
  Real.one_le_exp_iff.mpr (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)

theorem strict_le (H : ℕ) : strict H ≤ closed H := by
  have hp : (0:ℝ) < level H := zero_lt_one.trans_le (level_pos H)
  have ha : ⌈level H⌉₊ ≤ ⌊level H⌋₊+1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one (level H)).le
  unfold strict closed
  omega

theorem closed_le (H : ℕ) : closed H ≤ strict H + 1 := by
  have h : ⌊level H⌋₊ ≤ ⌈level H⌉₊ := Nat.floor_le_ceil _
  unfold strict closed
  omega

theorem strict_membership (H p : ℕ) :
    p ∈ (strict H).primesLE ↔ (p:ℝ) < level H ∧ p.Prime := by
  have hp : (0:ℝ) < level H := zero_lt_one.trans_le (level_pos H)
  have hc := Nat.ceil_pos.mpr hp
  rw [Nat.mem_primesLE,←Nat.lt_ceil]
  unfold strict
  exact and_congr_left' (by omega)

theorem closed_membership (H p : ℕ) :
    p ∈ (closed H).primesLE ↔ (p:ℝ) ≤ level H ∧ p.Prime := by
  rw [Nat.mem_primesLE,closed,Nat.le_floor_iff (zero_le_one.trans (level_pos _))]

theorem level_bounds (D : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, X ≤ H → H ≤ 2*D*X → closed H ≤ X := by
  filter_upwards [log_eventually 2, log_eventually (2*(D:ℝ)+1).log,
    eventually_ge_atTop 1] with X hL hD hx
  intro H hh hd
  have hl : 1 ≤ Real.log H := (by linarith : 1 ≤ Real.log X).trans
    (Real.log_le_log (by positivity) (by exact_mod_cast hh))
  have ht := log_cap hx (hx.trans hh) hd hD
  have hq : level H ≤ X := by
    unfold level
    rw [←Real.le_log_iff_exp_le (by positivity : (0:ℝ)<X)]
    calc
      _ ≤ Real.log H ^ ((1:ℝ)/2) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
      _ = _ := (Real.sqrt_eq_rpow _).symm
      _ ≤ Real.log X := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  exact Nat.cast_le.mp ((Nat.floor_le (zero_le_one.trans (level_pos H))).trans hq)

theorem level_large {C : ℝ} (hC : 0 < C) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, X ≤ H → C*(Real.log X)^A ≤ (closed H:ℝ) := by
  filter_upwards [log_exp_growth (by norm_num : (0:ℝ)<1/10) (show 0<C+1 by linarith) A,
    log_eventually 1,eventually_ge_atTop 1] with X h hL hx
  intro H hh
  have hg : level X ≤ level H := by
    unfold level
    exact Real.exp_le_exp.mpr (Real.rpow_le_rpow (Real.log_natCast_nonneg X)
      (Real.log_le_log (by positivity) (by exact_mod_cast hh)) (by norm_num))
  have h1 : 1 ≤ Real.log X ^ A := one_le_pow₀ hL
  have hs := (h.trans hg).trans_lt (Nat.lt_floor_add_one (level H))
  unfold closed
  linarith

end ReciprocalSums.Diophantine.PrimeProfile
