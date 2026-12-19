import ReciprocalSums.Diophantine.ProfileFinite

noncomputable section
open Finset Filter ReciprocalSums.MeanValues.Lattice ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.Diophantine.PrimePower
open scoped Classical BigOperators
namespace ReciprocalSums.Diophantine.PrimeProfile

theorem sqrt_log_absorb (D m : ℕ) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, H ≤ 2*D*X →
      C * (Real.log X)^m * ((H.sqrt:ℝ)+1) ≤ X := by
  filter_upwards [log_power_small (C^2*(4*(D:ℝ)+2)) (m*2),eventually_ge_atTop 1]
    with X h hX
  intro H hH
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast hX
  have h2 : (H.sqrt:ℝ)^2 ≤ 2*(D:ℝ)*X := by exact_mod_cast (Nat.sqrt_le' H).trans hH
  have hw : ((H.sqrt:ℝ)+1)^2 ≤ (4*(D:ℝ)+2)*X := by nlinarith [sq_nonneg ((H.sqrt:ℝ)-1)]
  apply le_trans (le_abs_self _)
  conv_rhs => rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X)]
  rw [←sq_le_sq]
  calc
    _ = C^2 * ((Real.log X)^m)^2 * ((H.sqrt:ℝ)+1)^2 := by ring
    _ ≤ C^2 * ((Real.log X)^m)^2 * ((4*(D:ℝ)+2)*X) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = C^2*(4*(D:ℝ)+2) * (Real.log X)^(m*2) * X := by rw [pow_mul];ring
    _ ≤ _ := by rw [sq (X:ℝ)]; exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg X)

theorem log_cap {X H D : ℕ} (hX : 1 ≤ X) (hH : 1 ≤ H) (hd : H ≤ 2*D*X)
    (hL : Real.log (2*(D:ℝ)+1) ≤ Real.log X) :
    Real.log H ≤ 2*Real.log X := by
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have hh : (0:ℝ) < H := by exact_mod_cast hH
  have hm : (H:ℝ) ≤ (2*(D:ℝ)+1)*X := by
    exact_mod_cast hd.trans (Nat.mul_le_mul_right X (Nat.le_succ _))
  have hg := Real.log_le_log hh hm
  rw [Real.log_mul (by positivity) hx.ne'] at hg
  linarith

theorem power_price (D r b A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, 1 ≤ H → H ≤ 2*D*X →
      ((Real.log X)^b)^(2^(r+1)) * (2:ℝ)^(r+1) * (4*(H:ℝ)+1)^(r+1) *
      ((((H.sqrt+1)*(Nat.log 2 H+1):ℕ):ℝ)*Real.log H) / (X:ℝ)^(r+2)
        ≤ 1 / (Real.log X)^A := by
  let m := b*(2^(r+1))+2+A
  let C := (2:ℝ)^(r+1) * (8*(D:ℝ)+1)^(r+1) * 10
  filter_upwards [sqrt_log_absorb D m C, log_eventually (2*(D:ℝ)+1).log,
    log_eventually 1,eventually_ge_atTop 1] with X hp hD hL hX
  intro H hH hd
  have hh := log_cap hX hH hd hD
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx : (0:ℝ) < X := by linarith
  have hl : 0 < Real.log X := by linarith
  have h0 := Real.log_natCast_nonneg H
  have h2 : (2:ℝ)^(Nat.log 2 H) ≤ H := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : H ≠ 0)
  have hlg := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hlg
  have hn : (Nat.log 2 H:ℝ)+1 ≤ 5 * Real.log X := by
    have ht : (0.5:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 H))]
  have h4 : 4*(H:ℝ)+1 ≤ (8*(D:ℝ)+1)*X := by
    have hb : (H:ℝ) ≤ 2*(D:ℝ)*X := by exact_mod_cast hd
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  push_cast
  calc
    _ ≤ ((Real.log X)^b)^(2^(r+1)) * (2:ℝ)^(r+1) * ((8*(D:ℝ)+1)*X)^(r+1) *
          (((H.sqrt:ℝ)+1)*(5*Real.log X)*(2*Real.log X)) * (Real.log X)^A := by
        gcongr
    _ = C * (Real.log X)^m * ((H.sqrt:ℝ)+1) * (X:ℝ)^(r+1) := by
        dsimp [m,C]
        rw [mul_pow (8*(D:ℝ)+1),pow_add,pow_add,pow_mul]
        ring
    _ ≤ X * (X:ℝ)^(r+1) := mul_le_mul_of_nonneg_right (hp H hd) (by positivity)
    _ = _ := (pow_succ' (X:ℝ) (r+1)).symm

theorem uniform_prime_power (D r b A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, 1 ≤ H → H ≤ 2*D*X →
      ∀ (W : ℤ → ℝ) (s : ℝ), 1 ≤ s →
      (∀ x : ℤ, 1 ≤ x → x ≤ (H:ℤ) → |centered mangoldt W s x| ≤ (Real.log X)^b) →
      (∀ x : ℤ, 1 ≤ x → x ≤ (H:ℤ) → |centered theta W s x| ≤ (Real.log X)^b) →
      |profileMoment D X r (support H (centered mangoldt W s)) -
       profileMoment D X r (support H (centered theta W s))| ≤ 1 / (Real.log X)^A := by
  filter_upwards [power_price D r b A,log_eventually 1] with X hp hL
  intro H hH hd W s hs hf hg
  exact (prime_power_transfer hd hH r W hs (one_le_pow₀ hL) hf hg).trans (hp H hH hd)

theorem zero_int (N r : ℕ) : integerMoment N r 0 = 0 := by
  induction r with
  | zero => simp [integerMoment]
  | succ r ih =>
    have he (h : ℤ) : delta h (0 : ℤ → ℂ) = 0 := by funext x; simp [delta]
    simp [integerMoment, he, ih]

theorem bare_prime_power (D r A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, 1 ≤ H → H ≤ 2*D*X →
      profileMoment D X r (support H (fun x => correction x.toNat)) ≤ 1 / (Real.log X)^A := by
  filter_upwards [uniform_prime_power D r 2 A, log_eventually (2*(D:ℝ)+1).log,
    log_eventually 2,eventually_ge_atTop 1] with X hp hD hL hX
  intro H hH hd
  have hh := log_cap hX hH hd hD
  have he : centered mangoldt theta 1 = fun x => correction x.toNat := by
    funext x
    simp [centered,theta,mangoldt,correction]
  have hz : centered theta theta 1 = 0 := by funext x; simp [centered]
  have hf (x : ℤ) (hx : 1 ≤ x) (hx' : x ≤ (H:ℤ)) :
      |centered mangoldt theta 1 x| ≤ (Real.log X)^2 := by
    rw [he]
    by_cases h : x.toNat.Prime
    · simp [correction,h,ArithmeticFunction.vonMangoldt_apply_prime h,sq_nonneg]
    · have hg : 0 < (x.toNat:ℝ) := by exact_mod_cast (by omega : 0 < x.toNat)
      have hg' : (x.toNat:ℝ) ≤ H := by exact_mod_cast (by omega : x.toNat ≤ H)
      simp only [correction,h,ite_false,sub_zero,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_log hg hg').trans (hh.trans (by nlinarith)))
  have hc := hp H hH hd theta 1 le_rfl hf (by intros;rw [hz];simp [sq_nonneg])
  have hz' : clip (2*D*X) (support H 0) = 0 := by
    funext x
    simp [clip,support,ReciprocalSums.MeanValues.Cube.restrict,realWeight]
  rw [he,hz,show profileMoment D X r (support H 0) = 0 by
    rw [profileMoment,hz',zero_int,zero_div],sub_zero] at hc
  exact (le_abs_self _).trans hc

end ReciprocalSums.Diophantine.PrimeProfile
