import AstraGap

/-! Arithmetic slope budget at fixed-gap scales. The residual has
at most nineteen powers of the saving parameter, uniformly in scale. -/
noncomputable section
namespace AstraMean.GP
variable {J n Z k : ℕ}

def detConstant (L d : ℕ) := max (tau d) (2*((L:ℝ)+1))

theorem detConstant_nonneg (L d : ℕ) : 0 ≤ detConstant L d :=
  (tau_nonneg _).trans (le_max_left _ _)

theorem detFactor_bound (hZ : 0 < Z) (L d : ℕ) :
    detFactor Z L d ≤ detConstant L d * Z := by
  have hz : 1 ≤ (Z:ℝ) := by exact_mod_cast (show 1 ≤ Z from hZ)
  unfold detFactor detConstant
  refine max_le ((le_max_left _ _).trans
    (le_mul_of_one_le_right (detConstant_nonneg _ _) hz)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  push_cast
  nlinarith

def freqLimit (s L d J Z : ℕ) :=
  (s:ℝ) * detFactor Z L d / ambient J

theorem freqLimit_nonneg (s L d J Z : ℕ) : 0 ≤ freqLimit s L d J Z := by
  have h : 0 ≤ detFactor Z L d := (tau_nonneg _).trans (le_max_left _ _)
  unfold freqLimit ambient
  positivity

theorem freq_mul (s L d J : ℕ) (hZ : 0 < Z) :
    freqLimit s L d J Z * (J:ℝ)^2 ≤ (s:ℝ) * detConstant L d * Z := by
  have h := mul_le_mul_of_nonneg_left (detFactor_bound hZ L d) (Nat.cast_nonneg (α := ℝ) s)
  rw [← mul_assoc] at h
  refine (mul_le_mul_of_nonneg_left (ambient_lower J) (freqLimit_nonneg s L d J Z)).trans ?_
  rw [freqLimit,div_mul_cancel₀ _ (ambient_pos J).ne']
  exact h

theorem freq_mul_step (s L d J H : ℕ) (hZ : 0 < Z) :
    (freqLimit s L d J Z / (2*(H:ℝ)+1)) * ((J:ℝ)^2*H) ≤
      (s:ℝ) * detConstant L d * Z := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),← mul_assoc]
  have h := detConstant_nonneg L d
  exact mul_le_mul (freq_mul s L d J hZ) (by linarith) (by positivity) (by positivity)

def spanX (J n Z : ℕ) := 2*J^2*(2*stepWidth J n Z)

theorem Gap.product_box (g : Gap J n Z k) :
    (modulus J n:ℝ) ≤ 32*((J:ℝ)^2 * stepWidth J n Z)*Z := by
  have hn : (n:ℝ) ≤ 2*((J:ℝ)*Z)*stepWidth J n Z := by exact_mod_cast g.Hlo
  unfold modulus
  push_cast
  exact (mul_le_mul_of_nonneg_left hn (show 0 ≤ 16*(J:ℝ) by positivity)).trans_eq (by ring)

theorem Gap.slope_square (g : Gap J n Z k) (s L d : ℕ) :
    (modulus J n:ℝ) * (freqLimit s L d J Z/(2*(stepWidth J n Z:ℝ)+1))^2 *
      (2*(spanX J n Z:ℝ)) ≤
        256*((s:ℝ) * detConstant L d)^2*(Z:ℝ)^3 := by
  let y := freqLimit s L d J Z/(2*(stepWidth J n Z:ℝ)+1)
  let V := (J:ℝ)^2 * stepWidth J n Z
  have hx : 2*(spanX J n Z:ℝ) = 8*V := by
    unfold spanX V
    push_cast
    ring
  have h0 : 0 ≤ y := div_nonneg (freqLimit_nonneg _ _ _ _ _) (by positivity)
  have hv : 0 ≤ V := by unfold V; positivity
  have h1 : y*V ≤ s * detConstant L d * Z := freq_mul_step s L d J _ g.pos
  rw [hx]
  calc
    _ ≤ (32*V*Z)*y^2*(8*V) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right g.product_box (sq_nonneg _)) (by positivity)
    _ = 256*(y*V)^2*Z := by ring
    _ ≤ 256*((s:ℝ)*detConstant L d*Z)^2*Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg h0 hv) h1 _) (by norm_num)) (by positivity)
    _ = _ := by ring

theorem Gap.all_zero (g : Gap J n Z k) (s : ℕ) :
    (modulus J n:ℝ) * ((s:ℝ)/(2*stepWidth J n Z+1))^(2^k) ≤
      16*(s:ℝ)^(2^k) := by
  have h : (J:ℝ)*n ≤ (stepWidth J n Z:ℝ)^(2^k) := by exact_mod_cast g.power
  have he : (J:ℝ)*n ≤ (2*(stepWidth J n Z:ℝ)+1)^(2^k) := by
    exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  unfold modulus
  push_cast
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ 16*(s:ℝ)^(2^k) by positivity)
  nlinarith only [hh]

end AstraMean.GP
#check AstraMean.GP.Gap.slope_square
#check AstraMean.GP.Gap.all_zero
#print axioms AstraMean.GP.freq_mul
#print axioms AstraMean.GP.Gap.slope_square
#print axioms AstraMean.GP.Gap.all_zero
