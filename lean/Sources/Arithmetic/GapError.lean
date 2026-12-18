import AstraGap

/-! At the fixed-gap scales the boundary and discarded-pair terms
have one inverse power of the freely chosen saving parameter. -/
noncomputable section
namespace AstraMean.GP
variable {J n Z k : ℕ}

def rowConstant (b L : ℕ) : ℝ := 9 + ((b:ℝ)+1)*(L+1)
def errorConstant (b L : ℕ) : ℝ :=
  16 + 32*(2^(2*b+1)-1) + 2^((2*b+1)+2)*rowConstant b L

theorem Gap.rows_bound (g : Gap J n Z k) (b L : ℕ) :
    badRows J Z L b / ambient J ≤ rowConstant b L / Z := by
  have hz : 0 < (Z:ℝ) := by exact_mod_cast g.pos
  have h1 : (Z:ℝ) ≤ J := by exact_mod_cast g.big
  have h2 : 1 ≤ (Z:ℝ) := by exact_mod_cast (show 1 ≤ Z from g.pos)
  have h3 : ((Z:ℝ)*L+1)*Z ≤ ((L:ℝ)+1)*ambient J := by
    calc
      _ ≤ ((Z:ℝ)*L+Z)*Z := mul_le_mul_of_nonneg_right (add_le_add_right h2 _) hz.le
      _ = ((L:ℝ)+1)*(Z:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hz.le h1 2).trans (ambient_lower _)) (by positivity)
  unfold badRows rowConstant
  rw [div_le_div_iff₀ (ambient_pos _) hz,add_mul,div_mul_cancel₀ _ hz.ne',
    mul_assoc ((b:ℝ)+1),add_mul 9,mul_assoc ((b:ℝ)+1)]
  exact add_le_add (mul_le_mul_of_nonneg_left (ambient_lower _) (by norm_num))
    (mul_le_mul_of_nonneg_left h3 (by positivity))

theorem Gap.shift_bound (g : Gap J n Z k) (s : ℕ) :
    totalError n (innerWidth n Z) (stepWidth J n Z) J s ≤
      (16 + 32*((2:ℝ)^s-1)) / Z := by
  have hz : 0 < (Z:ℝ) := by exact_mod_cast g.pos
  have hn : 0 < (n:ℝ) := by exact_mod_cast g.npos
  have hm : (innerWidth n Z:ℝ)*Z ≤ n := by exact_mod_cast Nat.div_mul_le_self n Z
  have hh : (J:ℝ)*stepWidth J n Z*Z ≤ n := by
    rw [mul_right_comm]
    exact_mod_cast g.Hhi
  have h : 0 ≤ 32*((2:ℝ)^s-1) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  unfold totalError
  rw [← add_div,div_le_div_iff₀ hn hz,add_mul,add_mul 16]
  calc
    _ = 16*((innerWidth n Z:ℝ)*Z) + 32*((2:ℝ)^s-1) * (J*stepWidth J n Z*(Z:ℝ)) := by
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num))
      (mul_le_mul_of_nonneg_left hh h)

theorem Gap.error_bound (g : Gap J n Z k) (b L : ℕ) :
    costError n (innerWidth n Z) (stepWidth J n Z) J Z L b (ambient J) ≤
      errorConstant b L / Z := by
  unfold costError errorConstant
  rw [add_div (_+_),mul_div_assoc]
  exact add_le_add (g.shift_bound _) (mul_le_mul_of_nonneg_left
    (g.rows_bound b L) (by positivity))

end AstraMean.GP
#check AstraMean.GP.Gap.error_bound
#print AstraMean.GP.errorConstant
#print axioms AstraMean.GP.Gap.error_bound
