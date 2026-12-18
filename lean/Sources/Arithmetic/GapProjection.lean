import AstraGap

/-! Projection costs at the integer short-shift scales. -/
noncomputable section
namespace AstraMean.GP
variable {J n Z k : ℕ}

def projectionConstant (L : ℕ) : ℝ := (32*(L:ℝ) * (64*L))^2

theorem Gap.proj_bound (g : Gap J n Z k) (L : ℕ) :
    projLimit (modulus J n) J L Z n ≤ 32*(L:ℝ)*Z := by
  have hz : 1 ≤ (Z:ℝ) := by exact_mod_cast (show 1 ≤ Z from g.pos)
  have hn : 0 < (n:ℝ) := by exact_mod_cast g.npos
  have h1 : (Z:ℝ)+1 ≤ 2*Z := by linarith
  have h2 : (J:ℝ) ≤ 2*J+1 := by linarith
  unfold projLimit modulus
  push_cast
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2*(Z:ℝ)) * (16*(2*(J:ℝ)+1)*(n:ℝ)) * L := by gcongr
    _ = _ := by ring

theorem Gap.proj_inner (g : Gap J n Z k) (L : ℕ) :
    projLimit (modulus J n) J L Z (innerWidth n Z) ≤ 64*(L:ℝ)*(Z:ℝ)^2 := by
  have hz : 1 ≤ (Z:ℝ) := by exact_mod_cast (show 1 ≤ Z from g.pos)
  have hm : 0 < (innerWidth n Z:ℝ) := by exact_mod_cast g.Jpos.trans_le g.width.1
  have hn : (n:ℝ) ≤ 2*(Z:ℝ)*innerWidth n Z := by exact_mod_cast g.mlo
  have h1 : (Z:ℝ)+1 ≤ 2*Z := by linarith
  have h2 : (J:ℝ) ≤ 2*J+1 := by linarith
  unfold projLimit modulus
  push_cast
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2*(Z:ℝ)) * (16*(2*(J:ℝ)+1)*(2*(Z:ℝ)*innerWidth n Z)) * L := by gcongr
    _ = _ := by ring

theorem Gap.pair_bound (g : Gap J n Z k) (L : ℕ) :
    pairLimit (modulus J n) J L Z n (innerWidth n Z) ≤ projectionConstant L * (Z:ℝ)^6 := by
  unfold pairLimit projectionConstant
  refine (pow_le_pow_left₀ (by unfold projLimit; positivity)
    (mul_le_mul (g.proj_bound L) (g.proj_inner L)
      (by unfold projLimit; positivity) (by positivity)) 2).trans ?_
  exact le_of_eq (by ring)

end AstraMean.GP
#check AstraMean.GP.Gap.pair_bound
#print AstraMean.GP.projectionConstant
#print axioms AstraMean.GP.Gap.pair_bound
