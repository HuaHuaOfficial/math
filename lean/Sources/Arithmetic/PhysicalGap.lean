import AstraCycleSize

/-! The physical fixed power gap supplies all the integer inequalities
needed in the finite Type II estimate. -/
noncomputable section
namespace AstraMean.Lattice
open GP

variable {j A X J n q Z k : ℕ}

theorem enlarge_power_gap (hA : (A^2)^(2*q) ≤ X)
    (hg : (j^2)^q * X ≤ X^q) : ((A*j)^2)^(2*q) * X ≤ X^(2*q) := by
  calc
    _ = ((A^2)^(2*q) * (j^2)^(2*q))*X := by rw [mul_pow,mul_pow]
    _ ≤ (X*(j^2)^(2*q))*X := by gcongr
    _ = ((j^2)^q * X)^2 := by rw [mul_comm 2 q,pow_mul]; ring
    _ ≤ (X^q)^2 := Nat.pow_le_pow_left hg _
    _ = _ := by rw [← pow_mul,mul_comm q]

theorem compare_power_gap (hq : 0 < q) (hJ : 0 < J) (hX : 0 < X) (hT : X ≤ J*n)
    (hg : (J^2)^q * X ≤ X^q) : (J*n)*J^q ≤ n^q := by
  have h1 : (J^2)^q ≤ X^(q-1) := by
    apply Nat.le_of_mul_le_mul_right _ hX
    rw [← pow_succ,Nat.sub_add_cancel hq]
    exact hg
  have h2 := h1.trans (Nat.pow_le_pow_left hT (q-1))
  have h3 := Nat.mul_le_mul_left (J*n) h2
  rw [← pow_succ' (J*n),Nat.sub_add_cancel hq,← pow_mul,mul_comm 2 q,
    pow_mul,sq (J^q),← mul_assoc,mul_pow,mul_comm (J^q) (n^q)] at h3
  exact Nat.le_of_mul_le_mul_right h3 (pow_pos hJ _)

theorem power_sep (hq : 0 < q) (hZ : 0 < Z)
    (hg : (J*n)*J^q ≤ n^q) (hs : (2*Z)^(2*q) ≤ J*n) : 2*J*Z ≤ n := by
  have h1 := Nat.pow_le_pow_right (Nat.mul_pos (by decide : 0 < 2) hZ)
    (show q ≤ 2*q by omega)
  apply (Nat.pow_le_pow_iff_left hq.ne').mp
  rw [mul_right_comm,mul_pow]
  exact (Nat.mul_le_mul_right _ (h1.trans hs)).trans hg

variable {R : Type} [CommRing R] (e : ZBasis R) {D : ℕ}

theorem physical_gap (hq : 0 < q) (hk : 4*q ≤ 2^k)
    (hZ : 0 < Z) (hj : Z ≤ j) (hX : j ≤ X)
    (hA : (directionBound e D ^ 2)^(2*q) ≤ X)
    (hg : (j^2)^q * X ≤ X^q) (hs : (2*Z)^(4*q) ≤ X)
    (hl : 1 + Real.log (4*(comparison e D:ℝ)*X) ≤ Z) :
    Gap (directionRange e D j) (boxLength e j X) Z k := by
  have hj' := hZ.trans_le hj
  have hx := hj'.trans_le hX
  have hJ := Nat.mul_pos (directionBound_pos e D) hj'
  have hr := box_scale_lower e hj' D X
  have hq' := Nat.mul_pos (by decide : 0 < 2) hq
  have hp := compare_power_gap hq' hJ hx hr (enlarge_power_gap hA hg)
  have hm : (2*Z)^(2*(2*q)) ≤ directionRange e D j * boxLength e j X := by
    rw [show 2*(2*q) = 4*q by ring]
    exact hs.trans hr
  refine gap_of_powers hZ
    (hj.trans (Nat.le_mul_of_pos_left _ (directionBound_pos _ _)))
    (power_sep hq' hZ hp hm) (by omega) hm hp ?_
  have h0 : 0 < (directionRange e D j:ℝ) := by exact_mod_cast hJ
  have hn : 0 < boxLength e j X := Nat.succ_pos _
  refine le_trans ?_ hl
  apply add_le_add_right
  apply Real.log_le_log (by positivity)
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast box_scale_upper e D hX) (by norm_num)

end AstraMean.Lattice
#check AstraMean.Lattice.physical_gap
#print axioms AstraMean.Lattice.compare_power_gap
#print axioms AstraMean.Lattice.physical_gap
