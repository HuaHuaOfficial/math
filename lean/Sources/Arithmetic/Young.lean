import AstraMeanCS

/-! An elementary Young inequality and a separate bound on the mass
of a convolution away from the identity. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace AstraMean.GP

variable {G : Type*} [AddCommGroup G] [Fintype G]

def conv (u v : G → ℝ) (t : G) := ∑ x, u x * v (t-x)
def energy (v : G → ℝ) := ∑ x, v x ^ 2
def off (v : G → ℝ) (x : G) := if x=0 then 0 else v x

omit [AddCommGroup G] in
theorem energy_nonneg (v : G → ℝ) : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype G] in
theorem off_nonneg {v : G → ℝ} (hv : ∀ x, 0 ≤ v x) (x : G) :
    0 ≤ off v x := by
  unfold off
  split
  · exact le_rfl
  · exact hv _

theorem conv_nonneg {u v : G → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) (t : G) :
    0 ≤ conv u v t :=
  sum_nonneg fun _ _ => mul_nonneg (hu _) (hv _)

theorem conv_cs (u v : G → ℝ) (hu : ∀ x, 0 ≤ u x) (t : G) :
    conv u v t ^ 2 ≤ (∑ x, u x) * ∑ x, u x * v (t-x) ^ 2 := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (u x))
    (fun x => Real.sqrt (u x) * v (t-x))
  have h (x : G) : Real.sqrt (u x) * (Real.sqrt (u x) * v (t-x)) = u x * v (t-x) := by
    rw [← mul_assoc,Real.mul_self_sqrt (hu x)]
  simp only [h,mul_pow,Real.sq_sqrt (hu _)] at hc
  exact hc

theorem conv_energy (u v : G → ℝ) (hu : ∀ x, 0 ≤ u x) :
    energy (conv u v) ≤ (∑ x, u x)^2 * energy v := by
  have hv (x : G) : (∑ t, v (t-x)^2) = energy v :=
    Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ => rfl
  refine (sum_le_sum (fun t _ => conv_cs u v hu t)).trans (le_of_eq ?_)
  rw [← mul_sum,sum_comm]
  simp_rw [← mul_sum,hv]
  rw [← sum_mul,sq,mul_assoc]

theorem conv_comm (u v : G → ℝ) (t : G) : conv u v t = conv v u t := by
  unfold conv
  refine Fintype.sum_equiv (Equiv.subLeft t) _ _ fun x => ?_
  change u x * v (t-x) = v (t-x) * u (t-(t-x))
  rw [sub_sub_cancel,mul_comm]

theorem conv_off (u : G → ℝ) (hu : ∀ x, 0 ≤ u x) (t : G) :
    off (conv u u) t ≤ 2 * conv u (off u) t := by
  by_cases ht : t = 0
  · rw [off,ite_eq_left ht]
    exact mul_nonneg (by norm_num) (conv_nonneg hu (off_nonneg hu) _)
  rw [off,ite_eq_right ht,two_mul]
  nth_rw 1 [← conv_comm (off u) u t]
  unfold conv
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x=0
  · subst x
    simp [off,ht]
  have hx' : off u x = u x := ite_eq_right hx
  rw [hx']
  exact le_add_of_nonneg_right (mul_nonneg (hu _) (off_nonneg hu _))

theorem off_energy (u : G → ℝ) (hu : ∀ x, 0 ≤ u x) :
    energy (off (conv u u)) ≤ 4 * (∑ x, u x)^2 * energy (off u) := by
  calc
    _ ≤ ∑ t, (2 * conv u (off u) t)^2 :=
      sum_le_sum fun t _ => pow_le_pow_left₀ (off_nonneg (conv_nonneg hu hu) t)
        (conv_off u hu t) 2
    _ = 4 * energy (conv u (off u)) := by
      simp only [mul_pow,energy,← mul_sum]
      norm_num
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (conv_energy u (off u) hu) (by norm_num)

theorem conv_zero (u : G → ℝ) : conv u u 0 ≤ u 0 ^ 2 + energy (off u) := by
  have he : energy u = u 0 ^ 2 + energy (off u) := by
    have hx (x : G) : u x ^ 2 = (if x=0 then u 0^2 else 0) + off u x ^ 2 := by
      by_cases h : x=0 <;> simp [off,h]
    unfold energy
    conv_lhs => arg 2; ext x; rw [hx]
    rw [sum_add_distrib]
    simp
  have h : 2 * conv u u 0 ≤ energy u + energy u := by
    have hs : (∑ x, u (0-x)^2) = energy u :=
      Fintype.sum_equiv (Equiv.subLeft (0:G)) _ _ fun _ => rfl
    calc
      _ ≤ ∑ x, (u x ^ 2 + u (0-x)^2) := by
        rw [conv,mul_sum]
        exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (u x-u (0-x))]
      _ = _ := by rw [sum_add_distrib,hs]; rfl
  linarith

end AstraMean.GP
#check AstraMean.GP.conv_zero
#check AstraMean.GP.off_energy
#print axioms AstraMean.GP.conv_energy
#print axioms AstraMean.GP.conv_zero
#print axioms AstraMean.GP.off_energy
