import AstraIntegerSieve

/-! All binary-length and multiplicity costs are polynomial in the logarithm.
The bounds are uniform in the large ideal cutoffs. -/
open Filter
noncomputable section
namespace AstraMean.Lattice

def binaryConstant := 3/Real.log 2 + 2

theorem binary_bound {X N : ℕ} (hl : 1 ≤ Real.log X) (hn : 0 < N) (hN : N ≤ X^3) :
    (N.log2:ℝ) + 2 ≤ binaryConstant * Real.log X := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : (2:ℝ)^N.log2 ≤ (X:ℝ)^3 := by
    have h : 2^N.log2 ≤ N := le_of_not_gt (fun h =>
      (Nat.lt_irrefl N.log2) ((Nat.log2_lt (by omega)).mpr h))
    exact_mod_cast h.trans hN
  have h := Real.log_le_log (by positivity) h0
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  have h1 : (N.log2:ℝ) ≤ 3/Real.log 2 * Real.log X := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h2]
    exact h
  unfold binaryConstant
  linarith

theorem assembly_bound {X N u z : ℕ} (hl : 1 ≤ Real.log X)
    (hn : 0 < N) (hN : N ≤ X^3) (hu : 0 < u*z) (hm : u*z ≤ X^3) :
    assemblyCost N u z ≤ 5*binaryConstant^3 * (Real.log X)^3 := by
  let T := binaryConstant * Real.log X
  have h1 : (N.log2:ℝ)+2 ≤ T := binary_bound hl hn hN
  have h2 : ((u*z).log2:ℝ)+2 ≤ T := binary_bound hl hu hm
  have ht : 1 ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) N.log2]
  have ht' := zero_lt_one.trans_le ht
  unfold assemblyCost
  calc
    _ ≤ (2*T*T+3)*T := by
      have h3 : (N.log2:ℝ)+1 ≤ T := by linarith
      have h4 : ((u*z).log2:ℝ)+1 ≤ T := by linarith
      gcongr
    _ ≤ (2*T*T+3*T^2)*T := by
      exact mul_le_mul_of_nonneg_right (by nlinarith) ht'.le
    _ = _ := by unfold T; ring

theorem first_cost {X : ℕ} (hl : (2:ℝ)*4^4*9 ≤ Real.log X) (hX : 1 ≤ X) (m : ℕ) :
    2*(2*(parameter m X:ℝ))^4 * (2*(X:ℝ)+1)^2 ≤ (X:ℝ)^2 * (Real.log X)^(4*m+1) := by
  have h1 : 1 ≤ Real.log X := by linarith
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hp : 2*(parameter m X:ℝ) ≤ 4*(Real.log X)^m := by
    linarith [parameter_upper h1 m]
  have hq : 2*(X:ℝ)+1 ≤ 3*X := by linarith
  have h0 := zero_lt_one.trans_le h1
  calc
    _ ≤ 2*(4*(Real.log X)^m)^4 * (3*(X:ℝ))^2 := by gcongr
    _ = (X:ℝ)^2 * (Real.log X)^(4*m) * (2*4^4*9) := by rw [mul_comm 4 m,pow_mul]; ring
    _ ≤ (X:ℝ)^2 * (Real.log X)^(4*m) * Real.log X :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by rw [pow_succ (Real.log X) (4*m),mul_assoc]

theorem second_cost {X N u z : ℕ} {V : ℝ} (hV : 0 ≤ V)
    (hl : 1 ≤ Real.log X) (hC : 5*binaryConstant^3 * V ≤ Real.log X)
    (hn : 0 < N) (hN : N ≤ X^3) (hu : 0 < u*z) (hm : u*z ≤ X^3) :
    assemblyCost N u z * (V * (X:ℝ)^2) ≤ (X:ℝ)^2 * (Real.log X)^4 := by
  have h0 := zero_lt_one.trans_le hl
  refine (mul_le_mul_of_nonneg_right (assembly_bound hl hn hN hu hm)
    (show 0 ≤ V * (X:ℝ)^2 by positivity)).trans ?_
  calc
    _ = (X:ℝ)^2 * (Real.log X)^3 * (5*binaryConstant^3*V) := by ring
    _ ≤ (X:ℝ)^2 * (Real.log X)^3 * Real.log X :=
      mul_le_mul_of_nonneg_left hC (by positivity)
    _ = _ := by ring

end AstraMean.Lattice
#check AstraMean.Lattice.first_cost
#check AstraMean.Lattice.second_cost
#print axioms AstraMean.Lattice.binary_bound
#print axioms AstraMean.Lattice.first_cost
#print axioms AstraMean.Lattice.second_cost
