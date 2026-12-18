import AstraTameArtin

/-!
# Artin digits of the multiplicative parameter 1+u
-/
noncomputable section
namespace AstraTame
open PowerSeries

def twist (m : ℕ) : PS := (1+X)^m

theorem twist_add (m n : ℕ) : twist (m+n)=twist m*twist n := pow_add _ _ _

theorem twist_zero (m : ℕ) : coeff 0 (twist m)=1 := by
  rw [twist,coeff_zero_eq_constantCoeff,map_pow,map_add,map_one,constantCoeff_X,add_zero,one_pow]

theorem twist_one (m : ℕ) : coeff 1 (twist m)=(m:ZMod 2) := by
  induction m with
  | zero => simp [twist]
  | succ m ih =>
    rw [twist_add,mul1,twist_zero,twist_zero,ih]
    simp [twist,coeff_X,add_comm]

theorem twist_even (m : ℕ) : coeff 1 (twist (2*m))=0 ∧ coeff 2 (twist (2*m))=(m:ZMod 2) := by
  rw [two_mul,twist_add,mul1,mul2,twist_zero,twist_one,one_mul,one_mul,mul_one,mul_one]
  exact (by decide : ∀ a b : ZMod 2, a+a=0 ∧ b+a*a+b=a) _ _

theorem twist_eight : twist 8=1+X^8 := by
  have h2 : (2:PS)=0 := by
    rw [←map_ofNat (C : ZMod 2 →+* PS),show (2:ZMod 2)=0 by decide,map_zero]
  have h (a : PS) : (1+a)^2=1+a^2 := by
    rw [add_sq,h2,zero_mul,zero_mul,add_zero,one_pow]
  rw [twist,show 8=2*2*2 by decide,pow_mul,pow_mul,h,h,h,←pow_mul,←pow_mul]

theorem twist_period {i : ℕ} (hi : i<8) (m : ℕ) :
    coeff i (twist m)=coeff i (twist (m%8)) := by
  have aux (a b : ℕ) : coeff i (twist (a+8*b))=coeff i (twist a) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ,←add_assoc,twist_add _ 8,twist_eight,mul_add,mul_one,
        map_add,coeff_mul_X_pow',ite_eq_right (not_le.mpr hi),add_zero,ih]
  exact (congrArg (fun n => coeff i (twist n)) (Nat.mod_add_div m 8).symm).trans (aux _ _)

theorem twist_congr {i m n : ℕ} (hi : i<8) (he : m ≡ n [MOD 8]) :
    coeff i (twist m)=coeff i (twist n) := by
  rw [twist_period hi m,twist_period hi n,show m%8=n%8 from he]

end AstraTame
#print axioms AstraTame.twist_even
#print axioms AstraTame.twist_congr
