import ReceiverTateLogTrace

/-! First nonlinear information on the CM logarithm. These congruences
have a *strictly stronger* modulus than reduction modulo 2. This gap
is needed to distinguish the two roots on the bottom conductor. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open Filter Topology IsUltrametricDist
local notation "K₂" => ℂ_[2]

def C8 (x y : K₂) := ‖x-y‖≤1/8

theorem C8.symm {x y : K₂} (h : C8 x y) : C8 y x := by
  unfold C8;rw [norm_sub_rev];exact h

theorem C8.trans {x y z : K₂} (h : C8 x y) (k : C8 y z) : C8 x z := by
  unfold C8;rw [← sub_add_sub_cancel x y z]
  exact (norm_add_le_max _ _).trans (max_le h k)

theorem C8.pow2 {x y : K₂} (h : C8 x y) (hx : ‖x‖≤1) (hy : ‖y‖≤1) : C8 (x^2) (y^2) := by
  unfold C8
  rw [sq_sub_sq,norm_mul]
  have h₁ := (norm_add_le_max x y).trans (max_le hx hy)
  exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans h

theorem Near.first_order {x : K₂} (hx : Near x) : C8 (log48 x) ((x-1)/48) := by
  have hn (n : ℕ) : C8 (slope x n) (slope x 0) := by
    induction n with
    | zero => unfold C8;simp
    | succ n ih =>
      refine C8.trans ?_ ih
      unfold C8
      rw [slide,add_sub_cancel_left]
      exact (step_norm x n (hx.slope_le n)).trans
        (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
  have ht : ‖log48 x - slope x 0‖≤1/8 :=
    le_of_tendsto (hx.limit.sub_const _).norm (Eventually.of_forall hn)
  simpa only [C8,slope,pow_zero,pow_one,mul_one] using ht

theorem step_residue {a b t : K₂} (ha : ‖a‖=1) (hb : ‖b‖=1)
    (ht : t = 1+(48+4096*a)*b) : Near t ∧ C8 (log48 t) b := by
  have hn : Near t := by
    unfold Near
    rw [ht,add_sub_cancel_left,norm_mul,hb,mul_one]
    refine (norm_add_le_max _ _).trans (max_le forty_norm ?_)
    rw [norm_mul,ha,dyadic_norm];norm_num
  refine ⟨hn,hn.first_order.trans ?_⟩
  unfold C8
  rw [ht,show (1+(48+4096*a)*b-1)/48-b=4096*a*b/48 by ring,
    norm_div,norm_mul,norm_mul,ha,hb,dyadic_norm,n48]
  norm_num

theorem step_square {a b : K₂} (ha : ‖a‖=1) (hb : ‖b‖=1)
    (h : b^2=a*((48+4096*a)*b+1)) : C8 (b^2) a := by
  have hn := (step_residue ha hb rfl).1
  unfold Near at hn
  rw [add_sub_cancel_left] at hn
  unfold C8
  rw [h,show a*((48+4096*a)*b+1)-a=a*((48+4096*a)*b) by ring,norm_mul,ha,one_mul]
  exact hn.trans (by norm_num)

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.step_residue
#print axioms DotsCurve.Center.Receiver.CM.Tate.step_square