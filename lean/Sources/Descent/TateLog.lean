import ReceiverTateValuation

/-! The actual normalized logarithm on 1+16 𝒪_(ℂ₂).
Use the powers defining the logarithm, not a formal homomorphism
out of the multiplicative group. The definition outside this open
subgroup is arbitrary and is never needed for the CM evaluations. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open Filter Topology IsUltrametricDist
local notation "K₂" => ℂ_[2]

def Near (x : K₂) := ‖x-1‖ ≤ 1/16

theorem Near.unit {x : K₂} (h : Near x) : ‖x‖=1 := by
  unfold Near at h
  simpa using one_plus (x:=x-1) (by linarith)

theorem Near.mul {x y : K₂} (hx : Near x) (hy : Near y) : Near (x*y) := by
  unfold Near
  rw [show x*y-1=x*(y-1)+(x-1) by ring]
  refine (norm_add_le_max _ _).trans (max_le ?_ hx)
  rw [norm_mul,hx.unit,one_mul]
  exact hy

theorem n48 : ‖(48:K₂)‖=1/16 := by
  have h : ‖(3:K₂)‖=1 := by
    rw [show (3:K₂)=1+2 by norm_num,one_plus (by rw [two_norm];norm_num)]
  rw [show (48:K₂)=2^4*3 by norm_num,norm_mul,norm_pow,two_norm,h]
  norm_num

def slope (x : K₂) (n : ℕ) : K₂ := (x^(2^n)-1)/(48*2^n)

theorem slide (x : K₂) (n : ℕ) :
    slope x (n+1) = slope x n + (24*2^n)*(slope x n)^2 := by
  unfold slope
  rw [pow_succ (2:ℕ),pow_mul,pow_succ (2:K₂)]
  field_simp
  ring

theorem step_norm (x : K₂) (n : ℕ) (h : ‖slope x n‖≤1) :
    ‖(24*2^n)*(slope x n)^2‖ ≤ 1/8*(1/2)^n := by
  have ht : ‖(24:K₂)‖=1/8 := by
    rw [show (24:K₂)=48/2 by norm_num,norm_div,n48,two_norm];norm_num
  rw [norm_mul,norm_mul,ht,norm_pow,two_norm,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) h)

theorem Near.slope_le {x : K₂} (hx : Near x) (n : ℕ) : ‖slope x n‖≤1 := by
  induction n with
  | zero =>
    rw [slope,pow_zero,pow_one,pow_zero,mul_one,norm_div,n48]
    exact div_le_one_of_le₀ hx (by norm_num)
  | succ n ih =>
    rw [slide]
    refine (norm_add_le_max _ _).trans (max_le ih ((step_norm x n ih).trans ?_))
    apply le_trans (mul_le_of_le_one_right (by norm_num : (0:ℝ)≤1/8) (show (1/2:ℝ)^n ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)))
    norm_num

theorem Near.cauchy {x : K₂} (hx : Near x) : CauchySeq (slope x) := by
  refine SeminormedAddCommGroup.cauchySeq_of_le_geometric
    (C:=1/8) (r:=1/2) (by norm_num) (fun n => ?_)
  rw [slide,sub_add_cancel_left,norm_neg]
  exact step_norm x n (hx.slope_le n)

open scoped Classical in
def log48 (x : K₂) : K₂ := if Near x then limUnder atTop (slope x) else 0

theorem Near.limit {x : K₂} (hx : Near x) : Tendsto (slope x) atTop (𝓝 (log48 x)) := by
  rw [log48,ite_eq_left hx]
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hx.cauchy)

theorem Near.integral {x : K₂} (hx : Near x) : ‖log48 x‖≤1 :=
  le_of_tendsto hx.limit.norm (Eventually.of_forall hx.slope_le)

theorem logmul {x y : K₂} (hx : Near x) (hy : Near y) :
    log48 (x*y)=log48 x+log48 y := by
  have h₀ : Tendsto (fun n : ℕ => (48:K₂)*2^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x:=(2:K₂))
      (by rw [two_norm];norm_num)).const_mul (48:K₂)
  have ht := (hx.limit.add hy.limit).add ((h₀.mul hx.limit).mul hy.limit)
  simp only [zero_mul,add_zero] at ht
  apply tendsto_nhds_unique (hx.mul hy).limit
  refine ht.congr' (Eventually.of_forall (fun n => ?_))
  dsimp [slope]
  rw [mul_pow x y]
  field_simp;ring

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.logmul
#print axioms DotsCurve.Center.Receiver.CM.Tate.Near.integral