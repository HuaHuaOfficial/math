import ReciprocalSums.TraceDivisibility.Fermat

/-! Strict doubling growth of each nonvertical point with trivial
Kummer pair, on the entire dyadic family. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

open WeierstrassCurve

lemma n_sub {x y : ℚ_[2]} (h : ‖y‖<‖x‖) : ‖x-y‖=‖x‖ :=
  Padic.norm_eq_of_norm_sub_lt_right (by rw [show x-y-x= -y by abel,norm_neg]; exact h)

lemma dyadic_growth {x m : ℚ_[2]} (hm : ‖1-m‖=(1:ℝ)/16)
    (hx : x*(x-1)*(x-m)≠0) (hs : IsSquare x) (ht : IsSquare (x-1)) :
    ‖x‖ < ‖(x^2-m)^2/(4*x*(x-1)*(x-m))‖ := by
  have hf : ‖(4:ℚ_[2])‖=(1:ℝ)/4 := by
    rw [show (4:ℚ_[2])=2^2 by norm_num,norm_pow,norm_two]
    norm_num
  have hp := norm_pos_iff.mpr hx
  rw [norm_div,show (4:ℚ_[2])*x*(x-1)*(x-m)=4*(x*(x-1)*(x-m)) by ring,
    norm_mul,hf,lt_div_iff₀ (by positivity),norm_mul,norm_mul,norm_pow]
  by_cases hl : ‖x‖≤1
  · have ha := dyadic_joint hs ht hl
    have hb : ‖x-m‖≤(1:ℝ)/16 := by
      rw [show x-m=(x-1)+(1-m) by abel]
      exact (Padic.nonarchimedean _ _).trans (max_le ha hm.le)
    have hc : ‖x+1‖≤(1:ℝ)/2 := by
      rw [show x+1=(x-1)+2 by ring]
      exact (Padic.nonarchimedean _ _).trans (max_le (by linarith) norm_two.le)
    have hd : ‖x^2-m‖=‖1-m‖ := by
      apply Padic.norm_eq_of_norm_sub_lt_right
      rw [show (x^2-m)-(1-m)=(x-1)*(x+1) by ring,norm_mul,hm]
      calc
        ‖x-1‖ * ‖x+1‖ ≤ (1/16:ℝ)*(1/2) := by gcongr
        _ < 1/16 := by norm_num
    rw [hd,hm]
    calc
      ‖x‖*(1/4*(‖x‖*‖x-1‖*‖x-m‖)) ≤ 1*(1/4*(1*(1/16)*(1/16))) := by gcongr
      _ < (1/16:ℝ)^2 := by norm_num
  have hl' := lt_of_not_ge hl
  have hn : ‖m‖=1 := by
    have he : ‖1-m‖<‖(1:ℚ_[2])‖ := by rw [hm,norm_one];norm_num
    have hz : ‖m‖=‖(1:ℚ_[2])‖ :=
      Padic.norm_eq_of_norm_sub_lt_right (by rwa [norm_sub_rev])
    exact hz.trans norm_one
  rw [n_sub (x:=x) (y:=1) (by simpa using hl'),
    n_sub (x:=x) (y:=m) (by rwa [hn]),n_sub (x:=x^2) (y:=m) (by rw [hn,norm_pow];nlinarith),
    norm_pow]
  linarith [show (0:ℝ)<‖x‖^4 from pow_pos (by linarith) 4]

def magnitude {m : ℚ_[2]} : Points m → ℝ
  | .zero => 0
  | .some x _ _ => ‖x‖

lemma affine_formula {k : Type*} [Field k] [DecidableEq k] {m x y : k}
    (h : (E m).Equation x y) (hy : y ≠ (E m).negY x y) :
    (E m).addX x x ((E m).slope x x y y)=(x^2-m)^2/(4*x*(x-1)*(x-m)) := by
  rw [Affine.addX_self_of_Y_ne h hy]
  simp only [E,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

end ReciprocalSums.TraceDivisibility
