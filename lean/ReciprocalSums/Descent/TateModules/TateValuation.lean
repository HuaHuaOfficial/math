import ReciprocalSums.Descent.TateModules.TatePlace
import ReciprocalSums.Descent.TateModules.TateCycle

/-! Valuation dynamics of the *computed* Hecke polynomial for Δ.
At the horizontal prime the unit branch is forced by the actual CM
cycle product. On a vertical ray every ratio has absolute value 2⁻¹². -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
open IsUltrametricDist
local notation "K₂" => ℂ_[2]

theorem two_norm : ‖(2:K₂)‖ = 1/2 := by
  have h := incl_norm (2:ℤ_[2])
  rw [map_ofNat] at h
  rw [h]
  simpa using (PadicInt.norm_p (p:=2))

theorem forty_norm : ‖(48:K₂)‖ ≤ 1/16 := by
  have ht : ‖(3:K₂)‖ ≤ 1 := norm_natCast_le_one K₂ 3
  rw [show (48:K₂)=2^4*3 by norm_num,norm_mul,norm_pow,two_norm]
  linarith

theorem dyadic_norm : ‖(4096:K₂)‖ = 1/4096 := by
  rw [show (4096:K₂)=2^12 by norm_num,norm_pow,two_norm];norm_num

theorem one_plus {x : K₂} (hx : ‖x‖ < 1) : ‖1+x‖=1 := by
  have h : ‖x‖ < ‖(1:K₂)‖ := by simpa using hx
  rw [norm_add_eq_max_of_norm_ne_norm h.ne',max_eq_left h.le,norm_one]

theorem Hop.map {x y : ℂ} (h : Hop x y) (σ : ℂ →+* K₂) :
    σ y^2=σ x*((σ x+48)*σ y+4096) := by
  unfold Hop at h
  simpa only [map_mul,map_add,map_pow,map_ofNat] using congrArg σ h

theorem below {a b : K₂} (h : b^2=a*((a+48)*b+4096)) (ha : ‖a‖<1) : ‖b‖<1 := by
  by_contra! hb
  have hh : ‖a+48‖≤1 := (norm_add_le_max _ _).trans
    (max_le ha.le (by linarith [forty_norm]))
  have hy : ‖(a+48)*b+4096‖ ≤ ‖b‖ := by
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) hh
    rw [dyadic_norm];linarith
  have hz : ‖b‖^2 < ‖b‖ := by
    rw [← norm_pow,h,norm_mul]
    exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left (by linarith) ha)
  nlinarith

theorem branch {a b : K₂} (h : b^2=a*((48+4096*a)*b+1)) (ha : ‖a‖=1) :
    ‖b‖ = 1 ∧ ‖a / b^2-1‖ ≤ 1/16 := by
  have hc : ‖(48:K₂)+4096*a‖ ≤ 1/16 := by
    refine (norm_add_le_max _ _).trans (max_le forty_norm ?_)
    rw [norm_mul,ha,dyadic_norm];norm_num
  have hb : ‖b‖ ≤ 1 := by
    by_contra! hh
    have hv : ‖(48+4096*a)*b+1‖ ≤ ‖b‖ := by
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      simpa using hh.le
    have ht : ‖b‖^2 ≤ ‖b‖ := by rw [← norm_pow,h,norm_mul,ha,one_mul]; exact hv
    nlinarith
  have hd : ‖(48+4096*a)*b‖ ≤ 1/16 := by
    rw [norm_mul];exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans hc
  have hp : ‖b^2‖=1 := by
    rw [h,norm_mul,ha,one_mul,add_comm,one_plus (by linarith)]
  constructor
  · rw [norm_pow] at hp;nlinarith [norm_nonneg b]
  have hn : b^2≠0 := norm_ne_zero_iff.mp (by rw [hp];norm_num)
  rw [div_sub_one hn,norm_div,hp,div_one,h,
    show a - a*((48+4096*a)*b+1) = -(a*((48+4096*a)*b)) by ring,
    norm_neg,norm_mul,ha,one_mul]
  exact hd

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
