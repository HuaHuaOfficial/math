import ReciprocalSums.DyadicPlaces.Near
import ReciprocalSums.DyadicPlaces.Back

/-! Add one coordinate without ever leaving the strict rational domain,
keeping the same dyadic non-unit size for two marked coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ReciprocalSums.Diophantine.Dyadic
local notation "d₂" => padicNorm 2

variable {p q : ℚ}

theorem append_pair (hp : 0 < p) (hq : 0 < q) (hp1 : p < 1) (hq1 : q < 1)
    (he : d₂ p = d₂ q) (hu : d₂ p ≠ 1) (hne : p ≠ q) :
    ∃ a b z : ℚ, (0 < a ∧ a < 1) ∧ (0 < b ∧ b < 1) ∧
      (0 < z ∧ z < 1) ∧ a+b+z=1+(p+q) ∧ 1/a+1/b+1/z=1+(1/p+1/q) ∧
      d₂ a = d₂ b ∧ d₂ a ≠ 1 := by
  let x := -4*(p+q+p*q)
  let k := modulus p q
  let T := 1+(1/p+1/q)
  let r := d₂ p
  have hT : 1 < T := by unfold T;linarith [one_div_pos.mpr hp,one_div_pos.mpr hq]
  have ht : 0 < T := by linarith
  have hk : 9 ≤ k := lower_modulus hp hq
  have hca : 0 ≤ ca k := by unfold ca;nlinarith
  have hcb : 1 ≤ cb k := by unfold cb;linarith
  have hx : x < 0 := by unfold x;nlinarith [mul_pos hp hq]
  have hxn : x ≠ 0 := hx.ne
  have hxn' : 4-x ≠ 0 := by linarith
  have hxr : 4*T*(p*q) = -x := by unfold x T;field_simp;ring
  have hzx : 4*k-x=T*(4-x) := by
    unfold k modulus x T
    field_simp
    ring
  have hr : 0 < r := dpos hp.ne'
  let η := min (min (d₂ x) (d₂ (4-x)))
    ((min 1 r)*(d₂ T)*(d₂ (4-x))/(d₂ (T-1)))
  have h1 : 0 < d₂ T := dpos ht.ne'
  have h2 : 0 < d₂ (T-1) := dpos (by linarith)
  have h3 := dpos hxn
  have h4 := dpos hxn'
  have hη : 0 < η := by unfold η;positivity
  have hε : 0 < (1-p)*(1-q)/4 := by
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hy : (4*k-x)*(p-q) ≠ 0 := mul_ne_zero (by linarith) (sub_ne_zero.mpr hne)
  obtain ⟨-,y0,hy0⟩ := base_positive hp hq hp1 hq1 hne
  have hx0 := escapes hp.ne' hq.ne' hne he hu
  obtain ⟨X,Y,HH,hlt,heps,heta⟩ :=
    move_left hca hcb (root hp hq) hx hy (joint_escape hca hcb hy0 hx0) hε hη
  let z := (4*k-X)/(T*(4-X))
  have hX : X < 0 := hlt.trans hx
  have hXp : 0 < 4-X := by linarith
  have hzd : 0 < T*(4-X) := mul_pos ht hXp
  have hz : 0 < z := div_pos (by linarith) hzd
  have hzx' : 1-z=(T-1)*(x-X)/(T*(4-X)) := by
    unfold z
    rw [eq_div_iff hzd.ne',sub_mul,div_mul_cancel₀ _ hzd.ne']
    linarith
  have hzb : z < 1 := by
    rw [←sub_pos,hzx']
    exact div_pos (mul_pos (sub_pos.mpr hT) (sub_pos.mpr hlt)) hzd
  have hzp : 1-z < (1-p)*(1-q)/4 := by
    refine lt_trans ?_ heps
    rw [hzx', div_lt_iff₀ hzd, mul_comm (T-1)]
    exact mul_lt_mul_of_pos_left (by nlinarith [mul_neg_of_pos_of_neg ht hX]) (sub_pos.mpr hlt)
  obtain ⟨a,b,hab,hab',hb⟩ := cubic_back hT (show k=(1+(p+q))*T from rfl) hX HH
  change a+b+z=1+(p+q) at hab
  change 4*T*(a*b) = -z*X at hab'
  change (a+b)*z+a*b=T*z*(a*b) at hb
  have hm : z*(p*q) ≤ a*b := by
    apply (mul_le_mul_iff_right₀ (show 0 < 4*T by positivity)).mp
    have hw := congrArg (fun a => z*a) hxr
    change z*(4*T*(p*q))=z*(-x) at hw
    linarith [mul_le_mul_of_nonneg_left hlt.le hz.le]
  have ha := ordinary_pair hp hq hp1 hq1 hab hm hz hzb hzp
  have hb' := ordinary_pair hp hq hp1 hq1
    (show b+a+z=1+(p+q) by linarith) (show z*(p*q)≤b*a by linarith) hz hzb hzp
  have hi : 1/a+1/b+1/z = T := by
    have ha0 := ha.1
    have hb0 := hb'.1
    field_simp
    linarith
  have hx2 : d₂ X = d₂ x := by
    exact same (by rw [←padicNorm.neg (p:=2) (X-x),neg_sub]
                   exact lt_of_lt_of_le heta ((min_le_left _ _).trans (min_le_left _ _)))
  have hx3 : d₂ (4-X)=d₂ (4-x) := by
    exact same (by rw [show 4-X-(4-x)=x-X by ring]
                   exact lt_of_lt_of_le heta ((min_le_left _ _).trans (min_le_right _ _)))
  have hzs : d₂ (1-z) < min 1 r := by
    rw [hzx',padicNorm.div,padicNorm.mul,padicNorm.mul,hx3,
      div_lt_iff₀ (by positivity),←mul_assoc,mul_comm (d₂ (T-1))]
    exact (lt_div_iff₀ h2).mp (lt_of_lt_of_le heta (min_le_right _ _))
  have hzn : d₂ z=1 := by
    refine (same (y:=1) (x:=z) ?_).trans padicNorm.one
    rw [padicNorm.one,←padicNorm.neg (p:=2) (z-1),neg_sub]
    exact lt_of_lt_of_le hzs (min_le_left _ _)
  have hsum : d₂ (a+b) ≤ r := by
    rw [show a+b=p+q+(1-z) by linarith]
    exact le_trans padicNorm.nonarchimedean (max_le
      (le_trans padicNorm.nonarchimedean (by unfold r;rw [he,max_self]))
      ((lt_of_lt_of_le hzs (min_le_right _ _)).le))
  have hprod : d₂ (a*b)=r*r := by
    have h₁ := congrArg (padicNorm 2) hab'
    have h₂ := congrArg (padicNorm 2) hxr
    rw [padicNorm.mul,padicNorm.mul _ X,padicNorm.neg,hzn,hx2,one_mul] at h₁
    rw [padicNorm.mul,padicNorm.mul p q,padicNorm.neg,←he] at h₂
    exact mul_left_cancel₀ (padicNorm.ne_zero (by positivity : 4*T ≠ 0)) (h₁.trans h₂.symm)
  have had := equal_pair hr hsum hprod
  have hbd := equal_pair hr (a:=b) (b:=a) (by rwa [add_comm]) (by rwa [mul_comm])
  exact ⟨a,b,z,ha,hb',⟨hz,hzb⟩,hab,hi,had.trans hbd.symm,fun e => hu (had.symm.trans e)⟩
end ReciprocalSums.Diophantine.Dyadic
