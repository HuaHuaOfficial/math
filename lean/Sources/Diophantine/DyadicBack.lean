import DotsDyadicCurve

/-! Recovering three coordinates from the cubic. The bounds on their
ordinary and dyadic sizes use only the sum and product of the first two. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace DotsDyadic
local notation "d₂" => padicNorm 2

variable {A B x y X Y t p q T a b z r : ℚ}

lemma lower_modulus (hp : 0 < p) (hq : 0 < q) : 9 ≤ modulus p q := by
  rw [modulus, show (1+(p+q))*(1+(1/p+1/q)) =
      9 + (p-1)^2/p + (q-1)^2/q + (p-q)^2/(p*q) by field_simp;ring]
  linarith [div_nonneg (sq_nonneg (p-1)) hp.le,div_nonneg (sq_nonneg (q-1)) hq.le,
    div_nonneg (sq_nonneg (p-q)) (mul_pos hp hq).le]

lemma cubic_back (hT : 1 < T) (hk : A = (1+(p+q))*T)
    (hx : x < 0) (h : On (ca A) (cb A) x y) :
    let z := (4*A-x)/(T*(4-x))
    ∃ a b, a+b+z=1+(p+q) ∧ 4*T*(a*b) = -z*x ∧ (a+b)*z+a*b=T*z*(a*b) := by
  let z := (4*A-x)/(T*(4-x))
  let u := (x*(1-A)+y)/(2*T*(4-x))
  let v := (x*(1-A)-y)/(2*T*(4-x))
  have ht : 0 < T := by linarith
  have hv : 0 < 4-x := by linarith
  have hprod : 4*T*(u*v) = -z*x := by
    dsimp [u,v,z]
    unfold On ca cb at h
    field_simp
    linear_combination -4*h
  refine ⟨u,v,?_,hprod,?_⟩
  · dsimp [u,v,z]
    rw [hk]
    field_simp
    <;> ring
  · have huv : u+v = x*(1-A)/(T*(4-x)) := by
      unfold u v
      field_simp
      <;> ring
    change (u+v)*z+u*v=T*z*(u*v)
    rw [huv,show u*v = (-z*x)/(4*T) from (eq_div_iff (by positivity : 4*T≠0)).mpr
      (by linarith)]
    dsimp [z]
    field_simp
    <;> ring

lemma ordinary_pair (hp : 0 < p) (hq : 0 < q) (hp1 : p < 1) (hq1 : q < 1)
    (hs : a+b+z=1+(p+q)) (hm : z*(p*q) ≤ a*b)
    (hz : 0 < z) (hz0 : z < 1) (hz' : 1-z < (1-p)*(1-q)/4) :
    0 < a ∧ a < 1 := by
  have hf : 0 < (1-p)*(1-q) := mul_pos (by linarith) (by linarith)
  have hb : 0 < a*b := (mul_pos hz (mul_pos hp hq)).trans_le hm
  have h1 : 0 < a+b := by linarith
  have h2 : a+b < 2 := by nlinarith [mul_lt_of_lt_one_right hp hq1]
  have h3 : 0 < (1-a)*(1-b) := by
    have hh : p*q < 1 := lt_trans (mul_lt_of_lt_one_right hp hq1) hp1
    have hr : z*(1+p*q) > (1-(1-p)*(1-q)/4)*(1+p*q) :=
      mul_lt_mul_of_pos_right (by linarith) (by nlinarith [mul_pos hp hq])
    linarith [mul_pos hf (sub_pos.mpr hh)]
  constructor
  · by_contra! hh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hh (show 0 ≤ b by linarith)]
  · by_contra! hh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 1-a ≤ 0 by linarith)
      (show 0 ≤ 1-b by linarith)]

lemma equal_pair (hr : 0 < r) (hs : d₂ (a+b) ≤ r) (hp : d₂ (a*b)=r*r) :
    d₂ a = r := by
  rw [padicNorm.mul] at hp
  have hn : d₂ a = d₂ b := by
    by_contra he
    rw [padicNorm.add_eq_max_of_ne he] at hs
    obtain ⟨ha,hb⟩ := max_le_iff.mp hs
    have ha' : r ≤ d₂ a := (mul_le_mul_iff_left₀ hr).mp
      (hp ▸ mul_le_mul_of_nonneg_left hb (padicNorm.nonneg _))
    have hb' : r ≤ d₂ b := (mul_le_mul_iff_right₀ hr).mp
      (hp ▸ mul_le_mul_of_nonneg_right ha (padicNorm.nonneg _))
    exact he ((le_antisymm ha ha').trans (le_antisymm hb hb').symm)
  rw [←hn] at hp
  nlinarith [padicNorm.nonneg (p:=2) a]

end DotsDyadic
#print axioms DotsDyadic.cubic_back
#print axioms DotsDyadic.ordinary_pair
#print axioms DotsDyadic.equal_pair

