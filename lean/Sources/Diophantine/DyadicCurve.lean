import DotsDyadicSize

/-! Only the elementary chord identities are used; no classification of
torsion, Mordell-Weil, local-global or density theorem is required. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace DotsDyadic
local notation "d₂" => padicNorm 2

def On (A B x y : ℚ) : Prop := y^2 = x^3+A*x^2+B*x

variable {A B x y X Y : ℚ}

lemma line (h : On A B x y) (m : ℚ)
    (hm : m*(2*y + m*(X-x))=X^2+X*x+x^2+A*(X+x)+B) :
    ∃ z, On A B (m^2-A-x-X) z := by
  let t := m^2-A-x-X
  refine ⟨y+m*(t-x),?_⟩
  unfold On at *
  dsimp [t]
  linear_combination h + (m^2-A-x-X-x)*hm

lemma tangent (h : On A B x y) (hy : y ≠ 0) :
    ∃ z, On A B ((x^2-B)^2/(4*y^2)) z := by
  let m := (3*x^2+2*A*x+B)/(2*y)
  have hm : m*(2*y)=3*x^2+2*A*x+B := div_mul_cancel₀ _ (by positivity)
  have hl := line (X:=x) h m (by linarith)
  have he : (x^2-B)^2/(4*y^2) = m^2-A-x-x := by
    rw [div_eq_iff (by positivity : (4:ℚ)*y^2 ≠ 0)]
    have hm2 := congrArg (fun z : ℚ => z^2) hm
    unfold On at h
    linear_combination (4*A+8*x)*h - hm2
  rwa [he]

lemma chord (h : On A B x y) (H : On A B X Y) (hne : X ≠ x) :
    ∃ t z, On A B t z ∧
      t*(X-x)^2 = x*X*(x+X+2*A)+B*(x+X)-2*y*Y ∧
      (t-x)*(X-x)^2 = (3*x^2+2*A*x+B)*(X-x)+2*y^2-2*y*Y := by
  let m := (Y-y)/(X-x)
  have hm : m*(X-x) = Y-y := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  have hL : m*(2*y + m*(X-x))=X^2+X*x+x^2+A*(X+x)+B := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [hm,mul_right_comm m,hm]
    unfold On at *
    linear_combination H-h
  obtain ⟨z,hz⟩ := line h _ hL
  refine ⟨_,z,hz,?_,?_⟩
  · unfold m;field_simp [sub_ne_zero.mpr hne]
    unfold On at *
    linear_combination h + H
  · unfold m;field_simp [sub_ne_zero.mpr hne]
    unfold On at *
    linear_combination H-h

def Large (A B x : ℚ) : Prop := 1 < d₂ x ∧ d₂ A < d₂ x ∧ d₂ B < d₂ x

theorem norm_y (h : On A B x y) (hx : Large A B x) :
    d₂ y ^ 2 = d₂ x ^ 3 := by
  obtain ⟨hx,ha,hb⟩ := hx
  have h0 : 0 < d₂ x := by linarith
  have hs : d₂ x < d₂ x ^ 2 := by nlinarith
  have h1 : d₂ (A*x^2)<d₂ (x^3) := by
    rw [padicNorm.mul,dpow,dpow,show d₂ x^3 = d₂ x * (d₂ x)^2 by ring]
    exact mul_lt_mul_of_pos_right ha (by positivity)
  have h2 : d₂ (B*x)<d₂ (x^3) := by
    rw [padicNorm.mul,dpow,pow_succ]
    exact mul_lt_mul_of_pos_right (hb.trans hs) h0
  rw [← dpow,h,add_assoc,dlead (dsum h1 h2),dpow]

theorem grow (h : On A B x y) (hx : Large A B x) :
    ∃ X Y, On A B X Y ∧ 0 < X ∧ d₂ X = 4*d₂ x := by
  have hy := norm_y h hx
  have hx0 := hx.1
  have hr : 0 < d₂ x := by linarith
  have hy0 : y ≠ 0 := by
    intro he
    rw [he,padicNorm.zero] at hy
    have : 0 < d₂ x^3 := by positivity
    linarith
  have hn : d₂ (x^2-B) = d₂ x ^ 2 := by
    rw [dsub (by rw [dpow];nlinarith [hx.2.2]),dpow]
  have hb : x^2-B ≠ 0 := by
    intro he
    rw [he,padicNorm.zero] at hn
    nlinarith
  obtain ⟨Y,hY⟩ := tangent h hy0
  refine ⟨_,Y,hY,by positivity,?_⟩
  rw [padicNorm.div,dpow,padicNorm.mul,dfour,dpow,hy,hn]
  field_simp

lemma root {p q : ℚ} (hp : 0 < p) (hq : 0 < q) :
    let k := modulus p q
    let x := -4*(p+q+p*q)
    let y := (4*k-x)*(p-q)
    On (ca k) (cb k) x y := by
  dsimp only [On, ca, cb, modulus]
  field_simp
  ring

theorem base_positive {p q : ℚ} (hp : 0 < p) (hq : 0 < q) (hp1 : p < 1) (hq1 : q < 1)
    (hne : p ≠ q) : 0 < doubleX p q ∧ ∃ y, On (ca (modulus p q)) (cb (modulus p q)) (doubleX p q) y := by
  have hpq : p*q-1 ≠ 0 := (sub_neg.mpr (lt_trans (mul_lt_of_lt_one_right hp hq1) hp1)).ne
  have hh : p-q ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨by unfold doubleX;positivity,?_⟩
  let k := modulus p q
  let x := -4*(p+q+p*q)
  let y := (4*k-x)*(p-q)
  have h0 : 0 < 4*k-x := by
    have hk : 0 < k := by unfold k modulus;positivity
    have hx : x < 0 := by unfold x;nlinarith [mul_pos hp hq]
    linarith
  have hne' : y ≠ 0 := mul_ne_zero h0.ne' hh
  have hx : x^2-cb k=4*(4*k-x)*(p*q-1) := by
    dsimp [x,k,cb,modulus]
    field_simp
    ring
  have he : doubleX p q = (x^2-cb k)^2/(4*y^2) := by
    rw [hx,doubleX]
    unfold y
    field_simp
  rw [he]
  exact tangent (root hp hq) hne'
end DotsDyadic
#print axioms DotsDyadic.grow
#print axioms DotsDyadic.base_positive

