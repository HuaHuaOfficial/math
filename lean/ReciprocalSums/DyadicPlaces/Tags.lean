import ReciprocalSums.DyadicPlaces.Back
import ReciprocalSums.DyadicPlaces.Oval

/-! The receiver for a mobile positive triple.  The scale of the third
entry is arbitrary. Neither it nor the first two have upper constraints. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ReciprocalSums.Diophantine.Dyadic
local notation "d₂" => padicNorm 2

structure Tags (a b c : ℚ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  he : d₂ a = d₂ b
  hn : d₂ b ≠ d₂ c
  hd : a ≠ b

structure Shape (S T a b c : ℚ) : Prop where
  hs : a+b+c=S
  hi : 1/a+1/b+1/c=T

def disc {K : Type} [CommRing K] (S T z : K) : K := (S-z)*(T*z-1)-4*z

variable {S T a b c x y : ℚ}

lemma disc_pair (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : Shape S T a b c) :
    (S-c)*disc S T c = (T*c-1)*(a-b)^2 := by
  obtain ⟨rfl,rfl⟩ := h
  unfold disc
  field_simp
  ring

lemma Shape.positive (h : Shape S T a b c) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    0 < S ∧ 0 < T ∧ c < S ∧ 1 < T*c := by
  have h₀ := h.hs
  have h₁ := h.hi
  have ht : 1/c < T := by linarith [one_div_pos.mpr ha,one_div_pos.mpr hb]
  exact ⟨by linarith, (one_div_pos.mpr hc).trans ht,by linarith,(div_lt_iff₀ hc).mp ht⟩

lemma Shape.disc_pos (h : Shape S T a b c) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : a ≠ b) : 0 < disc S T c := by
  obtain ⟨-,_,h₁,h₂⟩ := h.positive ha hb hc
  apply pos_of_mul_pos_right _ (sub_pos.mpr h₁).le
  rw [disc_pair ha hb hc h]
  exact mul_pos (sub_pos.mpr h₂) (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))

theorem base_nonzero {p q : ℚ} (hp : 0 < p) (hq : 0 < q) (hpq : p*q-1 ≠ 0)
    (hne : p ≠ q) : 0 < doubleX p q ∧ ∃ y, On (ca (modulus p q)) (cb (modulus p q)) (doubleX p q) y := by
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

def absc (S T c : ℚ) : ℚ := 4*T*(c-S)/(T*c-1)

lemma absc_tag (h : Shape S T a b c) (t : Tags a b c) :
    let x := absc S T c
    let k := S*T
    9 ≤ k ∧ x < 0 ∧ (T*c-1)*x=4*T*(c-S) ∧
    4*T*(a*b) = -c*x ∧
    (∃ y, On (ca k) (cb k) x y) ∧
    (∀ M : ℚ, 0 < M → ∃ X Y, On (ca k) (cb k) X Y ∧ M < X ∧ M < d₂ X) := by
  let p := a/c
  let q := b/c
  let x := absc S T c
  let k := S*T
  obtain ⟨ha,hb,hc,he,hn,hd⟩ := t
  have hp : 0 < p := div_pos ha hc
  have hq : 0 < q := div_pos hb hc
  have hv : d₂ p = d₂ q := by unfold p q;rw [padicNorm.div,padicNorm.div,he]
  have hu : d₂ p ≠ 1 := by
    unfold p
    rw [padicNorm.div,he]
    exact mt (div_eq_one_iff_eq (padicNorm.ne_zero hc.ne')).mp hn
  have hd' : p ≠ q := mt (div_left_inj₀ hc.ne').mp hd
  have hpq : p*q-1 ≠ 0 := by
    intro hh
    have h₀ := congrArg (padicNorm 2) (sub_eq_zero.mp hh)
    rw [padicNorm.mul,←hv,padicNorm.one] at h₀
    apply hu
    nlinarith [padicNorm.nonneg (p:=2) p]
  have hk : k=modulus p q := by
    unfold k modulus p q
    rw [←h.hs,←h.hi]
    field_simp
    ring
  have c0 : 0 < T*c-1 := sub_pos.mpr (h.positive ha hb hc).2.2.2
  have hxx : (T*c-1)*x=4*T*(c-S) := mul_div_cancel₀ _ c0.ne'
  have hx : x = -4*(p+q+p*q) := by
    apply mul_left_cancel₀ c0.ne'
    rw [hxx,←h.hs,←h.hi]
    unfold p q
    field_simp
    ring
  have hprod : 4*T*(a*b) = -c*x := by
    rw [hx,←h.hi]
    unfold p q
    field_simp
    ring
  have hk9 : 9 ≤ k := hk.symm ▸ lower_modulus hp hq
  have hx0 : x < 0 := by rw [hx];nlinarith [mul_pos hp hq]
  refine ⟨hk9,hx0,hxx,hprod,?_,?_⟩
  · change ∃ y, On (ca k) (cb k) x y
    rw [hx,hk]
    exact ⟨_,root hp hq⟩
  · obtain ⟨-,y₀,h₀⟩ := base_nonzero hp hq hpq hd'
    have h1 : 0 ≤ ca (modulus p q) := by
      unfold ca
      nlinarith [lower_modulus hp hq]
    have h2 : 1 ≤ cb (modulus p q) := by unfold cb;linarith [lower_modulus hp hq]
    change ∀ M : ℚ, 0 < M → ∃ X Y, On (ca k) (cb k) X Y ∧ M < X ∧ M < d₂ X
    rw [hk]
    exact joint_escape h1 h2 h₀ (escapes hp.ne' hq.ne' hd' hv hu)

lemma absc_good {z : ℚ} (ht : 0 < T) (h : 1 < T*z) (hd : 0 ≤ disc S T z) :
    absc S T z ^ 2+ca (S*T)*absc S T z+cb (S*T)≤0 := by
  have he : (absc S T z ^ 2+ca (S*T)*absc S T z+cb (S*T))*(T*z-1)^2
      = -4*T*(S*T-1)^2*disc S T z := by
    unfold absc ca cb disc
    field_simp [show T*z-1 ≠ 0 by linarith]
    ring
  apply nonpos_of_mul_nonpos_left _ (sq_pos_of_pos (sub_pos.mpr h))
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) hd
end ReciprocalSums.Diophantine.Dyadic
