import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
H-Ex22. This is the rational geometry at one actual point of the
crossed leaf. K need not be a square. The same r,s are used in both
readings, the equation and all five coordinates.
-/
namespace DotsLift.CrossX
set_option autoImplicit false
set_option maxHeartbeats 1250000
open Finset

def B (a b : ℚ) : ℚ := b^2-a^2
def C (a b : ℚ) : ℚ := b^2+3*a^2
def N (a b r s : ℚ) : ℚ := b^2*s-a^2*r
def T (K a b r s : ℚ) : ℚ := a^2*B a b*K*(s-r)-C a b*N a b r s
def P (K a b r s : ℚ) : ℚ := a^2*T K a b r s-B a b*C a b*N a b r s
def Q (K a b r s : ℚ) : ℚ := r*P K a b r s-(B a b)^2*(s-r)*N a b r s
def alpha (K a b r s : ℚ) : ℚ := r*P K a b r s/(a^2*s*T K a b r s)
def beta (K a b r s : ℚ) : ℚ := Q K a b r s/(a^2*s*T K a b r s)
def D₀ (K a b r s : ℚ) : ℚ := T K a b r s/(B a b*N a b r s)

def Hit (p A E Z Y u : ℚ) : Prop :=
  0 < Z ∧ Z < A ∧ Z = p * u^2 ∧ Y^2 = Z * (Z-A) * (Z-E)

structure Reading (K a b r s Z Y u w : ℚ) : Prop where
  first : Z = (r/s)*u^2
  second : Z-alpha K a b r s = -2*r*s*(s-r)*N a b r s*w^2
  first_ne : u ≠ 0
  second_ne : w ≠ 0
  point : Y^2 = Z*(Z-alpha K a b r s)*(Z-beta K a b r s)

def Ready (K J u c p : ℚ) : Prop :=
  ∃ x : Fin 5 → ℚ, (∀ i, 0 < x i) ∧ (∑ i, x i) * (∑ i, (x i)⁻¹) = K ∧
    x 0 = J*(1+u)/2 ∧ x 1 = J*(1-u)/2 ∧ x 4 = 1+4/(J*(1-u^2)-4) ∧
    x 2 + x 3 = 4*(J*(1-u^2)-4-c)/(c*(J*(1-u^2)-4)) ∧
    (x 2)⁻¹+(x 3)⁻¹ = c/(1-p)

theorem B_pos {a b : ℚ} (ha : 0 < a) (hab : a < b) : 0 < B a b := by
  have hb : 0 < b := ha.trans hab
  rw [show B a b = (b-a)*(b+a) by unfold B; ring]
  exact mul_pos (sub_pos.mpr hab) (add_pos hb ha)

theorem N_pos {a b r s : ℚ} (ha : 0 < a) (hab : a < b) (hr : 0 < r) (hrs : r < s) :
    0 < N a b r s := by
  rw [show N a b r s = B a b*s+a^2*(s-r) by unfold B N; ring]
  exact add_pos (mul_pos (B_pos ha hab) (hr.trans hrs))
    (mul_pos (pow_pos ha _) (sub_pos.mpr hrs))

theorem Reading.hit {K a b r s Z Y u w : ℚ}
    (h : Reading K a b r s Z Y u w)
    (ha : 0 < a) (hab : a < b) (hr : 0 < r) (hrs : r < s) :
    Hit (r/s) (alpha K a b r s) (beta K a b r s) Z Y u := by
  have hs := hr.trans hrs
  have hn := N_pos ha hab hr hrs
  have hu := sub_pos.mpr hrs
  refine ⟨?_,?_,h.first,h.point⟩
  · rw [h.first]
    exact mul_pos (div_pos hr hs) (sq_pos_of_ne_zero h.first_ne)
  · apply sub_neg.mp
    rw [h.second]
    have hw := sq_pos_of_ne_zero h.second_ne
    have hg : 0 < 2*r*s*(s-r)*N a b r s*w^2 := by positivity
    rw [neg_mul, neg_mul, neg_mul, neg_mul, neg_mul]
    linarith only [hg]

private theorem pair {A B u : ℚ} (hA : 0 < A) (hB : 0 < B)
    (h : A * B * (1-u^2) = 4) :
    ∃ a b : ℚ, 0 < a ∧ 0 < b ∧ a+b=A ∧ a⁻¹+b⁻¹=B ∧ a=A*(1+u)/2 ∧ b=A*(1-u)/2 := by
  have hu : 0 < 1-u^2 :=
    pos_of_mul_pos_right (by rw [h]; norm_num : 0 < A * B * (1-u^2)) (by positivity)
  have hu1 : 0 < 1+u := by nlinarith only [hu, sq_nonneg (1+u)]
  have hu2 : 0 < 1-u := by nlinarith only [hu, sq_nonneg (1-u)]
  let a := A*(1+u)/2
  let b := A*(1-u)/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hs : a+b=A := by dsimp [a,b]; ring
  have hx : B*(a*b)=A := by
    dsimp [a,b]
    linear_combination A / 4 * h
  refine ⟨a,b,ha,hb,hs,?_,rfl,rfl⟩
  apply mul_right_cancel₀ (mul_ne_zero ha.ne' hb.ne')
  rw [hx, ← hs]
  field_simp
  ring

private theorem assemble {K J c k u w p : ℚ}
    (hp : p < 1) (hc : 0 < c) (hj : 0 < J)
    (hK : (J+1+4/c)*(1+c/(1-p)) = K)
    (hk : c < k) (hu : J * (1-u^2) = k+4)
    (hw : (k-c)*(1-w^2) = (1-p)*k) : Ready K J u c p := by
  have hkp := hc.trans hk
  have hkd := sub_pos.mpr hk
  have hp' := sub_pos.mpr hp
  let G := 4/(k+4)
  let L := 4*(1/c-1/k)
  let M := c/(1-p)
  let t := 1+4/k
  have hg : 0 < G := by dsimp [G]; positivity
  have hl : 0 < L := by
    rw [show L = 4*(k-c)/(c*k) by dsimp [L]; field_simp]
    positivity
  have hm : 0 < M := by dsimp [M]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have h1 : J*G*(1-u^2)=4 := by
    dsimp [G]
    calc
      _ = 4*(J*(1-u^2))/(k+4) := by field_simp
      _ = 4 := by rw [hu]; field_simp
  have h2 : L*M*(1-w^2)=4 := by
    dsimp [L,M]
    calc
      _ = 4*((k-c)*(1-w^2))/((1-p)*k) := by field_simp
      _ = 4 := by rw [hw]; field_simp
  obtain ⟨a,b,ha,hb,hab,hab',hfa,hfb⟩ := pair hj hg h1
  obtain ⟨d,e,hd,he,hde,hde',_⟩ := pair hl hm h2
  let x : Fin 5 → ℚ := ![a,b,d,e,t]
  have hs : (∑ i, x i) = J+1+4/c := by
    rw [Fin.sum_univ_five]
    change a+b+d+e+t=_
    rw [add_assoc (a+b) d e, hab, hde]
    dsimp [L,t]
    ring
  have hi : (∑ i, (x i)⁻¹) = 1+c/(1-p) := by
    rw [Fin.sum_univ_five]
    change a⁻¹+b⁻¹+d⁻¹+e⁻¹+t⁻¹=_
    rw [add_assoc (a⁻¹+b⁻¹) d⁻¹ e⁻¹, hab', hde']
    rw [show t = (k+4)/k by dsimp [t]; field_simp, inv_div]
    dsimp [G,M]
    field_simp; ring
  refine ⟨x,?_,by rw [hs,hi,hK],hfa,hfb,?_,?_,hde'⟩
  · intro i
    fin_cases i <;> first | exact ha | exact hb | exact hd | exact he | exact ht
  · change 1+4/k = _
    rw [hu,add_sub_cancel_right]
  · change d+e=_
    rw [hde,hu,add_sub_cancel_right]
    dsimp [L]
    field_simp

theorem hit_to_seed {K J c A E p Z Y u : ℚ}
    (hp : 0 < p) (hp1 : p < 1) (hc : 0 < c) (hj : 0 < J)
    (hK : (J+1+4/c)*(1+c/(1-p)) = K)
    (hA : J*A = p*(J-(c+4))) (hE : J*E = p*(J-4)-c)
    (hit : Hit p A E Z Y u) : Ready K J u c p := by
  obtain ⟨hz,hza,hu,hy⟩ := hit
  have hu0 : u ≠ 0 := by
    intro he
    rw [he] at hu
    norm_num at hu
    exact hz.ne' hu
  have ha : 0 < A-Z := sub_pos.mpr hza
  let k := J*(1-u^2)-4
  let w := Y/(u*(A-Z))
  have hax : J*(A-Z) = p*(k-c) := by
    dsimp [k]
    linear_combination hA - J*hu
  have hex : J*(E-Z) = p*k-c := by
    dsimp [k]
    linear_combination hE - J*hu
  have hk : c < k :=
    sub_pos.mp (pos_of_mul_pos_right (by rw [← hax]; positivity :
      0 < p*(k-c)) hp.le)
  have hw : w^2*(A-Z) = p*(E-Z) := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hu0) ha.ne')
    calc
      _ = Y^2 := by dsimp [w]; field_simp
      _ = _ := by rw [hy,hu]; ring
  refine assemble (u := u) (w := w) hp1 hc hj hK hk ?_ ?_
  · dsimp [k]; ring
  · apply mul_left_cancel₀ hp.ne'
    linear_combination w^2*hax - J*hw - p*hex

theorem left_relation {K a b r s : ℚ}
    (ha : 0 < a) (hab : a < b) (hr : 0 < r) (hrs : r < s)
    (ht : 0 < T K a b r s) :
    D₀ K a b r s * alpha K a b r s =
      (r/s)*(D₀ K a b r s - (B a b/a^2+4)) := by
  have hs := hr.trans hrs
  have hb := B_pos ha hab
  have hn := N_pos ha hab hr hrs
  unfold D₀ alpha P
  field_simp
  simp only [B,C]
  ring

theorem crossing {K a b r s Z Y u w : ℚ}
    (ha : 0 < a) (hab : a < b) (hr : 0 < r) (hrs : r < s)
    (ht : 0 < T K a b r s) (point : Reading K a b r s Z Y u w) :
    Ready K (D₀ K a b r s) u (B a b/a^2) (r/s) := by
  have hs := hr.trans hrs
  have hu := sub_pos.mpr hrs
  have hb := B_pos ha hab
  have hn := N_pos ha hab hr hrs
  have hj : 0 < D₀ K a b r s := div_pos ht (mul_pos hb hn)
  have hp : r/s < 1 := (div_lt_iff₀ hs).mpr (by simpa only [one_mul] using hrs)
  have hc : 0 < B a b / a^2 := div_pos hb (pow_pos ha _)
  refine hit_to_seed (div_pos hr hs) hp hc hj ?_ (left_relation ha hab hr hrs ht) ?_
    (point.hit ha hab hr hrs)
  · rw [show 1-r/s = (s-r)/s by field_simp]
    unfold D₀
    field_simp
    unfold T
    simp only [N,C,B]
    ring
  · unfold D₀ beta Q P
    field_simp
    simp only [B,C]
    ring

theorem product_of_reading {K a b r s Z Y u w : ℚ}
    (ha : 0 < a) (hab : a < b) (hr : 0 < r) (hrs : r < s)
    (ht : 0 < T K a b r s) (point : Reading K a b r s Z Y u w) :
    ∃ x : Fin 5 → ℚ, (∀ i, 0 < x i) ∧ (∑ i, x i) * (∑ i, (x i)⁻¹) = K := by
  obtain ⟨x,hx,he,_⟩ := crossing ha hab hr hrs ht point
  exact ⟨x,hx,he⟩

#print axioms B_pos
#print axioms N_pos
#print axioms Reading.hit
#print axioms hit_to_seed
#print axioms crossing
#print axioms product_of_reading
end DotsLift.CrossX
