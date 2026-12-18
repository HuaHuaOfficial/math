import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Local affine descent images over ℚ₂. No imported claims about the conjecture. -/
namespace FiveTermTwo

open Polynomial

def J (l m X Y : ℚ_[2]) : Prop :=
  Y^2 = X * (X^2 + 2*(1+m)*X + l^2)

def J' (m U V : ℚ_[2]) : Prop :=
  V^2 = U*(U-1)*(U-m)

lemma norm_two : ‖(2 : ℚ_[2])‖ = (1 / 2 : ℝ) := by
  simpa using (Padic.norm_p (p := 2))

lemma norm_four : ‖(4 : ℚ_[2])‖ = (1 / 4 : ℝ) := by
  rw [show (4 : ℚ_[2]) = 2^2 by norm_num, norm_pow, norm_two]
  norm_num

lemma norm_five : ‖(5 : ℚ_[2])‖ = (1 : ℝ) := by
  simpa using (Padic.norm_natCast_eq_one_iff (p := 2) (n := 5)).mpr (by decide)

lemma unit_sub_one {x : ℚ_[2]} (h : ‖x‖ = 1) : ‖x - 1‖ < 1 := by
  let z : ℤ_[2] := ⟨x,h.le⟩
  have hn : ‖z‖ = 1 := h
  have hpos : z.zmodRepr ≠ 0 :=
    (PadicInt.norm_natCast_zmodRepr_eq_one_iff_ne z).mp
      (PadicInt.norm_natCast_zmodRepr_eq_one_iff.mpr hn)
  have hlt := z.zmodRepr_lt_p
  have he : z.zmodRepr = 1 := by omega
  have hh := z.norm_sub_zmodRepr_lt_one
  rw [he, Nat.cast_one] at hh
  exact hh

lemma norm_one_close {x : ℚ_[2]} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have ht : ‖x - 1‖ < ‖(1 : ℚ_[2])‖ := by simpa
  simpa using Padic.norm_eq_of_norm_sub_lt_right ht

/-- The square class at distance strictly smaller than 1/4 from 1. -/
lemma square_close {x : ℚ_[2]} (h : ‖x - 1‖ < (1/4:ℝ)) : ∃ r, r^2 = x := by
  have hx := norm_one_close (show ‖x - 1‖ < 1 by linarith)
  let z : ℤ_[2] := ⟨x, hx.le⟩
  let F : Polynomial ℤ_[2] := X^2 - C z
  have htwo : ‖(2 : ℤ_[2])‖ = (1/2:ℝ) := by
    simpa using (PadicInt.norm_p (p := 2))
  have hev : F.aeval (1 : ℤ_[2]) = 1 - z := by simp [F]
  have hd : F.derivative.aeval (1 : ℤ_[2]) = 2 := by norm_num [F]
  have ht : ‖F.aeval (1 : ℤ_[2])‖ < ‖F.derivative.aeval (1 : ℤ_[2])‖ ^ 2 := by
    rw [hev, hd, htwo, norm_sub_rev]
    rw [show (1/2:ℝ)^2 = 1/4 by norm_num]
    exact h
  obtain ⟨r, hr, _⟩ := hensels_lemma ht
  have hq : r^2 = z := sub_eq_zero.mp (by simpa [F] using hr)
  exact ⟨r, congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) hq⟩


lemma norm_le_half {x : ℚ_[2]} (h : ‖x‖ < 1) : ‖x‖ ≤ (1/2:ℝ) := by
  have hh := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one x 0).mp (by simpa)
  norm_num at hh ⊢
  exact hh

lemma unit_add_one {x : ℚ_[2]} (h : ‖x‖ = 1) : ‖x + 1‖ < 1 := by
  have hh := unit_sub_one (x := -x) (by simpa)
  rw [show -x - 1 = -(x+1) by ring, norm_neg] at hh
  exact hh

lemma sq_unit_close {x : ℚ_[2]} (h : ‖x‖ = 1) : ‖x^2 - 1‖ < (1/4:ℝ) := by
  have ha := norm_le_half (unit_sub_one h)
  have hb := norm_le_half (unit_add_one h)
  rw [show x^2 - 1 = (x-1)*(x+1) by ring, norm_mul]
  rcases lt_or_eq_of_le ha with hl | he
  · nlinarith [mul_nonneg (norm_nonneg (x-1)) (sub_nonneg.mpr hb)]
  · have hu : ‖(x-1)/2‖ = 1 := by rw [norm_div, he, norm_two]; norm_num
    have hh := unit_add_one hu
    rw [show (x-1)/2+1 = (x+1)/2 by ring, norm_div, norm_two] at hh
    rw [he]
    linarith

lemma five_not_square : ¬ ∃ x : ℚ_[2], x^2 = 5 := by
  rintro ⟨x,hx⟩
  have hx' := congrArg norm hx
  rw [norm_pow,norm_five] at hx'
  have hu : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  have ht := sq_unit_close hu
  rw [hx, show (5:ℚ_[2]) - 1 = 4 by norm_num,norm_four] at ht
  exact (lt_irrefl _ ht)

lemma five_class {x : ℚ_[2]} (h : ‖x - 1‖ = (1/4:ℝ)) :
    ∃ r : ℚ_[2], 5*r^2 = x := by
  have hu : ‖(x-1)/4‖ = 1 := by rw [norm_div,h,norm_four]; norm_num
  have hh := unit_sub_one hu
  rw [show (x-1)/4 - 1 = (x-5)/4 by ring,norm_div,norm_four] at hh
  have ht : ‖x/5-1‖ < (1/4:ℝ) := by
    rw [show x/5-1 = (x-5)/5 by ring,norm_div,norm_five]
    linarith
  obtain ⟨r,hr⟩ := square_close ht
  exact ⟨r, by rw [hr]; ring⟩

lemma norm_v4 {l : ℚ_[2]} (h : l.valuation = 4) : ‖l‖ = (1/16:ℝ) := by
  have hl : l ≠ 0 := by rintro rfl; simp at h
  rw [Padic.norm_eq_zpow_neg_valuation hl,h]
  norm_num

lemma norm_v5 {l : ℚ_[2]} (h : 5 ≤ l.valuation) : ‖l‖ ≤ (1/32:ℝ) := by
  have hl : l ≠ 0 := by rintro rfl; simp at h
  rw [Padic.norm_eq_zpow_neg_valuation hl]
  have hh := (zpow_right_strictMono₀ (show (1:ℝ)<2 by norm_num)).monotone
    (show -l.valuation ≤ -(5:ℤ) by omega)
  norm_num at hh ⊢
  exact hh


/-- Kummer class of the special zero point on J'. -/
theorem mu_square {l m : ℚ_[2]} (hs : l + m = 1) (h4 : 4 ≤ l.valuation) :
    ∃ r : ℚ_[2], r^2 = m := by
  apply square_close
  rw [show m-1 = -l by linear_combination hs, norm_neg]
  rcases lt_or_eq_of_le h4 with h | h
  · linarith [norm_v5 (l := l) (by omega)]
  · rw [norm_v4 h.symm]; norm_num

lemma D_ratio {l m U V : ℚ_[2]} (hs : l + m = 1) (hv : J' m U V)
    (h : ‖l‖ < 1/4 * ‖U - 1‖) : ∃ r : ℚ_[2], r^2 = U := by
  have hp : 0 < ‖U - 1‖ := by linarith [norm_nonneg l]
  have hn : U - 1 ≠ 0 := norm_pos_iff.mp hp
  have hr : ‖(U-m)/(U-1)-1‖ < (1/4:ℝ) := by
    rw [div_sub_one hn,show U-m-(U-1)=l by linear_combination -hs, norm_div]
    exact (div_lt_iff₀ hp).mpr h
  obtain ⟨r,hr2⟩ := square_close hr
  have hr0 : r ≠ 0 := by
    intro h0
    rw [← hr2,h0] at hr
    norm_num at hr
  refine ⟨V/((U-1)*r), ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero hn hr0)), mul_pow, hr2, hv]
  field_simp

/-- All nonzero affine J' coordinates are squares at v₂(l) ≥ 5. -/
theorem D_v5 {l m U V : ℚ_[2]} (hs : l+m=1) (h5 : 5 ≤ l.valuation)
    (hv : J' m U V) : ∃ r : ℚ_[2], r^2=U := by
  rcases lt_or_ge ‖U-1‖ (1/4:ℝ) with h | h
  · exact square_close h
  · exact D_ratio hs hv (by linarith [norm_v5 h5])

/-- The only possible nonzero affine classes at v₂(l)=4 are 1 and 5. -/
theorem D_v4 {l m U V : ℚ_[2]} (hs : l+m=1) (h4 : l.valuation=4)
    (hv : J' m U V) : (∃ r : ℚ_[2], r^2=U) ∨ ∃ r : ℚ_[2], 5*r^2=U := by
  rcases lt_trichotomy ‖U-1‖ (1/4:ℝ) with h | h | h
  · exact Or.inl (square_close h)
  · exact Or.inr (five_class h)
  · exact Or.inl (D_ratio hs hv (by linarith [norm_v4 h4]))

/-- A genuine point with x-coordinate 5. The 1-class is represented by (1,0). -/
theorem D_v4_five {l m : ℚ_[2]} (hs : l+m=1) (h4 : l.valuation=4) :
    ∃ V : ℚ_[2], J' m 5 V := by
  have hh : ‖1+l/4-1‖ = (1/4:ℝ) := by
    rw [show 1+l/4-1 = l/4 by ring,norm_div,norm_v4 h4,norm_four]
    norm_num
  obtain ⟨r,hr⟩ := five_class hh
  refine ⟨20*r, ?_⟩
  unfold J'
  linear_combination 80*hr + 20*hs

theorem D_one (m : ℚ_[2]) : J' m 1 0 := by simp [J']


def DRep (m d : ℚ_[2]) : Prop := ∃ r V : ℚ_[2], r≠0 ∧ J' m (d*r^2) V

lemma D_one_class {m d : ℚ_[2]} (hd : d≠0) (h : ∃ t : ℚ_[2], t^2 = d) :
    DRep m d := by
  obtain ⟨t,ht⟩ := h
  have ht0 : t≠0 := by intro e; apply hd; rw [← ht,e]; norm_num
  refine ⟨t⁻¹,0,inv_ne_zero ht0,?_⟩
  rw [← ht,show t^2*(t⁻¹)^2 = 1 by field_simp]
  exact D_one m

theorem D_v4_iff {l m d : ℚ_[2]} (hs : l+m=1) (h4 : l.valuation=4) (hd : d≠0) :
    DRep m d ↔ (∃ t : ℚ_[2], t^2=d) ∨ ∃ t : ℚ_[2], 5*t^2=d := by
  constructor
  · rintro ⟨r,V,hr,hv⟩
    rcases D_v4 hs h4 hv with ⟨s,hs'⟩ | ⟨s,hs'⟩
    · exact Or.inl ⟨s/r,by rw [div_pow,hs']; field_simp⟩
    · exact Or.inr ⟨s/r,by rw [div_pow,← mul_div_assoc,hs']; field_simp⟩
  · rintro (h|⟨t,ht⟩)
    · exact D_one_class hd h
    · have ht0 : t≠0 := by intro e; apply hd; rw [← ht,e]; norm_num
      obtain ⟨V,hV⟩ := D_v4_five hs h4
      refine ⟨t⁻¹,V,inv_ne_zero ht0,?_⟩
      rw [← ht,show 5*t^2*(t⁻¹)^2 = 5 by field_simp]
      exact hV

theorem D_v5_iff {l m d : ℚ_[2]} (hs : l+m=1) (h5 : 5 ≤ l.valuation) (hd : d≠0) :
    DRep m d ↔ ∃ t : ℚ_[2], t^2=d := by
  refine ⟨?_,D_one_class hd⟩
  rintro ⟨r,V,hr,hv⟩
  obtain ⟨s,hs'⟩ := D_v5 hs h5 hv
  exact ⟨s/r,by rw [div_pow,hs']; field_simp⟩


/-- Elementary chord law. The third coordinate represents the product class. -/
theorem chord {F : Type*} [Field F] {A B x y u v : F}
    (hx : y^2=x*(x^2+A*x+B)) (hu : v^2=u*(u^2+A*u+B))
    (hne : x≠u) (hb : x*v≠u*y) :
    ∃ z w b : F, w^2=z*(z^2+A*z+B) ∧ x*u*z=b^2 ∧ b≠0 := by
  let a := (y-v)/(x-u)
  let b := y-a*x
  let z := a^2-A-x-u
  have ht : a*(x-u)=y-v := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  have hb' : b≠0 := by
    intro h0
    apply hb
    unfold b at h0
    linear_combination (x-u)*h0 + x*ht
  have h1 : (a*x+b)^2=x*(x^2+A*x+B) := by rw [show a*x+b=y by unfold b; ring, hx]
  have h2 : (a*u+b)^2=u*(u^2+A*u+B) := by
    rw [show a*u+b=v by unfold b; linear_combination -ht, hu]
  have hd : B-2*a*b-x*u-(x+u)*z=0 := by
    apply (mul_eq_zero.mp (show (x-u)*(B-2*a*b-x*u-(x+u)*z)=0 from ?_)).resolve_left
      (sub_ne_zero.mpr hne)
    unfold z
    linear_combination h2 - h1
  have hp : x*u*z=b^2 := by
    unfold z at hd ⊢
    linear_combination -h1 - x*hd
  refine ⟨z, a*z+b, b, ?_, hp, hb'⟩
  unfold z at hd hp ⊢
  linear_combination -(a^2-A-x-u)*hd - hp


lemma norm_same_square {x z : ℚ_[2]} (h : ‖x‖ = ‖z^2‖) :
    Even x.valuation := by
  by_cases hx : x = 0
  · simp [hx]
  have hz : z^2 ≠ 0 := norm_ne_zero_iff.mp (by rw [← h]; exact norm_ne_zero_iff.mpr hx)
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hz] at h
  norm_num only [Nat.cast_ofNat] at h
  have hv := (zpow_right_strictMono₀ (show (1:ℝ)<2 by norm_num)).injective h
  rw [Padic.valuation_pow] at hv
  refine ⟨z.valuation, ?_⟩
  norm_num at hv
  omega

/-- If |w²−4| is not tiny, its norm is itself the norm of a square:
the apparent middle case |w|=1/2 forces |w²−4|<1/16. -/
lemma difference_square_norm {w : ℚ_[2]} (h : 1/16 ≤ ‖w^2-4‖) :
    ∃ z : ℚ_[2], ‖w^2-4‖ = ‖z^2‖ := by
  rcases lt_trichotomy ‖w^2‖ (1/4:ℝ) with hl|he|hg
  · refine ⟨2, ?_⟩
    rw [show (2:ℚ_[2])^2=4 by norm_num, ← norm_neg (4:ℚ_[2])]
    apply Padic.norm_eq_of_norm_sub_lt_right
    rw [show w^2-4-(-4)=w^2 by ring,norm_neg,norm_four]
    exact hl
  · rw [norm_pow] at he
    have hu : ‖w/2‖=1 := by
      rw [norm_div,norm_two]
      have ht : ‖w‖ = 1/2 := by nlinarith [norm_nonneg w]
      rw [ht]; norm_num
    have ht := sq_unit_close hu
    rw [show (w/2)^2-1 = (w^2-4)/4 by ring, norm_div, norm_four] at ht
    linarith
  · refine ⟨w, ?_⟩
    apply Padic.norm_eq_of_norm_sub_lt_right
    rw [show w^2-4-w^2 = -4 by ring,norm_neg,norm_four]
    exact hg

lemma dominant_even {l w x y : ℚ_[2]} (hl : ‖l‖ = 1/16)
    (hp : ‖x‖ * ‖y‖ = 1/256) (hxy : ‖y‖ ≤ ‖x‖)
    (hw : w^2 = 4-2*l+x+y) : Even x.valuation := by
  have hx : 1/16 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
  have hy : ‖y‖ ≤ 1/16 := by nlinarith [norm_nonneg y]
  rcases lt_or_eq_of_le hx with hgt|he
  · have hd : ‖w^2-4‖ = ‖x‖ := by
      apply Padic.norm_eq_of_norm_sub_lt_right
      rw [hw, show (4-2*l+x+y)-4-x=-(2*l)+y by ring]
      refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt ?_ (lt_of_le_of_lt hy hgt))
      rw [norm_neg,norm_mul,norm_two,hl]
      linarith
    obtain ⟨z,hz⟩ := difference_square_norm (w := w) (by rw [hd]; exact hx)
    exact norm_same_square (hd.symm.trans hz)
  · exact norm_same_square (z := 4) (by rw [norm_pow,norm_four,← he]; norm_num)

/-- Every nonzero affine coordinate on J has even valuation for v₂(l)=4.
No local Tate pairing or local cardinality theorem is needed. -/
theorem B_v4_even {l m X Y : ℚ_[2]} (hs : l+m=1) (h4 : l.valuation=4)
    (hX : X≠0) (hv : J l m X Y) : Even X.valuation := by
  have hl := norm_v4 h4
  have h0 : l≠0 := by intro h0; rw [h0,norm_zero] at hl; norm_num at hl
  let u := l^2/X
  have hu : u*X = l^2 := div_mul_cancel₀ _ hX
  have hp : ‖u‖ * ‖X‖ = 1/256 := by rw [← norm_mul,hu,norm_pow,hl]; norm_num
  have hw : (Y/X)^2 = 4-2*l+X+u := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hX)]
    unfold J at hv
    linear_combination hv + 2*X^2*hs - X*hu
  rcases le_total ‖u‖ ‖X‖ with hx|hx
  · exact dominant_even hl (by rw [mul_comm]; exact hp) hx hw
  · obtain ⟨n,hn⟩ := dominant_even hl hp hx
      (show (Y/X)^2 = 4-2*l+u+X by rw [hw]; ring)
    have hu0 : u≠0 := div_ne_zero (pow_ne_zero _ h0) hX
    have hh := congrArg Padic.valuation hu
    rw [Padic.valuation_mul hu0 hX, Padic.valuation_pow] at hh
    norm_num at hh
    exact ⟨l.valuation-n,by omega⟩


/-- A direct lift on J. The condition makes the completed-square parameter 1 mod 8. -/
lemma B_lift {l m X : ℚ_[2]} (hs : l+m=1) (hl : ‖l‖ ≤ 1/16)
    (hX : X≠0) (he : ‖X + l^2/X‖ < 1/16) :
    ∃ Y : ℚ_[2], J l m X Y ∧ Y≠0 := by
  let R := 1 + (-(2*l)+(X+l^2/X))/4
  have hR : ‖R - 1‖ < (1/4:ℝ) := by
    have hn : ‖-(2*l)+(X+l^2/X)‖ < (1/16:ℝ) := by
      refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt ?_ he)
      rw [norm_neg,norm_mul,norm_two]; linarith
    unfold R
    rw [add_sub_cancel_left,norm_div,norm_four]
    linarith
  obtain ⟨r,hr⟩ := square_close hR
  have hr0 : r≠0 := by
    intro h0
    rw [← hr,h0] at hR
    norm_num at hR
  refine ⟨2*X*r, ?_, mul_ne_zero (mul_ne_zero (by norm_num) hX) hr0⟩
  unfold J
  rw [mul_pow,hr]
  unfold R
  rw [show m=1-l by linear_combination hs]
  field_simp
  ring

/-- Stronger than B-surjectivity on unit classes: every X of valuation 4 works. -/
theorem B_v4_lift {l m X : ℚ_[2]} (hs : l+m=1) (h4 : l.valuation=4)
    (hn : ‖X‖ = 1/16) : ∃ Y : ℚ_[2], J l m X Y ∧ Y≠0 := by
  have hX : X ≠ 0 := norm_pos_iff.mp (by rw [hn]; norm_num)
  have ht : ‖(l/X)^2‖=1 := by rw [norm_pow,norm_div,norm_v4 h4,hn]; norm_num
  have hu := unit_add_one ht
  apply B_lift hs (norm_v4 h4).le hX
  rw [show X+l^2/X = X*((l/X)^2+1) by field_simp; ring, norm_mul,hn]
  linarith

/-- Every X of valuation 5 works for v₂(l) ≥ 5. -/
theorem B_v5_lift {l m X : ℚ_[2]} (hs : l+m=1) (h5 : 5 ≤ l.valuation)
    (hn : ‖X‖ = 1/32) : ∃ Y : ℚ_[2], J l m X Y ∧ Y≠0 := by
  have hX : X ≠ 0 := norm_pos_iff.mp (by rw [hn]; norm_num)
  have hl := norm_v5 h5
  apply B_lift hs (by linarith) hX
  refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt (by linarith) ?_)
  rw [norm_div,norm_pow,hn]
  nlinarith [norm_nonneg l]

lemma unit_repr {d : ℚ_[2]} (hd : d≠0) :
    ∃ u : ℚ_[2], ‖u‖ = 1 ∧ d = u * 2^d.valuation := by
  have h0 : (2:ℚ_[2])^d.valuation ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨d/2^d.valuation,?_,(div_mul_cancel₀ _ h0).symm⟩
  rw [norm_div,norm_zpow,norm_two,Padic.norm_eq_zpow_neg_valuation hd]
  norm_num only [Nat.cast_ofNat,one_div,zpow_neg,inv_zpow]
  rw [one_div,inv_zpow]
  apply div_self
  exact inv_ne_zero (zpow_ne_zero _ (by norm_num))

/-- The nonzero affine image, stated without a quotient group. -/
def BRep (l m d : ℚ_[2]) : Prop :=
  ∃ r Y : ℚ_[2], r≠0 ∧ J l m (d*r^2) Y

theorem B_v4_iff {l m d : ℚ_[2]} (hs : l+m=1) (h4 : l.valuation=4)
    (hd : d≠0) : BRep l m d ↔ Even d.valuation := by
  constructor
  · rintro ⟨r,Y,hr,hv⟩
    obtain ⟨n,hn⟩ := B_v4_even hs h4 (mul_ne_zero hd (pow_ne_zero 2 hr)) hv
    rw [Padic.valuation_mul hd (pow_ne_zero 2 hr),Padic.valuation_pow] at hn
    norm_num at hn
    exact ⟨n-r.valuation,by omega⟩
  · rintro ⟨n,hn⟩
    obtain ⟨u,hu,hdu⟩ := unit_repr hd
    rw [hn,zpow_add₀ (by norm_num : (2:ℚ_[2])≠0)] at hdu
    have hp : (2:ℚ_[2])^n ≠ 0 := zpow_ne_zero _ (by norm_num)
    have hn' : ‖d*(4/2^n)^2‖ = 1/16 := by
      rw [show d*(4/2^n)^2 = u*4^2 by rw [hdu]; field_simp, norm_mul,hu,norm_pow,norm_four]
      norm_num
    obtain ⟨Y,hv,_⟩ := B_v4_lift hs h4 hn'
    exact ⟨4/2^n,Y,div_ne_zero (by norm_num) hp,hv⟩


lemma signed_chord {l m x y u v : ℚ_[2]} (hx : J l m x y) (hu : J l m u v)
    (h0 : x≠0) (hv : v≠0) (hne : x≠u) :
    ∃ z w b : ℚ_[2], J l m z w ∧ x*u*z=b^2 ∧ b≠0 := by
  by_cases hb : x*v=u*y
  · have hb' : x*(-v)≠u*y := by
      intro h
      exact mul_ne_zero h0 hv (by linear_combination (hb-h)/2)
    have hu' : J l m u (-v) := by unfold J; rw [neg_sq]; exact hu
    exact chord hx hu' hne hb'
  · exact chord hx hu hne hb

lemma norm_32 : ‖(32:ℚ_[2])‖ = 1/32 := by
  rw [show (32:ℚ_[2])=2^5 by norm_num,norm_pow,norm_two]; norm_num

/-- If d is even-valued, arrange two distinct valuation-5 coordinates
whose product represents d and apply the chord. -/
theorem B_v5_even {l m d : ℚ_[2]} (hs : l+m=1) (h5 : 5 ≤ l.valuation)
    (hd : d≠0) (he : Even d.valuation) : BRep l m d := by
  obtain ⟨u,hu,hdu⟩ := unit_repr hd
  obtain ⟨n,hn⟩ := he
  rw [hn,zpow_add₀ (by norm_num : (2:ℚ_[2])≠0)] at hdu
  have hp : (2:ℚ_[2])^n ≠ 0 := zpow_ne_zero _ (by norm_num)
  obtain ⟨a,ha,ha'⟩ : ∃ a : ℚ_[2], ‖a‖=1 ∧ a^2 ≠ u := by
    by_cases h : u=1
    · exact ⟨5,norm_five,by rw [h]; norm_num⟩
    · exact ⟨1,norm_one,by simpa using Ne.symm h⟩
  have ha0 : a≠0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  let x := 32*a
  let t := 32*(u/a)
  have hx : ‖x‖ = 1/32 := by unfold x; rw [norm_mul,norm_32,ha,mul_one]
  have ht : ‖t‖ = 1/32 := by unfold t; rw [norm_mul,norm_32,norm_div,hu,ha]; norm_num
  have h0 : x≠0 := norm_pos_iff.mp (by rw [hx]; norm_num)
  have hne : x ≠ t := by
    intro h
    have h' : a = u/a := mul_left_cancel₀ (show (32:ℚ_[2])≠0 by norm_num) h
    exact ha' (by rw [sq]; exact (eq_div_iff ha0).mp h')
  obtain ⟨y,hy,_⟩ := B_v5_lift hs h5 hx
  obtain ⟨v,hv,hv0⟩ := B_v5_lift hs h5 ht
  obtain ⟨z,w,b,hw,hb,b0⟩ := signed_chord hy hv h0 hv0 hne
  let c := (32:ℚ_[2])/2^n
  have hc : c≠0 := div_ne_zero (by norm_num) hp
  have hc' : x*t = d*c^2 := by unfold x t c; rw [hdu]; field_simp
  refine ⟨b/(d*c),w,div_ne_zero b0 (mul_ne_zero hd hc),?_⟩
  rw [show d*(b/(d*c))^2 = z by rw [div_pow,← hb,hc']; field_simp]
  exact hw

/-- Every nonzero square class occurs on J for v₂(l) ≥ 5. -/
theorem B_v5_all {l m d : ℚ_[2]} (hs : l+m=1) (h5 : 5 ≤ l.valuation)
    (hd : d≠0) : BRep l m d := by
  rcases Int.even_or_odd d.valuation with he|⟨n,hn⟩
  · exact B_v5_even hs h5 hd he
  obtain ⟨u,hu,hdu⟩ := unit_repr hd
  rw [show d.valuation=n+n+1 by omega, zpow_add₀ (by norm_num : (2:ℚ_[2])≠0),
    zpow_add₀ (by norm_num : (2:ℚ_[2])≠0), zpow_one] at hdu
  have hp : (2:ℚ_[2])^n ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hn' : ‖d*(4/2^n)^2‖ = 1/32 := by
    rw [show d*(4/2^n)^2 = u*32 by rw [hdu]; field_simp; ring, norm_mul,hu,norm_32, one_mul]
  obtain ⟨Y,hv,_⟩ := B_v5_lift hs h5 hn'
  exact ⟨4/2^n,Y,div_ne_zero (by norm_num) hp,hv⟩


noncomputable def rectL (K t : ℚ_[2]) : ℚ_[2] := 16*t / ((t-1)*(K-t))

lemma norm_16 : ‖(16:ℚ_[2])‖ = 1/16 := by
  rw [show (16:ℚ_[2])=4^2 by norm_num, norm_pow, norm_four]; norm_num

lemma norm_left_factor {t : ℚ_[2]} (ht : ‖t‖ < 1) : ‖t-1‖=1 := by
  rw [← norm_neg, neg_sub]
  apply norm_one_close
  rw [show 1-t-1 = -t by ring,norm_neg]
  exact ht

/-- The square-target local choice only needs v₂(t)=1 for this step;
the extra mod 8 data will be used elsewhere in the global sign tables. -/
theorem square_parameters {K t : ℚ_[2]} (hk : ‖K‖ ≤ 1/4) (ht : ‖t‖=1/2) :
    (rectL K t).valuation=4 ∧ BRep (rectL K t) (1-rectL K t) (-2*t) := by
  have h1 : ‖t-1‖=1 := norm_left_factor (by rw [ht]; norm_num)
  have h2 : ‖K-t‖=1/2 := by
    rw [← ht,← norm_neg t]
    apply Padic.norm_eq_of_norm_sub_lt_right
    rw [show K-t-(-t)=K by ring,norm_neg,ht]
    linarith
  have hn : ‖rectL K t‖=1/16 := by
    unfold rectL
    rw [norm_div,norm_mul,norm_mul,norm_16,h1,h2,ht]
    norm_num
  have hl : rectL K t ≠ 0 := norm_pos_iff.mp (by rw [hn]; norm_num)
  have hv : (rectL K t).valuation=4 := by
    have hz : (2:ℝ)^(-(rectL K t).valuation) = 2^(-(4:ℤ)) := by
      have hh := (Padic.norm_eq_zpow_neg_valuation hl).symm
      rw [hn] at hh
      norm_num at hh ⊢
      exact hh
    have he := (zpow_right_strictMono₀ (show (1:ℝ)<2 by norm_num)).injective hz
    omega
  have hc : ‖-2*t‖=1/4 := by rw [norm_mul,norm_neg,norm_two,ht]; norm_num
  have hc0 : -2*t≠0 := norm_pos_iff.mp (by rw [hc]; norm_num)
  refine ⟨hv, (B_v4_iff (by ring) hv hc0).mpr ?_⟩
  exact norm_same_square (z := 2) (by rw [norm_pow,norm_two,hc]; norm_num)

/-- The nonsquare-target local choice v₂(t)>v₂(K) has v₂(l) ≥ 5. -/
theorem nonsquare_parameters {K t : ℚ_[2]} (hk : ‖K‖ ≤ 1/4)
    (ht : t≠0) (htk : ‖t‖ < ‖K‖) : 5 ≤ (rectL K t).valuation := by
  have hk0 : 0 < ‖K‖ := lt_trans (norm_pos_iff.mpr ht) htk
  have h1 : ‖t-1‖=1 := norm_left_factor (by linarith)
  have h2 : ‖K-t‖=‖K‖ := by
    apply Padic.norm_eq_of_norm_sub_lt_right
    rw [show K-t-K = -t by ring,norm_neg]
    exact htk
  have hn : ‖rectL K t‖=(1/16:ℝ)*‖t‖/‖K‖ := by
    unfold rectL
    rw [norm_div,norm_mul,norm_mul,norm_16,h1,h2,one_mul]
  have hl : rectL K t ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hn]
    exact div_pos (mul_pos (by norm_num) (norm_pos_iff.mpr ht)) hk0
  have hh : ‖rectL K t‖ < 1/16 := by
    rw [hn,div_lt_iff₀ hk0]
    linarith
  have hz : (2:ℝ)^(-(rectL K t).valuation) < 2^(-(4:ℤ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation hl] at hh
    norm_num at hh ⊢
    exact hh
  have he := (zpow_right_strictMono₀ (show (1:ℝ)<2 by norm_num)).lt_iff_lt.mp hz
  omega

#print axioms square_close
#print axioms five_not_square
#print axioms mu_square
#print axioms D_v5
#print axioms D_v4
#print axioms D_v4_five
#print axioms D_one
#print axioms chord
#print axioms B_v4_even
#print axioms B_v4_lift
#print axioms B_v4_iff
#print axioms B_v5_lift
#print axioms B_v5_all
#print axioms D_v4_iff
#print axioms D_v5_iff
#print axioms square_parameters
#print axioms nonsquare_parameters

end FiveTermTwo
