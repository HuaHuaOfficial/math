import Mathlib

/-!
CP15. Local affine descent at odd places and the norm pairing of 047.
This file does not assume any Selmer or analytic theorem as an axiom.
-/

namespace FiveTermLocal

def JS {k : Type*} [Field k] (l m X Y : k) : Prop := Y^2 = X*(X^2+2*(1+m)*X+l^2)
def JS' {k : Type*} [Field k] (m U V : k) : Prop := V^2=U*(U-1)*(U-m)

/-- "U is a norm from the quadratic algebra k[s]/(s²-X)". -/
def Represents {k : Type*} [Field k] (X U : k) : Prop := ∃ a b : k, a^2-X*b^2=U

section Norm
variable {k : Type*} [Field k] [CharZero k] {l m X Y U V : k}

theorem norm_of_split {r : k} (hr : r^2=X) (hX : X≠0) (U : k) : Represents X U := by
  have hr₀ : r≠0 := by intro h; apply hX; rw [← hr,h]; ring
  refine ⟨(U+1)/2,(U-1)/(2*r),?_⟩
  rw [← hr]
  field_simp
  ring

omit [CharZero k] in
theorem represents_div {A B : k} (hA : Represents X A) (hB : Represents X B) (hb : B≠0) :
    Represents X (A/B) := by
  obtain ⟨a,b,ha⟩ := hA
  obtain ⟨c,d,hc⟩ := hB
  refine ⟨(a*c-X*b*d)/B,(b*c-a*d)/B,?_⟩
  rw [div_pow,div_pow,← mul_div_assoc,← sub_div]
  rw [show (a*c-X*b*d)^2-X*(b*c-a*d)^2=(a^2-X*b^2)*(c^2-X*d^2) by ring,ha,hc]
  field_simp

theorem ordinary_orthogonality (hs : l+m=1) (hX : X≠0) (hU : U≠0)
    (hy : JS l m X Y) (hv : JS' m U V) : Represents X U := by
  by_cases hx : (V/U)^2=X
  · exact norm_of_split hx hX U
  have hn : 4*((V/U)^2-X)≠0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hx)
  have h₁ : X*(Y/X)^2 = X^2+2*(1+m)*X+l^2 := by
    unfold JS at hy
    field_simp
    rw [hy]
    ring
  have h₂ : U*(V/U)^2 = (U-1)*(U-m) := by
    unfold JS' at hv
    field_simp
    rw [hv]
  have ha : Represents X (U*(4*((V/U)^2-X))) := by
    refine ⟨X+1+m-2*U,Y/X,?_⟩
    rw [h₁, show l=1-m by linear_combination hs]
    linear_combination -4*h₂
  have hb : Represents X (4*((V/U)^2-X)) := ⟨2*(V/U),2,by ring⟩
  simpa only [mul_div_cancel_right₀ _ hn] using represents_div ha hb hn

theorem exceptional_orthogonality (hs : l+m=1) (hX : X≠0)
    (hy : JS l m X Y) : Represents X m := by
  refine ⟨(X+1+m)/2,Y/(2*X),?_⟩
  have h₁ : X*(Y/X)^2 = X^2+2*(1+m)*X+l^2 := by
    unfold JS at hy
    field_simp
    rw [hy]
    ring
  rw [show X*(Y/(2*X))^2=X*(Y/X)^2/4 by ring, h₁, show l=1-m by linear_combination hs]
  ring

end Norm

section Finite
open Finset
variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

theorem quadratic_shift_sum (hk : ringChar k ≠ 2) {d : k} (hd : d≠0) :
    ∑ x : k, quadraticChar k (x^2-d) = -1 := by
  let χ := quadraticChar k
  have h₀ : ∑ x : k, χ (x-d)=0 :=
    (Fintype.sum_equiv (Equiv.subRight d) _ χ (fun _ => rfl)).trans (quadraticChar_sum_zero hk)
  have h₁ : ∑ x : k, χ (1-d/x)=0 := by
    let e : k ≃ k := ((Equiv.inv k).trans (Equiv.mulLeft₀ d hd)).trans (Equiv.subLeft 1)
    apply (Fintype.sum_equiv e _ χ ?_).trans (quadraticChar_sum_zero hk)
    intro x
    rw [div_eq_mul_inv]
    rfl
  have h₂ (x : k) : χ x * χ (x-d) = χ (1-d/x) - (if x=0 then 1 else 0) := by
    by_cases hx : x=0
    · simp [hx,χ]
    rw [ite_eq_right hx,sub_zero,← map_mul,show x*(x-d)=x^2*(1-d/x) by field_simp,
      map_mul,quadraticChar_sq_one' hx,one_mul]
  have hf : ∑ x : k, χ (x^2-d) = ∑ a : k, (χ a + 1)*χ (a-d) := by
    rw [← Finset.sum_fiberwise_of_maps_to' (s:=univ) (t:=univ) (g:=fun x : k=>x^2)
      (fun _ _ => mem_univ _) (fun a => χ (a-d))]
    refine sum_congr rfl ?_
    intro a _
    have h := quadraticChar_card_sqrts hk a
    rw [Set.toFinset_ofPred] at h
    rw [sum_const,nsmul_eq_mul,h]
  change ∑ x : k, χ (x^2-d) = -1
  rw [hf]
  simp_rw [add_mul,one_mul,h₂]
  rw [sum_add_distrib,sum_sub_distrib,h₀,h₁]
  simp

theorem quadratic_monic_sum (hk : ringChar k ≠ 2) (h₂ : (2:k)≠0) {a b : k}
    (hd : a^2-4*b≠0) : ∑ x : k, quadraticChar k (x^2+a*x+b) = -1 := by
  let e := (Equiv.mulLeft₀ (2:k) h₂).trans (Equiv.addRight a)
  apply (Fintype.sum_equiv e (fun x => quadraticChar k (x^2+a*x+b))
    (fun t => quadraticChar k (t^2-(a^2-4*b))) ?_).trans (quadratic_shift_sum hk hd)
  intro x
  change quadraticChar k (x^2+a*x+b) = quadraticChar k ((2*x+a)^2-(a^2-4*b))
  rw [show (2*x+a)^2-(a^2-4*b)=(2:k)^2*(x^2+a*x+b) by ring,map_mul,
    quadraticChar_sq_one' h₂,one_mul]

/-- For any good reduction with square constant, a nonsquare horizontal
coordinate exists already in the residue field, including the ramification locus. -/
theorem finite_nonsquare_x (hk : ringChar k ≠ 2) (h₂ : (2:k)≠0) {a b : k}
    (hb₀ : b≠0) (hb : IsSquare b) (hd : a^2-4*b≠0) :
    ∃ x : k, ¬IsSquare x ∧ IsSquare (x*(x^2+a*x+b)) := by
  by_contra! h
  have h₁ (x : k) : 0 ≤ quadraticChar k x + quadraticChar k (x^2+a*x+b) := by
    by_cases hx : x=0
    · simp [hx,(quadraticChar_one_iff_isSquare hb₀).mpr hb]
    let y := x^2+a*x+b
    change 0 ≤ quadraticChar k x + quadraticChar k y
    by_cases hy : y=0
    · rw [hy,quadraticChar_zero,add_zero]
      rcases quadraticChar_dichotomy hx with hu|hu
      · omega
      · exact False.elim (h x (quadraticChar_neg_one_iff_not_isSquare.mp hu)
          (by change IsSquare (x*y); rw [hy,mul_zero];exact ⟨0,by ring⟩))
    rcases quadraticChar_dichotomy hx with hu|hu
    · rcases quadraticChar_dichotomy hy with hv|hv <;> omega
    · have hxy : ¬IsSquare (x*y) := h x (quadraticChar_neg_one_iff_not_isSquare.mp hu)
      have hneg := quadraticChar_neg_one_iff_not_isSquare.mpr hxy
      rw [map_mul,hu] at hneg
      omega
  have hh := Finset.sum_nonneg (s:=univ) (fun x _ => h₁ x)
  rw [sum_add_distrib,quadraticChar_sum_zero hk,quadratic_monic_sum hk h₂ hd] at hh
  omega

end Finite

section Odd
open Polynomial
variable {p : ℕ} [Fact p.Prime]

private theorem norm_two (hp : p≠2) : ‖(2:ℚ_[p])‖=1 := by
  have hcop : p.Coprime 2 := by
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    intro h
    rcases (Nat.dvd_prime Nat.prime_two).mp h with h₁|h₁
    · exact (Fact.out : p.Prime).ne_one h₁
    · exact hp h₁
  simpa only [Nat.cast_ofNat] using (Padic.norm_natCast_eq_one_iff.mpr hcop)

/-- Odd places: the open ball 1+pℤₚ consists of squares. -/
theorem odd_square_ball (hp : p≠2) {z : ℚ_[p]} (h : ‖z-1‖<1) : IsSquare z := by
  have hz : ‖z‖=1 := by
    simpa using (Padic.norm_eq_of_norm_sub_lt_right (z1:=z) (z2:=1) (by simpa using h))
  let b : ℤ_[p] := ⟨z,hz.le⟩
  let f : Polynomial ℤ_[p] := X^2-C b
  have hbd : ‖(1:ℤ_[p])-b‖<1 := by
    rw [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_one]
    change ‖(1:ℚ_[p])-z‖<1
    rwa [norm_sub_rev]
  have htwo : ‖(2:ℤ_[p])‖=1 := by
    have h := PadicInt.coe_natCast (p:=p) 2
    norm_num at h
    rw [PadicInt.norm_def, h, norm_two hp]
  have ht : ‖aeval (1 : ℤ_[p]) f‖ < ‖aeval (1 : ℤ_[p]) (derivative f)‖^2 := by
    simpa [f,derivative_X_pow,one_add_one_eq_two,htwo] using hbd
  obtain ⟨t,ht,-⟩ := hensels_lemma ht
  have hz' : t^2=b := by simpa [f,sub_eq_zero] using ht
  refine (isSquare_iff_exists_sq z).mpr ⟨(t:ℚ_[p]),?_⟩
  rw [← PadicInt.coe_pow,hz']

private theorem unit_val {z : ℚ_[p]} (hz : ‖z‖=1) : z.valuation=0 := by
  have hz₀ : z≠0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hₚ : (1:ℝ)<p := mod_cast (Fact.out : p.Prime).one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hz₀,← zpow_zero (p:ℝ),
    zpow_right_inj₀ (by linarith : (0:ℝ)<p) hₚ.ne'] at hz
  omega

private theorem norm_dominant {x y : ℚ_[p]} (h : ‖x‖<‖y‖) : ‖x+y‖=‖y‖ :=
  Padic.norm_eq_of_norm_sub_lt_right (by rwa [add_sub_cancel_right])

private theorem norm_sum_lt {x y : ℚ_[p]} {b : ℝ} (hx : ‖x‖<b) (hy : ‖y‖<b) :
    ‖x+y‖<b := lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt hx hy)

private theorem sq_cancel {x a b : ℚ_[p]} (ha : a≠0) (hsq : IsSquare a)
    (he : b^2=x*a) : IsSquare x := by
  rw [show x=b^2/a by rw [he,mul_div_cancel_right₀ _ ha]]
  exact IsSquare.div ((isSquare_iff_exists_sq _).mpr ⟨b,rfl⟩) hsq

theorem Jprime_small (hp : p≠2) {l m U V : ℚ_[p]} (hs : l+m=1) (hl : ‖l‖<1)
    (hv : JS' m U V) : IsSquare m ∧ IsSquare U := by
  refine ⟨odd_square_ball hp (by rw [show m-1 = -l by linear_combination hs,norm_neg];exact hl),?_⟩
  by_cases hb : ‖U-1‖<1
  · exact odd_square_ball hp hb
  have hge : 1≤‖U-1‖ := le_of_not_gt hb
  have hu : U-1≠0 := norm_ne_zero_iff.mp (by linarith)
  have hc : ‖(U-m)/(U-1)-1‖<1 := by
    rw [show (U-m)/(U-1)-1=l/(U-1) by field_simp; linear_combination -hs,norm_div]
    exact (div_lt_one (by linarith)).mpr (hl.trans_le hge)
  have hn : (U-m)/(U-1)≠0 := by intro h; rw [h] at hc; simp at hc
  apply sq_cancel (b:=V/(U-1)) hn (odd_square_ball hp hc)
  unfold JS' at hv
  rw [div_pow,hv]
  field_simp

theorem J_simple_mu (hp : p≠2) {l m X Y : ℚ_[p]} (hs : l+m=1)
    (hm : m.valuation=1) (hy : JS l m X Y) : IsSquare X := by
  have hm₀ : m≠0 := by intro h; rw [h] at hm; simp at hm
  have hm' : ‖m‖ = (p:ℝ) ^ (-1:ℤ) := by rw [Padic.norm_eq_zpow_neg_valuation hm₀,hm]
  have hm_lt : ‖m‖ < 1 := by
    rw [hm']
    have H : (1:ℝ)<p := mod_cast (Fact.out : p.Prime).one_lt
    simpa using (zpow_right_strictMono₀ H (show (-1:ℤ)<0 by decide))
  have h₄ : ‖(4:ℚ_[p])‖=1 := by rw [show (4:ℚ_[p])=2^2 by norm_num,norm_pow,norm_two hp];norm_num
  let A:=X+1+m
  have he : Y^2=X*(A^2-4*m) := by
    unfold JS at hy
    rw [hy,show l=1-m by linear_combination hs]
    unfold A
    ring
  by_cases hb : ‖A‖<1
  · exfalso
    have hb' : ‖A‖≤‖m‖ := by
      rw [hm']
      simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one A 0).mp (by simpa using hb)
    have hA : ‖A^2‖<‖-(4*m)‖ := by
      rw [norm_neg,norm_mul,h₄,one_mul,norm_pow]
      nlinarith [norm_nonneg A,norm_pos_iff.mpr hm₀]
    have hd : ‖A^2-4*m‖=‖m‖ := by
      rw [sub_eq_add_neg,norm_dominant hA,norm_neg,norm_mul,h₄,one_mul]
    have hd₀ : A^2-4*m≠0 := norm_ne_zero_iff.mp (hd ▸ (norm_ne_zero_iff.mpr hm₀))
    have hv : (A^2-4*m).valuation=1 := by
      have H : (1:ℝ)<p := mod_cast (Fact.out : p.Prime).one_lt
      rw [hm',Padic.norm_eq_zpow_neg_valuation hd₀,
        zpow_right_inj₀ (by linarith : (0:ℝ)<p) H.ne'] at hd
      omega
    have hx : ‖X‖=1 := by
      have hx' : ‖X+1‖<1 := by
        rw [show X+1=A+ -m by unfold A; ring]
        exact norm_sum_lt hb (by rwa [norm_neg])
      simpa using (Padic.norm_eq_of_norm_add_lt_right (z1:=X) (z2:=1) (by simpa using hx'))
    have hx₀ : X≠0 := norm_ne_zero_iff.mp (by rw [hx];norm_num)
    have H := congrArg Padic.valuation he
    rw [Padic.valuation_pow,Padic.valuation_mul hx₀ hd₀,unit_val hx,hv] at H
    norm_num at H
    omega
  have hge : 1 ≤ ‖A‖ := le_of_not_gt hb
  have ha : A≠0 := norm_ne_zero_iff.mp (by linarith)
  have hc : ‖(A^2-4*m)/A^2-1‖<1 := by
    rw [show (A^2-4*m)/A^2-1= -(4*m)/A^2 by field_simp;ring,
      norm_div,norm_neg,norm_mul,h₄,one_mul,norm_pow]
    apply (div_lt_one (by nlinarith)).mpr
    nlinarith
  have hn : (A^2-4*m)/A^2≠0 := by intro h; rw [h] at hc; simp at hc
  apply sq_cancel (b:=Y/A) hn (odd_square_ball hp hc)
  rw [div_pow,he]
  ring

private theorem even_of_unit {x y b : ℚ_[p]} (hx : x≠0) (hb : ‖b‖=1) (hy : y^2=x*b) :
    Even x.valuation := by
  have hb₀ : b≠0 := norm_ne_zero_iff.mp (by rw [hb]; norm_num)
  have h := congrArg Padic.valuation hy
  rw [Padic.valuation_pow,Padic.valuation_mul hx hb₀,unit_val hb] at h
  refine ⟨y.valuation,?_⟩
  norm_num at h
  omega

private theorem short_unit {a b c x : ℚ_[p]} (ha : ‖a‖≤1) (hb : ‖b‖=1)
    (hc : ‖c‖=1) (hx : ‖x‖<1) : ‖c*x^2+a*x+b‖ = 1 := by
  apply (norm_dominant (x:=c*x^2+a*x) (y:=b) ?_).trans hb
  rw [hb]
  apply norm_sum_lt
  · rw [norm_mul,hc,one_mul,norm_pow]
    nlinarith [norm_nonneg x]
  · rw [norm_mul]
    nlinarith [norm_nonneg x]

/-- Good places: all nonzero affine coordinates have even valuation. -/
theorem even_good {x y a b : ℚ_[p]} (ha : ‖a‖≤1) (hb : ‖b‖=1)
    (hx : x≠0) (hy : y^2=x*(x^2+a*x+b)) : Even x.valuation := by
  rcases lt_trichotomy ‖x‖ 1 with h|h|h
  · apply even_of_unit hx _ hy
    simpa using (short_unit ha hb (norm_one (α:=ℚ_[p])) h)
  · rw [unit_val h]
    exact Even.zero
  · have hi : ‖x⁻¹‖<1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    have he : (y/x^2)^2=x⁻¹*(b*(x⁻¹)^2+a*x⁻¹+1) := by rw [div_pow,hy]; field_simp; ring
    have H := even_of_unit (inv_ne_zero hx) (short_unit ha (norm_one (α:=ℚ_[p])) hb hi) he
    rw [Padic.valuation_inv] at H
    simpa using H.neg

theorem JS_good {l m x y : ℚ_[p]} (hl : ‖l‖=1) (hm : ‖m‖=1)
    (hx : x≠0) (hy : JS l m x y) : Even x.valuation := by
  apply even_good _ _ hx hy
  · have h : ‖(1:ℚ_[p])+m‖≤1 := by simpa [hm] using Padic.nonarchimedean (1:ℚ_[p]) m
    have h₂ : ‖(2:ℚ_[p])‖≤1 := by simpa using (Padic.norm_int_le_one (p:=p) 2)
    rw [norm_mul]
    nlinarith [norm_nonneg ((1:ℚ_[p])+m)]
  · rw [norm_pow,hl,one_pow]

theorem JSprime_good {m u v : ℚ_[p]} (hm : ‖m‖=1)
    (hu : u≠0) (hv : JS' m u v) : Even u.valuation := by
  apply even_good (a:= -(1+m)) _ hm hu
  · unfold JS' at hv; rw [hv]; ring
  · rw [norm_neg]
    simpa [hm] using Padic.nonarchimedean (1:ℚ_[p]) m

private theorem near_ratio (hp : p≠2) {x y : ℚ_[p]} (h : ‖x-y‖<‖y‖) :
    IsSquare (x/y) := by
  have hy := (norm_pos_iff.mp ((norm_nonneg _).trans_lt h))
  apply odd_square_ball hp
  rw [show x/y-1=(x-y)/y by field_simp,norm_div]
  exact (div_lt_one (norm_pos_iff.mpr hy)).mpr h

/-- This containment holds for an arbitrary pole, even beyond the simple-pole case. -/
theorem JS_pole (hp : p≠2) {l m x y : ℚ_[p]} (hs : l+m=1) (hl : 1<‖l‖)
    (hy : JS l m x y) : IsSquare x ∨ IsSquare (x/l) := by
  by_cases ht : ‖x-l‖<‖l‖
  · exact Or.inr (near_ratio hp ht)
  left
  have h : ‖l‖≤‖x-l‖ := le_of_not_gt ht
  have hh : 1<‖x-l‖ := hl.trans_le h
  have hx : ‖x‖≤‖x-l‖ := by
    calc
      _ = ‖(x-l)+l‖ := by rw [sub_add_cancel]
      _ ≤ max ‖x-l‖ ‖l‖ := Padic.nonarchimedean _ _
      _ = _ := max_eq_left h
  have hxl : x-l≠0 := norm_ne_zero_iff.mp (by linarith)
  have h₄ : ‖(4:ℚ_[p])‖=1 := by rw [show (4:ℚ_[p])=2^2 by norm_num,norm_pow,norm_two hp];norm_num
  have hb : ‖(1+4*x/(x-l)^2)-1‖<1 := by
    rw [add_sub_cancel_left,norm_div,norm_mul,h₄,one_mul,norm_pow]
    apply (div_lt_one (by nlinarith)).mpr
    nlinarith
  have hc : 1+4*x/(x-l)^2≠0 := by intro h';rw [h'] at hb;simp at hb
  apply sq_cancel (b:=y/(x-l)) hc (odd_square_ball hp hb)
  unfold JS at hy
  rw [div_pow,hy]
  field_simp
  linear_combination 2*x^2*hs

private theorem JSprime_pole_large (hp : p≠2) {m u v : ℚ_[p]} (hm : m.valuation = -1)
    (hu : 1 < ‖u‖) (hv : JS' m u v) : IsSquare u ∨ IsSquare (u/m) := by
  have hu₀ : u≠0 := norm_ne_zero_iff.mp (by linarith)
  have hus : IsSquare ((u-1)/u) := near_ratio hp (by
    rw [show u-1-u = -(1:ℚ_[p]) by ring,norm_neg,norm_one]; exact hu)
  have h₁ : u-1≠0 := sub_ne_zero.mpr (by intro h; rw [h,norm_one] at hu; exact lt_irrefl _ hu)
  have hs : IsSquare (u-m) := by
    apply sq_cancel (b:=v/u) (div_ne_zero h₁ hu₀) hus
    unfold JS' at hv
    rw [div_pow,hv]
    field_simp
  rcases lt_trichotomy ‖u-m‖ ‖m‖ with h|h|h
  · exact Or.inr (near_ratio hp h)
  · exfalso
    have hm₀ : m≠0 := by intro h';rw [h'] at hm;simp at hm
    have hum : u-m≠0 := norm_ne_zero_iff.mp (by rw [h];exact norm_ne_zero_iff.mpr hm₀)
    have hp' : (1:ℝ)<p := mod_cast (Fact.out : p.Prime).one_lt
    rw [Padic.norm_eq_zpow_neg_valuation hum,Padic.norm_eq_zpow_neg_valuation hm₀,
      zpow_right_inj₀ (by linarith : (0:ℝ)<p) hp'.ne'] at h
    obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hs
    rw [hr,Padic.valuation_pow] at h
    norm_num at h
    omega
  · left
    have hum : u-m≠0 := norm_ne_zero_iff.mp (by linarith [norm_nonneg m])
    have hu' : IsSquare (u/(u-m)) := near_ratio hp (by rw [show u-(u-m)=m by ring];exact h)
    simpa only [div_mul_cancel₀ _ hum] using hu'.mul hs

theorem JSprime_pole (hp : p≠2) {m u v : ℚ_[p]} (hm : m.valuation= -1)
    (hu : u≠0) (hv : JS' m u v) : IsSquare u ∨ IsSquare (u/m) := by
  by_cases h : 1<‖u‖
  · exact JSprime_pole_large hp hm h hv
  have hm₀ : m≠0 := by intro h';rw [h'] at hm;simp at hm
  have hm₁ : 1<‖m‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hm₀,hm,neg_neg,zpow_one]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hi : 1<‖m/u‖ := by rw [norm_div]; exact (one_lt_div (norm_pos_iff.mpr hu)).mpr ((le_of_not_gt h).trans_lt hm₁)
  have hh : JS' m (m/u) (m*v/u^2) := by
    unfold JS' at hv ⊢
    rw [div_pow,mul_pow,hv]
    field_simp
    ring
  rcases JSprime_pole_large hp hm hi hh with h₀|h₀
  · right
    simpa only [inv_div] using h₀.inv
  · left
    rw [show m/u/m=u⁻¹ by field_simp] at h₀
    simpa using h₀.inv

theorem pole_class_realized {l m : ℚ_[p]} (hs : l+m=1) :
    JS l m l (2*l) ∧ JS' m m 0 := by
  constructor
  · unfold JS
    linear_combination -2*l^2*hs
  · unfold JS'
    ring

private theorem repr_two_squares {d : ℚ_[p]} (hd : ‖d‖=1) :
    ∃ a b : ℚ_[p], ‖a‖≤1 ∧ ‖b‖≤1 ∧ ‖a^2+b^2-d‖<1 := by
  let D : ℤ_[p] := ⟨d,hd.le⟩
  obtain ⟨u,v,h⟩ := ZMod.sq_add_sq p (PadicInt.toZMod D)
  let A := (u.val:ℤ_[p])
  let B := (v.val:ℤ_[p])
  have hmod : PadicInt.toZMod (A^2+B^2-D)=0 := by
    unfold A B
    simp only [map_sub,map_add,map_pow,map_natCast,ZMod.natCast_zmod_val,h,sub_self]
  have hh : A^2+B^2-D ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := hmod
  rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton,
      ← PadicInt.norm_lt_one_iff_dvd,PadicInt.norm_def,PadicInt.coe_sub,
      PadicInt.coe_add,PadicInt.coe_pow,PadicInt.coe_pow] at hh
  exact ⟨A,B,PadicInt.norm_le_one A,PadicInt.norm_le_one B,hh⟩

private theorem unit_nonsquare_reps (hp : p≠2) {d : ℚ_[p]} (hd : ‖d‖=1)
    (hd' : ¬ IsSquare d) :
    ∃ a b : ℚ_[p], ‖a‖=1 ∧ ‖b‖=1 ∧ ‖a^2+b^2-d‖<1 := by
  obtain ⟨a,b,ha,hb,h⟩ := repr_two_squares hd
  have hn (x : ℚ_[p]) (hx : ‖x^2-d‖<1) : False := by
    have hs : IsSquare (x^2/d) := near_ratio hp (by rwa [hd])
    have h₀ : x^2≠0 := by intro hh;rw [hh,zero_sub,norm_neg,hd] at hx; exact lt_irrefl _ hx
    have hd₀ : d≠0 := norm_ne_zero_iff.mp (by rw [hd];norm_num)
    apply hd'
    have hi : IsSquare (x^2/(x^2/d)) := IsSquare.div ((isSquare_iff_exists_sq _).mpr ⟨x,rfl⟩) hs
    have hx₀ : x≠0 := by intro h;apply h₀;rw [h];ring
    rwa [show x^2/(x^2/d)=d by field_simp] at hi
  refine ⟨a,b,le_antisymm ha ?_,le_antisymm hb ?_,h⟩
  · by_contra! ht
    apply hn b
    rw [show b^2-d=(a^2+b^2-d)+ -(a^2) by ring]
    exact norm_sum_lt h (by rw [norm_neg,norm_pow]; nlinarith [norm_nonneg a])
  · by_contra! ht
    apply hn a
    rw [show a^2-d=(a^2+b^2-d)+ -(b^2) by ring]
    exact norm_sum_lt h (by rw [norm_neg,norm_pow]; nlinarith [norm_nonneg b])

private theorem unit_JSprime (hp : p≠2) {d m : ℚ_[p]} (hd : ‖d‖=1)
    (hm : ‖m‖<1) :
    ∃ u v : ℚ_[p], u≠0 ∧ JS' m u v ∧ IsSquare (u/d) := by
  by_cases hsq : IsSquare d
  · exact ⟨1,0,one_ne_zero,by unfold JS';ring,by simpa using hsq.inv⟩
  obtain ⟨a,b,ha,hb,h⟩ := unit_nonsquare_reps hp hd hsq
  let u := (a^2+b^2)/a^2
  have ha₀ : a≠0 := norm_ne_zero_iff.mp (by rw [ha];norm_num)
  have hd₀ : d≠0 := norm_ne_zero_iff.mp (by rw [hd];norm_num)
  have hs : ‖a^2+b^2‖=‖d‖ := Padic.norm_eq_of_norm_sub_lt_right (by rwa [hd])
  have hu : ‖u‖=1 := by unfold u;rw [norm_div,hs,hd,norm_pow,ha];norm_num
  have hu₀ : u≠0 := norm_ne_zero_iff.mp (by rw [hu];norm_num)
  have hsq₁ : IsSquare (u/d) := by
    rw [show u/d=((a^2+b^2)/d)/a^2 by unfold u;ring]
    exact (near_ratio hp (by rwa [hd])).div ((isSquare_iff_exists_sq _).mpr ⟨a,rfl⟩)
  have hsq₂ : IsSquare ((u-m)/u) := near_ratio hp (by
    rw [show u-m-u= -m by ring,norm_neg,hu];exact hm)
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp hsq₂
  have hu₁ : u-1=(b/a)^2 := by unfold u; field_simp; ring
  refine ⟨u,u*(b/a)*t,hu₀,?_,hsq₁⟩
  unfold JS'
  rw [mul_pow,mul_pow,← ht,hu₁]
  field_simp

private theorem normalize_square {z : ℚ_[p]} (hz : z≠0) :
    ∃ d : ℚ_[p], d≠0 ∧ IsSquare (d/z) ∧ (d.valuation=0 ∨ d.valuation=1) := by
  let t : ℤ := -(z.valuation/2)
  have hp₀ : (p:ℚ_[p])≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let r := (p:ℚ_[p])^t
  have hr : r≠0 := zpow_ne_zero _ hp₀
  refine ⟨r^2*z,mul_ne_zero (pow_ne_zero 2 hr) hz,?_,?_⟩
  · rw [mul_div_cancel_right₀ _ hz]
    exact (isSquare_iff_exists_sq _).mpr ⟨r,rfl⟩
  · rw [Padic.valuation_mul (pow_ne_zero 2 hr) hz,Padic.valuation_pow]
    unfold r
    rw [Padic.valuation_zpow,Padic.valuation_p,mul_one]
    unfold t
    norm_num
    omega

private theorem norm_of_val_one {d : ℚ_[p]} (hd : d.valuation=1) :
    ‖d‖=(p:ℝ)^(-1:ℤ) ∧ ‖d‖<1 := by
  have hd₀ : d≠0 := by intro h;rw [h] at hd;simp at hd
  rw [Padic.norm_eq_zpow_neg_valuation hd₀,hd]
  refine ⟨rfl,?_⟩
  have H : (1:ℝ)<p := mod_cast (Fact.out : p.Prime).one_lt
  simpa using (zpow_right_strictMono₀ H (show (-1:ℤ)<0 by decide))

private theorem transport_class {x d z : ℚ_[p]} (hd : d≠0) (hx : IsSquare (x/d))
    (hz : IsSquare (d/z)) : IsSquare (x/z) := by
  rw [show x/z=x/d*(d/z) by field_simp]
  exact hx.mul hz

/-- Every nonzero square class is actually attained on the affine JS' when v(m)=1.
This proof does not use the order or index formula for local elliptic groups. -/
theorem JSprime_simple_surj (hp : p≠2) {m : ℚ_[p]} (hm : m.valuation=1)
    {z : ℚ_[p]} (hz : z≠0) :
    ∃ u v : ℚ_[p], u≠0 ∧ JS' m u v ∧ IsSquare (u/z) := by
  obtain ⟨d,hd₀,hz',hd⟩ := normalize_square hz
  obtain ⟨hn,hlt⟩ := norm_of_val_one hm
  have hm₀ : m≠0 := by intro h;rw [h] at hm;simp at hm
  rcases hd with hd|hd
  · have hdu : ‖d‖=1 := by rw [Padic.norm_eq_zpow_neg_valuation hd₀,hd];simp
    obtain ⟨u,v,hu,hv,hs⟩ := unit_JSprime hp hdu hlt
    exact ⟨u,v,hu,hv,transport_class hd₀ hs hz'⟩
  · have hdu : ‖m/d‖=1 := by
      rw [norm_div,hn,(norm_of_val_one hd).1]
      exact div_self (by rw [← hn];exact norm_ne_zero_iff.mpr hm₀)
    obtain ⟨u,v,hu,hv,hs⟩ := unit_JSprime hp hdu hlt
    refine ⟨m/u,m*v/u^2,div_ne_zero hm₀ hu,?_,transport_class hd₀ ?_ hz'⟩
    · unfold JS' at hv ⊢
      rw [div_pow,mul_pow,hv]
      field_simp
      ring
    · rw [show m/u/d=(u/(m/d))⁻¹ by field_simp]
      exact hs.inv

private theorem chord {k : Type*} [Field k] {A B x y u v : k}
    (hx : y^2=x*(x^2+A*x+B)) (hu : v^2=u*(u^2+A*u+B))
    (hne : x≠u) (hb : x*v≠u*y) :
    ∃ z w b : k, w^2=z*(z^2+A*z+B) ∧ x*u*z=b^2 ∧ b≠0 := by
  let a := (y-v)/(x-u)
  let b := y-a*x
  let z := a^2-A-x-u
  have h₁ : a*x+b=y := by unfold b; ring
  have h₂ : a*u+b=v := by
    have h : a*(x-u)=y-v := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
    unfold b
    linear_combination -h
  have h₃ : a^2=A+x+u+z := by unfold z; ring
  have h₄ : B-2*a*b=x*u+(x+u)*z := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    rw [← h₁] at hx
    rw [← h₂] at hu
    linear_combination hu-hx + (x^2-u^2)*h₃
  have h₅ : x*u*z=b^2 := by
    rw [← h₁] at hx
    linear_combination -hx + x^2*h₃ - x*h₄
  refine ⟨z,a*z+b,b,?_,h₅,?_⟩
  · linear_combination z^2*h₃ - z*h₄ - h₅
  · intro h
    apply hb
    rw [← h₁,← h₂,h]
    ring

private theorem val_one_JS (hp : p≠2) {l m x : ℚ_[p]} (hs : l+m=1) (hl : ‖l‖<1)
    (hx : x.valuation=1) : ∃ y : ℚ_[p], y≠0 ∧ JS l m x y := by
  obtain ⟨hn,ht⟩ := norm_of_val_one hx
  have hx₀ : x≠0 := by intro h;rw [h] at hx;simp at hx
  have hxpos : 0<‖x‖ := norm_pos_iff.mpr hx₀
  have hlx : ‖l‖≤‖x‖ := by
    rw [hn]
    simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one l 0).mp (by simpa using hl)
  let g := x + 2*(1+m) + l^2/x
  have h₄ : ‖(4:ℚ_[p])‖=1 := by rw [show (4:ℚ_[p])=2^2 by norm_num,norm_pow,norm_two hp];norm_num
  have hg : ‖g-4‖<‖(4:ℚ_[p])‖ := by
    rw [h₄,show g-4=x+ -(2*l) + l^2/x by unfold g;linear_combination 2*hs]
    apply norm_sum_lt
    · exact norm_sum_lt ht (by rw [norm_neg,norm_mul,norm_two hp,one_mul];exact hl)
    · rw [norm_div,norm_pow]
      apply (div_lt_one hxpos).mpr
      nlinarith [norm_nonneg l]
  have hgs : IsSquare g := by
    rw [show g=g/4*4 by ring]
    exact (near_ratio hp hg).mul ((isSquare_iff_exists_sq _).mpr ⟨2,by norm_num⟩)
  obtain ⟨t,ht'⟩ := (isSquare_iff_exists_sq _).mp hgs
  have ht₀ : t ≠ 0 := by intro h;rw [ht',h] at hg;simp at hg
  refine ⟨x*t,mul_ne_zero hx₀ ht₀,?_⟩
  unfold JS
  rw [mul_pow,← ht']
  unfold g
  field_simp

private theorem unit_JS (hp : p≠2) {l m d : ℚ_[p]} (hs : l+m=1) (hl : ‖l‖<1)
    (hd : d.valuation=0) (hd₀ : d≠0) :
    ∃ x y : ℚ_[p], x≠0 ∧ JS l m x y ∧ IsSquare (x/d) := by
  have hp₀ : (p:ℚ_[p])≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨r,hr,hrv,hrd⟩ : ∃ r : ℚ_[p], r≠0 ∧ r.valuation=0 ∧ r^2≠d := by
    by_cases he : d=1
    · exact ⟨2,by norm_num,unit_val (norm_two hp),by rw [he];norm_num⟩
    · exact ⟨1,one_ne_zero,Padic.valuation_one,by simpa using Ne.symm he⟩
  let x := (p:ℚ_[p])*r^2
  let u := (p:ℚ_[p])*d
  have hx₀ : x≠0 := mul_ne_zero hp₀ (pow_ne_zero 2 hr)
  have hu₀ : u≠0 := mul_ne_zero hp₀ hd₀
  have hx : x.valuation=1 := by
    unfold x
    rw [Padic.valuation_mul hp₀ (pow_ne_zero 2 hr),Padic.valuation_pow,hrv,Padic.valuation_p]
    ring
  have hu : u.valuation=1 := by
    unfold u
    rw [Padic.valuation_mul hp₀ hd₀,hd,Padic.valuation_p]
    ring
  have hne : x≠u := fun h => hrd (mul_left_cancel₀ hp₀ h)
  obtain ⟨y,hy₀,hy⟩ := val_one_JS hp hs hl hx
  obtain ⟨v,hv₀,hv⟩ := val_one_JS hp hs hl hu
  obtain ⟨v',hv',hne'⟩ : ∃ v' : ℚ_[p], JS l m u v' ∧ x*v'≠u*y := by
    by_cases h : x*v=u*y
    · refine ⟨-v,by unfold JS; rw [neg_sq];exact hv,?_⟩
      rw [mul_neg,h]
      exact neg_ne_self.mpr (mul_ne_zero hu₀ hy₀)
    · exact ⟨v,hv,h⟩
  obtain ⟨z,w,b,hw,hb,hb₀⟩ := chord hy hv' hne hne'
  have hz₀ : z≠0 := by intro h;rw [h,mul_zero] at hb; exact pow_ne_zero 2 hb₀ hb.symm
  refine ⟨z,w,hz₀,hw,(isSquare_iff_exists_sq _).mpr ⟨b/(p*r*d),?_⟩⟩
  rw [div_pow,← hb]
  unfold x u
  field_simp

/-- All B classes at a zero of λ, by intersecting a chord through two points of
valuation one. No local quotient-size formula is used. -/
theorem JS_small_surj (hp : p≠2) {l m : ℚ_[p]} (hs : l+m=1) (hl : ‖l‖<1)
    {z : ℚ_[p]} (hz : z≠0) :
    ∃ x y : ℚ_[p], x≠0 ∧ JS l m x y ∧ IsSquare (x/z) := by
  obtain ⟨d,hd₀,hz',hd⟩ := normalize_square hz
  rcases hd with hd|hd
  · obtain ⟨x,y,hx,hy,hc⟩ := unit_JS hp hs hl hd hd₀
    exact ⟨x,y,hx,hy,transport_class hd₀ hc hz'⟩
  · obtain ⟨y,-,hy⟩ := val_one_JS hp hs hl hd
    exact ⟨d,y,hd₀,hy,hz'⟩


private theorem mod_zero (x : ℤ_[p]) :
    PadicInt.toZMod x=0 ↔ ‖x‖<1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,← PadicInt.norm_lt_one_iff_dvd]

private theorem mod_unit (x : ℤ_[p]) :
    PadicInt.toZMod x≠0 ↔ ‖x‖=1 := by
  rw [Ne,mod_zero,not_lt]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one x) h,fun h => h.ge⟩

private theorem lift_square (hp : p≠2) {x : ℤ_[p]} (hx : PadicInt.toZMod x≠0)
    (hsq : IsSquare (PadicInt.toZMod x)) : IsSquare (x:ℚ_[p]) := by
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hsq
  let a : ℤ_[p] := r.val
  have ha : PadicInt.toZMod (a^2)=PadicInt.toZMod x := by
    unfold a
    rw [map_pow,map_natCast,ZMod.natCast_zmod_val,hr]
  have hbd : ‖x-a^2‖<1 := (mod_zero _).mp (by rw [map_sub,ha,sub_self])
  have hu : ‖a^2‖=1 := (mod_unit _).mp (ha ▸ hx)
  rw [PadicInt.norm_def,PadicInt.coe_pow] at hu
  rw [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_pow] at hbd
  have hne : (a:ℚ_[p])^2≠0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hs : IsSquare ((x:ℚ_[p])/(a:ℚ_[p])^2) := near_ratio hp (by rwa [hu])
  simpa only [div_mul_cancel₀ _ hne] using hs.mul (IsSquare.sq (a:ℚ_[p]))

private theorem lift_nonsquare_div (hp : p≠2) {x d : ℤ_[p]}
    (hx : ¬IsSquare (PadicInt.toZMod x)) (hd : ¬IsSquare (PadicInt.toZMod d)) :
    IsSquare ((x:ℚ_[p])/(d:ℚ_[p])) := by
  have hx₀ : PadicInt.toZMod x≠0 := fun h => hx (h ▸ IsSquare.zero)
  have hd₀ : PadicInt.toZMod d≠0 := fun h => hd (h ▸ IsSquare.zero)
  have hm : PadicInt.toZMod (x*d)≠0 := by rw [map_mul];exact mul_ne_zero hx₀ hd₀
  have hs : IsSquare (PadicInt.toZMod (x*d)) := by
    rw [← quadraticChar_one_iff_isSquare hm,map_mul,map_mul,
        quadraticChar_neg_one_iff_not_isSquare.mpr hx,
        quadraticChar_neg_one_iff_not_isSquare.mpr hd]
    norm_num
  have hs' := lift_square hp hm hs
  rw [PadicInt.coe_mul] at hs'
  have h₀ : (d:ℚ_[p])≠0 := by
    apply norm_ne_zero_iff.mp
    rw [← PadicInt.norm_def,(mod_unit _).mp hd₀]
    norm_num
  rw [show (x:ℚ_[p])/(d:ℚ_[p])=(x:ℚ_[p])*d/(d:ℚ_[p])^2 by field_simp]
  exact hs'.div (IsSquare.sq _)

private theorem lift_branch {a b : ℤ_[p]} {x : ZMod p}
    (hd : PadicInt.toZMod a ^2 - 4*PadicInt.toZMod b≠0)
    (hx : x^2+PadicInt.toZMod a*x+PadicInt.toZMod b=0) :
    ∃ r : ℤ_[p], PadicInt.toZMod r=x ∧ r^2+a*r+b=0 := by
  let s : ℤ_[p] := x.val
  have hs : PadicInt.toZMod s=x := by unfold s; rw [map_natCast,ZMod.natCast_zmod_val]
  have h₁ : ‖s^2+a*s+b‖<1 := (mod_zero _).mp (by
    rw [map_add,map_add,map_pow,map_mul,hs];exact hx)
  have h₂ : ‖2*s+a‖=1 := by
    apply (mod_unit _).mp
    rw [map_add,map_mul,map_ofNat,hs]
    intro h
    apply hd
    linear_combination (2*x+PadicInt.toZMod a)*h - 4*hx
  let f : Polynomial ℤ_[p] := X^2+C a*X+C b
  have hf : ‖aeval s (derivative f)‖=1 := by
    simpa [f,derivative_X_pow,one_add_one_eq_two] using h₂
  have ht : ‖aeval s f‖ < ‖aeval s (derivative f)‖^2 := by
    rw [hf,one_pow]
    simpa [f] using h₁
  obtain ⟨r,hr,hr',-⟩ := hensels_lemma ht
  rw [hf,← mod_zero,map_sub,hs,sub_eq_zero] at hr'
  exact ⟨r,hr',by simpa [f] using hr⟩

private theorem lift_affine (hp : p≠2) {a b : ℤ_[p]} {x : ZMod p} (hx₀ : x≠0)
    (hd : PadicInt.toZMod a ^2 - 4*PadicInt.toZMod b≠0)
    (hx : IsSquare (x*(x^2+PadicInt.toZMod a*x+PadicInt.toZMod b))) :
    ∃ (r : ℤ_[p]) (y : ℚ_[p]), PadicInt.toZMod r=x ∧
      y^2=(r:ℚ_[p])*((r:ℚ_[p])^2+a*r+b) := by
  by_cases ht : x^2+PadicInt.toZMod a*x+PadicInt.toZMod b=0
  · obtain ⟨r,hr,hr'⟩ := lift_branch hd ht
    have he := congrArg (fun z : ℤ_[p] => (z:ℚ_[p])) hr'
    simp only [PadicInt.coe_add,PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_zero] at he
    exact ⟨r,0,hr,by rw [he];ring⟩
  let r : ℤ_[p] := x.val
  have hr : PadicInt.toZMod r=x := by unfold r;rw [map_natCast,ZMod.natCast_zmod_val]
  have hrd : PadicInt.toZMod (r*(r^2+a*r+b))=x*(x^2+PadicInt.toZMod a*x+PadicInt.toZMod b) :=
    by rw [map_mul,map_add,map_add,map_pow,map_mul,hr]
  have hn : PadicInt.toZMod (r*(r^2+a*r+b))≠0 := by rw [hrd];exact mul_ne_zero hx₀ ht
  have hs := lift_square hp hn (by rwa [hrd])
  rw [PadicInt.coe_mul,PadicInt.coe_add,PadicInt.coe_add,PadicInt.coe_pow,PadicInt.coe_mul] at hs
  obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp hs
  exact ⟨r,y,hr,hy.symm⟩

/-- The finite-field nonsquare lemma plus Hensel lifting realizes all even classes
on a good integral model, counting the two exceptional classes separately. -/
theorem good_even_lift (hp : p≠2) {a b z : ℚ_[p]} (ha : ‖a‖≤1) (hb : ‖b‖=1)
    (hd : ‖a^2-4*b‖=1) (hz : z≠0) (he : Even z.valuation) :
    IsSquare z ∨ IsSquare (b/z) ∨
      ∃ x y : ℚ_[p], x≠0 ∧ y^2=x*(x^2+a*x+b) ∧ IsSquare (x/z) := by
  obtain ⟨k,hk⟩ := he
  have hp₀ : (p:ℚ_[p])≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let r := (p:ℚ_[p])^(-k)
  have hr : r≠0 := zpow_ne_zero _ hp₀
  let d := r^2*z
  have hd₀ : d≠0 := mul_ne_zero (pow_ne_zero 2 hr) hz
  have hdu : ‖d‖=1 := by
    rw [Padic.norm_eq_zpow_neg_valuation hd₀]
    unfold d
    rw [Padic.valuation_mul (pow_ne_zero 2 hr) hz,Padic.valuation_pow]
    unfold r
    rw [Padic.valuation_zpow,Padic.valuation_p,hk]
    norm_num
    ring_nf
    simp
  have hrz : IsSquare (d/z) := by unfold d; rw [mul_div_cancel_right₀ _ hz]; exact IsSquare.sq r
  let A : ℤ_[p] := ⟨a,ha⟩
  let B : ℤ_[p] := ⟨b,hb.le⟩
  let D : ℤ_[p] := ⟨d,hdu.le⟩
  have hB₀ : PadicInt.toZMod B≠0 := (mod_unit _).mpr hb
  have hD₀ : PadicInt.toZMod D≠0 := (mod_unit _).mpr hdu
  by_cases hD : IsSquare (PadicInt.toZMod D)
  · left
    have hs : IsSquare d := lift_square hp hD₀ hD
    rw [show z=d/r^2 by unfold d;field_simp]
    exact hs.div (IsSquare.sq r)
  right
  by_cases hB : IsSquare (PadicInt.toZMod B)
  · right
    have hk' : ringChar (ZMod p)≠2 := by rw [ringChar.eq _ p];exact hp
    have hp' : (2:ZMod p)≠0 := by
      intro h
      have hdv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      rcases (Nat.dvd_prime Nat.prime_two).mp hdv with h₁|h₁
      · exact (Fact.out : p.Prime).ne_one h₁
      · exact hp h₁
    have hdisc : PadicInt.toZMod A ^2 - 4*PadicInt.toZMod B≠0 := by
      rw [← map_pow,← map_ofNat (PadicInt.toZMod : ℤ_[p] →+* ZMod p) 4,← map_mul,← map_sub]
      apply (mod_unit _).mpr
      have h4 := PadicInt.coe_natCast (p:=p) 4
      norm_num at h4
      rw [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_pow,PadicInt.coe_mul,h4]
      exact hd
    obtain ⟨t,ht,ht'⟩ := finite_nonsquare_x hk' hp' hB₀ hB hdisc
    have ht₀ : t≠0 := fun h => ht (h ▸ IsSquare.zero)
    obtain ⟨x,y,hx,hy⟩ := lift_affine hp ht₀ hdisc ht'
    have hx₀ : (x:ℚ_[p])≠0 := by
      apply norm_ne_zero_iff.mp
      rw [← PadicInt.norm_def,(mod_unit _).mp (by rw [hx];exact ht₀)]
      norm_num
    have hc : IsSquare ((x:ℚ_[p])/d) := lift_nonsquare_div hp (by rwa [hx]) hD
    exact ⟨x,y,hx₀,hy,transport_class hd₀ hc hrz⟩
  · exact Or.inl (transport_class hd₀ (lift_nonsquare_div hp hB hD) hrz)

/-- Local image with the square-class representative fixed. For nonzero d,
the chosen x-coordinate is automatically nonzero, including for the classes
of the two exceptional points. -/
def DRep (m d : ℚ_[p]) : Prop := ∃ r V : ℚ_[p], r≠0 ∧ JS' m (d*r^2) V
def BRep (l m d : ℚ_[p]) : Prop := ∃ r Y : ℚ_[p], r≠0 ∧ JS l m (d*r^2) Y

private theorem B_of_point {l m x y z : ℚ_[p]} (hz : z≠0) (hx : x≠0)
    (hy : JS l m x y) (hc : IsSquare (x/z)) : BRep l m z := by
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hc
  have he : z*r^2=x := by rw [← hr,mul_div_cancel₀ _ hz]
  refine ⟨r,y,?_,by rwa [he]⟩
  intro h
  rw [h] at he
  simp [hx.symm] at he

private theorem D_of_point {m x y z : ℚ_[p]} (hz : z≠0) (hx : x≠0)
    (hy : JS' m x y) (hc : IsSquare (x/z)) : DRep m z := by
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hc
  have he : z*r^2=x := by rw [← hr,mul_div_cancel₀ _ hz]
  refine ⟨r,y,?_,by rwa [he]⟩
  intro h
  rw [h] at he
  simp [hx.symm] at he

private theorem B_of_square (hp : p≠2) {l m z : ℚ_[p]} (hs : l+m=1)
    (hz : z≠0) (ht : IsSquare z) : BRep l m z := by
  obtain ⟨r,hr,hrl⟩ : ∃ r : ℚ_[p], 1<‖r‖ ∧ ‖l‖<‖r‖ := by
    have h : (1:ℝ)<p := mod_cast (Fact.out : p.Prime).one_lt
    have hp₀ : (p:ℚ_[p])≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hp' : ‖(p:ℚ_[p])⁻¹‖=(p:ℝ) := by
      rw [Padic.norm_eq_zpow_neg_valuation (inv_ne_zero hp₀),Padic.valuation_inv,
        Padic.valuation_p,neg_neg,zpow_one]
    by_cases hl : ‖l‖≤1
    · exact ⟨(p:ℚ_[p])⁻¹, by rwa [hp'],by rw [hp']; exact hl.trans_lt h⟩
    · refine ⟨(p:ℚ_[p])⁻¹*l,?_,?_⟩ <;> rw [norm_mul,hp'] <;> nlinarith
  let x := r^2
  have hx : 1<‖x‖ := by unfold x; rw [norm_pow]; nlinarith
  have hxl : ‖l‖<‖x‖ := by unfold x; rw [norm_pow];nlinarith
  have hx₀ : x≠0 := norm_ne_zero_iff.mp (by linarith)
  have hxl' : ‖x-l‖=‖x‖ := by
    exact (Padic.norm_eq_of_norm_sub_lt_right
      (z1:=x-l) (z2:=x) (by rw [show x-l-x= -l by ring,norm_neg];exact hxl))
  have hx₁ : x-l≠0 := norm_ne_zero_iff.mp (by rw [hxl'];exact norm_ne_zero_iff.mpr hx₀)
  have h₄ : ‖(4:ℚ_[p])‖=1 := by rw [show (4:ℚ_[p])=2^2 by norm_num,norm_pow,norm_two hp];norm_num
  have hb : ‖(1+4*x/(x-l)^2)-1‖<1 := by
    rw [add_sub_cancel_left,norm_div,norm_mul,h₄,one_mul,norm_pow (x-l),hxl']
    apply (div_lt_one (by nlinarith)).mpr
    nlinarith
  have hy : IsSquare (x*(x^2+2*(1+m)*x+l^2)) := by
    rw [show x^2+2*(1+m)*x+l^2=(1+4*x/(x-l)^2)*(x-l)^2 by
          rw [add_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hx₁)]
          linear_combination 2*x*hs]
    exact (IsSquare.sq r).mul ((odd_square_ball hp hb).mul (IsSquare.sq _))
  obtain ⟨y,hy'⟩ := (isSquare_iff_exists_sq _).mp hy
  exact B_of_point hz hx₀ (y:=y) hy'.symm ((IsSquare.sq r).div ht)

private theorem D_of_square {m z : ℚ_[p]} (hz : z≠0) (ht : IsSquare z) : DRep m z :=
  D_of_point hz one_ne_zero (y:=0) (by unfold JS';ring) (by simpa using ht.inv)

private theorem even_of_rep {x r : ℚ_[p]} (hx : x≠0) (hr : r≠0)
    (he : Even (x*r^2).valuation) : Even x.valuation := by
  rw [Padic.valuation_mul hx (pow_ne_zero 2 hr), Padic.valuation_pow] at he
  obtain ⟨k,hk⟩ := he
  refine ⟨k-r.valuation,?_⟩
  norm_num at hk
  omega

private theorem class_of_mul_sq {x r : ℚ_[p]} (hr : r≠0) (h : IsSquare (x*r^2)) :
    IsSquare x := by
  simpa only [mul_div_cancel_right₀ _ (pow_ne_zero 2 hr)] using h.div (IsSquare.sq r)

private theorem class_of_mul_ratio {x r l : ℚ_[p]} (hr : r≠0) (h : IsSquare (x*r^2/l)) :
    IsSquare (l/x) := by
  rw [show x*r^2/l=(x/l)*r^2 by ring] at h
  simpa only [inv_div] using (class_of_mul_sq hr h).inv

/-- Exact B-image at good places. -/
theorem BRep_good_iff (hp : p≠2) {l m z : ℚ_[p]} (hs : l+m=1) (hl : ‖l‖=1)
    (hm : ‖m‖=1) (hz : z≠0) : BRep l m z ↔ Even z.valuation := by
  constructor
  · rintro ⟨r,y,hr,hy⟩
    exact even_of_rep hz hr (JS_good hl hm (mul_ne_zero hz (pow_ne_zero 2 hr)) hy)
  intro he
  have ha : ‖2*(1+m)‖≤1 := by
    rw [norm_mul,norm_two hp,one_mul]
    simpa [hm] using Padic.nonarchimedean (1:ℚ_[p]) m
  have hb : ‖l^2‖=1 := by rw [norm_pow,hl,one_pow]
  have hdisc : ‖(2*(1+m))^2-4*l^2‖=1 := by
    rw [show (2*(1+m))^2-4*l^2=2^4*m by rw [show l=1-m by linear_combination hs]; ring,
        norm_mul,norm_pow,norm_two hp,one_pow,hm,one_mul]
  rcases good_even_lift hp ha hb hdisc hz he with h|h|⟨x,y,hx,hy,hc⟩
  · exact B_of_square hp hs hz h
  · have hl₀ : l≠0 := norm_ne_zero_iff.mp (by rw [hl];norm_num)
    apply B_of_square hp hs hz
    rw [show z=l^2/(l^2/z) by field_simp]
    exact (IsSquare.sq l).div h
  · exact B_of_point hz hx hy hc

/-- Exact D-image at good places. -/
theorem DRep_good_iff (hp : p≠2) {l m z : ℚ_[p]} (hs : l+m=1) (hl : ‖l‖=1)
    (hm : ‖m‖=1) (hz : z≠0) : DRep m z ↔ Even z.valuation := by
  constructor
  · rintro ⟨r,y,hr,hy⟩
    exact even_of_rep hz hr (JSprime_good hm (mul_ne_zero hz (pow_ne_zero 2 hr)) hy)
  intro he
  have ha : ‖-(1+m)‖≤1 := by
    rw [norm_neg]
    simpa [hm] using Padic.nonarchimedean (1:ℚ_[p]) m
  have hdisc : ‖(-(1+m))^2-4*m‖=1 := by
    rw [show (-(1+m))^2-4*m=l^2 by rw [show l=1-m by linear_combination hs];ring,
        norm_pow,hl,one_pow]
  rcases good_even_lift hp ha hm hdisc hz he with h|h|⟨x,y,hx,hy,hc⟩
  · exact D_of_square hz h
  · have hm₀ : m≠0 := norm_ne_zero_iff.mp (by rw [hm];norm_num)
    exact D_of_point hz hm₀ (y:=0) (by unfold JS';ring) h
  · exact D_of_point hz hx (y:=y) (by unfold JS';rw [hy];ring) hc

theorem BRep_simple_mu_iff (hp : p≠2) {l m z : ℚ_[p]} (hs : l+m=1)
    (hm : m.valuation=1) (hz : z≠0) : BRep l m z ↔ IsSquare z := by
  refine ⟨?_,B_of_square hp hs hz⟩
  rintro ⟨r,y,hr,hy⟩
  exact class_of_mul_sq hr (J_simple_mu hp hs hm hy)

theorem DRep_simple_mu (hp : p≠2) {m z : ℚ_[p]} (hm : m.valuation=1)
    (hz : z≠0) : DRep m z := by
  obtain ⟨x,y,hx,hy,hc⟩ := JSprime_simple_surj hp hm hz
  exact D_of_point hz hx hy hc

theorem BRep_small (hp : p≠2) {l m z : ℚ_[p]} (hs : l+m=1)
    (hl : ‖l‖<1) (hz : z≠0) : BRep l m z := by
  obtain ⟨x,y,hx,hy,hc⟩ := JS_small_surj hp hs hl hz
  exact B_of_point hz hx hy hc

theorem DRep_small_iff (hp : p≠2) {l m z : ℚ_[p]} (hs : l+m=1)
    (hl : ‖l‖<1) (hz : z≠0) : DRep m z ↔ IsSquare z := by
  refine ⟨?_,D_of_square hz⟩
  rintro ⟨r,y,hr,hy⟩
  exact class_of_mul_sq hr (Jprime_small hp hs hl hy).2

theorem BRep_pole_iff (hp : p≠2) {l m z : ℚ_[p]} (hs : l+m=1)
    (hl : 1<‖l‖) (hz : z≠0) : BRep l m z ↔ IsSquare z ∨ IsSquare (l/z) := by
  constructor
  · rintro ⟨r,y,hr,hy⟩
    exact (JS_pole hp hs hl hy).imp (class_of_mul_sq hr) (class_of_mul_ratio hr)
  rintro (h|h)
  · exact B_of_square hp hs hz h
  · have hl₀ : l≠0 := norm_ne_zero_iff.mp (by linarith)
    exact B_of_point hz hl₀ (pole_class_realized hs).1 h

theorem DRep_pole_iff (hp : p≠2) {m z : ℚ_[p]} (hm : m.valuation= -1)
    (hz : z≠0) : DRep m z ↔ IsSquare z ∨ IsSquare (m/z) := by
  constructor
  · rintro ⟨r,y,hr,hy⟩
    exact (JSprime_pole hp hm (mul_ne_zero hz (pow_ne_zero 2 hr)) hy).imp
      (class_of_mul_sq hr) (class_of_mul_ratio hr)
  rintro (h|h)
  · exact D_of_square hz h
  · have hm₀ : m≠0 := by intro h';rw [h'] at hm;simp at hm
    exact D_of_point hz hm₀ (y:=0) (by unfold JS';ring) h

end Odd

section RealPlace

def RealDRep (m d : ℝ) : Prop := ∃ r V : ℝ, r≠0 ∧ JS' m (d*r^2) V
def RealBRep (l m d : ℝ) : Prop := ∃ r Y : ℝ, r≠0 ∧ JS l m (d*r^2) Y

theorem real_D_iff {m d : ℝ} (hm : 0 < m) (hd : d≠0) : RealDRep m d ↔ 0 < d := by
  constructor
  · rintro ⟨r,v,hr,hv⟩
    apply lt_of_not_ge
    intro h
    have hx : d*r^2<0 := mul_neg_of_neg_of_pos (lt_of_le_of_ne h hd) (sq_pos_of_ne_zero hr)
    have hh := mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg hx (by linarith : d*r^2-1<0)) (by linarith : d*r^2-m<0)
    unfold JS' at hv
    nlinarith [sq_nonneg v]
  · intro h
    refine ⟨Real.sqrt (1/d),0,(Real.sqrt_pos.2 (by positivity)).ne',?_⟩
    unfold JS'
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hd]
    ring

theorem real_B_all {l m d : ℝ} (hs : l+m=1) (hl : 0 < l) (hm : 0 < m)
    (hd : d≠0) : RealBRep l m d := by
  rcases lt_or_gt_of_ne hd with h|h
  · have ht : 0< -l/d := div_pos_of_neg_of_neg (neg_neg_of_pos hl) h
    refine ⟨Real.sqrt (-l/d),2*l*Real.sqrt m,(Real.sqrt_pos.2 ht).ne',?_⟩
    unfold JS
    rw [Real.sq_sqrt ht.le,mul_div_cancel₀ _ hd,mul_pow,Real.sq_sqrt hm.le]
    linear_combination 2*l^2*hs
  · have ht : 0< l/d := div_pos hl h
    refine ⟨Real.sqrt (l/d),2*l,(Real.sqrt_pos.2 ht).ne',?_⟩
    unfold JS
    rw [Real.sq_sqrt ht.le,mul_div_cancel₀ _ hd]
    linear_combination -2*l^2*hs

end RealPlace

/-- Norm orthogonality for the chosen representatives, not just the point
coordinates. This step works over every characteristic-zero field. -/
theorem norm_on_representatives {k : Type*} [Field k] [CharZero k] {l m x u r t y v : k}
    (hs : l+m=1) (hx : x≠0) (hu : u≠0) (hr : r≠0) (ht : t≠0)
    (hy : JS l m (x*r^2) y) (hv : JS' m (u*t^2) v) : Represents x u := by
  obtain ⟨a,b,hab⟩ := ordinary_orthogonality hs (mul_ne_zero hx (pow_ne_zero 2 hr))
    (mul_ne_zero hu (pow_ne_zero 2 ht)) hy hv
  refine ⟨a/t,r*b/t,?_⟩
  field_simp
  linear_combination hab

theorem norm_B_D {p : ℕ} [Fact p.Prime] {l m x u : ℚ_[p]}
    (hs : l+m=1) (hx : x≠0) (hu : u≠0) (hy : BRep l m x) (hv : DRep m u) :
    Represents x u := by
  obtain ⟨r,y,hr,hy⟩ := hy
  obtain ⟨t,v,ht,hv⟩ := hv
  exact norm_on_representatives hs hx hu hr ht hy hv

end FiveTermLocal

#print axioms FiveTermLocal.ordinary_orthogonality
#print axioms FiveTermLocal.exceptional_orthogonality
#print axioms FiveTermLocal.Jprime_small
#print axioms FiveTermLocal.J_simple_mu

#print axioms FiveTermLocal.JS_good
#print axioms FiveTermLocal.JSprime_good
#print axioms FiveTermLocal.JS_pole
#print axioms FiveTermLocal.JSprime_pole
#print axioms FiveTermLocal.pole_class_realized
#print axioms FiveTermLocal.JSprime_simple_surj

#print axioms FiveTermLocal.JS_small_surj

#print axioms FiveTermLocal.finite_nonsquare_x
#print axioms FiveTermLocal.good_even_lift
#print axioms FiveTermLocal.BRep_good_iff
#print axioms FiveTermLocal.DRep_good_iff
#print axioms FiveTermLocal.BRep_simple_mu_iff
#print axioms FiveTermLocal.DRep_simple_mu
#print axioms FiveTermLocal.BRep_small
#print axioms FiveTermLocal.DRep_small_iff
#print axioms FiveTermLocal.BRep_pole_iff
#print axioms FiveTermLocal.DRep_pole_iff
#print axioms FiveTermLocal.real_D_iff
#print axioms FiveTermLocal.real_B_all
#print axioms FiveTermLocal.norm_on_representatives
#print axioms FiveTermLocal.norm_B_D
