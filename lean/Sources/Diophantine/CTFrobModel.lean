import DotsCTFrobChord

/-!
# The lifted chord and the integral formal neighborhood

This uses precisely the affine law of E m, not a newly axiomatized
reduction map.  All congruences are in O_C₂/(2).  In particular a
vertical limiting chord gives a slope of absolute value at least 2.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsCT.LocalTwo.Unram
open DotsCurve DotsCurve.Center.Receiver
open DotsCurve.Center.Receiver.CM.Tate DotsCurve.Center.Receiver.CM.QSeries.Sheet.Dyadic
open IsUltrametricDist WeierstrassCurve
open scoped Classical
local notation "C" => ℂ_[2]
variable {m x y t z r w:C}

def X (x:C) := (x-1)/4
def Y (x y:C) := (y-(x-1))/8
def U (m:C) := (1-m)/16
def chordAt (m x t y z:C) := ((E m).slope x t y z-1)/2

theorem scale (P:(E m).Nonsingular x y) :
    (Y x y)^2+X x*Y x y=(X x)^3+4*U m*(X x)^2+U m*X x := by
  unfold X Y U
  linear_combination (equation.mp P.1)/64

theorem tan_eq (P:(E m).Nonsingular x y) (h:y≠(E m).negY x y) :
    chordAt m x x y y*(2*Y x y+X x)=
      3*(X x)^2+8*U m*X x+U m-Y x y := by
  have he := (Tube.slope P P (fun e=>h e.2)).2 rfl
  unfold X Y U chordAt
  linear_combination he/16

theorem chord_eq (P:(E m).Nonsingular x y) (Q:(E m).Nonsingular t z)
    (h:¬(x=t ∧ y=(E m).negY t z)) :
    chordAt m x t y z*(X x-X t)=Y x y-Y t z := by
  have he := (Tube.slope P Q h).1
  unfold X Y chordAt
  linear_combination he/8

theorem sum_coords (P:(E m).Nonsingular x y) (Q:(E m).Nonsingular t z)
    (h:¬(x=t ∧ y=(E m).negY t z)) :
    let l:=chordAt m x t y z
    ∃ (s b:C) (R:(E m).Nonsingular s b),
      (.some x y P:Points m)+(.some t z Q:Points m)=.some s b R ∧
      X s=l^2+l-4*U m-X x-X t ∧
      Y s b= -(l+1)*X s+l*X x-Y x y := by
  intro l
  refine ⟨_,_,Affine.nonsingular_add P Q h,Affine.Point.add_some h,?_,?_⟩
  · simp only [X,l,U,chordAt,Affine.addX,DotsCurve.E]
    ring
  dsimp only [X,Y,l,chordAt,Affine.addY,Affine.negAddY]
  rw [neg_y]
  ring

theorem twice_even : Sat 2 0 := by
  exact Sat.zero.move (by rw [sub_zero,two_norm])
theorem four_even : Sat 4 0 := by
  simpa only [show (2:C)*2=4 by norm_num,mul_zero] using twice_even.mul twice_even
theorem eight_even : Sat 8 0 := by
  simpa only [show (4:C)*2=8 by norm_num,mul_zero] using four_even.mul twice_even
theorem three : Sat 3 3 := by simpa using Sat.nat 3

theorem scale_red {a b:B} (P:(E m).Nonsingular x y)
    (hm:Sat (U m) 1) (hx:Sat (X x) a) (hy:Sat (Y x y) b) :
    b^2+a*b=a^3+a := by
  have he:=((hy.pow 2).add (hx.mul hy)).related
    (((hx.pow 3).add ((four_even.mul hm).mul (hx.pow 2))).add (hm.mul hx))
    (scale P)
  simpa only [zero_mul,one_mul,add_zero] using he

theorem neg_slope (h:2*Y x y+X x≠0) : y≠(E m).negY x y := by
  rw [neg_y]
  intro he
  apply h
  unfold X Y
  linear_combination he/8

theorem y_bdd (P:(E m).Nonsingular x y)
    (hm:‖U m‖≤1) (hx:‖X x‖≤1) : ‖Y x y‖≤1 := by
  by_contra! hy
  have h₁ : ‖(X x)^3+4*U m*(X x)^2+U m*X x‖≤1 := by
    obtain ⟨a,ha⟩:= Sat.exists_of hx
    obtain ⟨u,hu⟩:= Sat.exists_of hm
    exact (((ha.pow 3).add ((four_even.mul hu).mul (ha.pow 2))).add (hu.mul ha)).bound
  rw [←scale P] at h₁
  have hh:=sub_norm_le (h₁.trans hy.le) (Tube.unit_mul hx le_rfl (a:=‖Y x y‖) (y:=Y x y))
  rw [add_sub_cancel_right,norm_pow] at hh
  nlinarith

theorem sample_bound (hm:Sat (U m) 1) : ‖1-m‖≤1/4 := by
  have h:=hm.bound
  unfold U at h
  rw [norm_div,show (16:C)=2^4 by norm_num,norm_pow,two_norm,div_le_iff₀ (by norm_num)] at h
  linarith

theorem nfour : ‖(4:C)‖=1/4 := by rw [show (4:C)=2^2 by norm_num,norm_pow,two_norm];norm_num

theorem large_in (hm:Sat (U m) 1) (P:(E m).Nonsingular x y) (hx:4≤‖X x‖) :
    Tube.ball 1 (.some x y P:Points m) := by
  let u := x-1
  let v := y-u
  let d := 1-m
  have h₁ : 1≤‖u‖ := by
    rw [X,norm_div,nfour,le_div_iff₀ (by norm_num)] at hx
    unfold u
    linarith
  have h₂ : ‖u‖≤‖v‖ := by
    by_contra! h
    have hA := Tube.translate P
    change Tube.Model d u v at hA
    have hB : u^3=v^2+2*u*v-d*(u^2+u) := by
      unfold Tube.Model at hA
      linear_combination -hA
    have hsq : ‖u‖≤‖u‖^2 := by nlinarith
    have hcu : ‖u‖^2≤‖u‖^3 := by
      rw [show ‖u‖^3=‖u‖^2*‖u‖ by ring]
      exact le_mul_of_one_le_right (sq_nonneg _) h₁
    have hv : ‖v^2‖<‖u‖^2 := by rw [norm_pow];nlinarith [norm_nonneg v]
    have hu : ‖2*u*v‖<‖u‖^2 := by
      rw [norm_mul,norm_mul,two_norm]
      nlinarith [mul_lt_mul_of_pos_left h (show 0<‖u‖ by linarith),
        mul_nonneg (norm_nonneg u) (norm_nonneg v)]
    have hd : ‖d*(u^2+u)‖<‖u‖^2 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (add_norm_le (norm_pow u 2).le hsq)
        (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_left (by linarith) ((sample_bound hm).trans_lt (by norm_num)))
    have hc : ‖u^3‖<‖u‖^2 := by
      rw [hB,sub_eq_add_neg]
      refine (norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · exact (norm_add_le_max _ _).trans_lt (max_lt hv hu)
      rwa [norm_neg]
    rw [norm_pow] at hc
    exact hc.not_ge hcu
  have h₃:=h₁.trans h₂
  have hv : 0<‖v‖:=lt_of_lt_of_le zero_lt_one h₃
  refine ⟨⟨norm_pos_iff.mp hv,?_⟩,?_⟩
  · rw [norm_div,norm_neg,norm_one,div_le_iff₀ hv,one_mul];exact h₃
  rw [Tube.spot,norm_div,norm_neg,div_le_iff₀ hv,one_mul]
  exact h₂

theorem norm_dominates {a b:C} (h:‖b‖<‖a‖) : ‖a+b‖=‖a‖ := by
  refine le_antisymm ((norm_add_le_max _ _).trans (max_le le_rfl h.le)) ?_
  have he := norm_add_le_max (a+b) (-b)
  rw [←sub_eq_add_neg,add_sub_cancel_right,norm_neg] at he
  exact (le_max_iff.mp he).resolve_right h.not_ge

theorem vertical (hm:Sat (U m) 1) (P:(E m).Nonsingular x y)
    (Q:(E m).Nonsingular t z) (hx:‖X x‖≤1) (ht:‖X t‖≤1)
    (hd:‖X x-X t‖≤1/2) (hj:‖Y x y-Y t z‖=1) :
    Tube.ball 1 ((.some x y P:Points m)+.some t z Q) := by
  by_cases h:x=t ∧ y=(E m).negY t z
  · rw [Affine.Point.add_of_Y_eq h.1 h.2]
    exact Tube.zero_in (by norm_num)
  obtain ⟨r,w,R,he,hr,-⟩:=sum_coords P Q h
  have hs:=congrArg norm (chord_eq P Q h)
  rw [norm_mul,hj] at hs
  let l:=chordAt m x t y z
  have hl : 2≤‖l‖ := by
    have h₀:=mul_le_mul_of_nonneg_left hd (norm_nonneg l)
    change ‖l‖*‖X x-X t‖=1 at hs
    linarith
  rw [he]
  apply large_in hm R
  have hb:=sub_norm_le (sub_norm_le (sub_norm_le (le_refl ‖l‖)
    ((four_even.mul hm).bound.trans (by linarith))) (hx.trans (by linarith))) (ht.trans (by linarith))
  have hc : ‖l-4*U m-X x-X t‖<‖l^2‖ := by rw [norm_pow];nlinarith
  rw [hr,show l^2+l-4*U m-X x-X t=l^2+(l-4*U m-X x-X t) by ring,
    norm_dominates hc,norm_pow]
  nlinarith

section Integral
variable {a b c l:B}

theorem Sat.lift_product {s v:C} (h:‖v‖=1) (hs:‖s*v‖≤1) : ∃u:B, Sat s u := by
  rw [norm_mul,h,mul_one] at hs
  exact Sat.exists_of hs

theorem lift_sum (hm:Sat (U m) 1) (P:(E m).Nonsingular x y)
    (Q:(E m).Nonsingular t z)
    (hn:¬(x=t ∧ y=(E m).negY t z)) (ha:Sat (X x) a) (hb:Sat (Y x y) b)
    (hc:Sat (X t) c) (hl:Sat (chordAt m x t y z) l) :
    ∃ (s g:C) (R:(E m).Nonsingular s g),
      (.some x y P:Points m)+(.some t z Q:Points m)=.some s g R ∧
      Sat (X s) (l^2+l-a-c) ∧ Sat (Y s g) (-(l+1)*(l^2+l-a-c)+l*a-b) := by
  obtain ⟨s,g,R,he,hs,hg⟩:=sum_coords P Q hn
  refine ⟨s,g,R,he,?_⟩
  have hh : Sat (X s) (l^2+l-a-c) := by
    rw [hs]
    simpa only [zero_mul,sub_zero] using
      (((((hl.pow 2).add hl).sub (four_even.mul hm)).sub ha).sub hc)
  rw [hg]
  exact ⟨hh,(((hl.add Sat.one).neg.mul hh).add (hl.mul ha)).sub hb⟩

theorem lift_tangent (hm:Sat (U m) 1) (P:(E m).Nonsingular x y)
    (hx:Sat (X x) a) (hy:Sat (Y x y) b) (hi:‖X x‖=1) :
    ∃ (s g:C) (R:(E m).Nonsingular s g) (l:B),
      (.some x y P:Points m)+(.some x y P:Points m)=.some s g R ∧
      Sat (X s) (l^2+l-a-a) ∧ Sat (Y s g) (-(l+1)*(l^2+l-a-a)+l*a-b) ∧
      l*a=3*a^2+1-b := by
  obtain ⟨v,hv'⟩:= Sat.exists_of (x:=(X x)⁻¹) (by rw [norm_inv,hi,inv_one])
  have hv := (hx.mul hv').related Sat.one (mul_inv_cancel₀ (Tube.unit_nonzero hi))
  have hd : Sat (2*Y x y+X x) a := by
    simpa only [zero_mul,zero_add] using ((twice_even.mul hy).add hx)
  have hu:=hd.unit hv' hv
  have hn:=neg_slope (m:=m) (Tube.unit_nonzero hu)
  have hN : Sat (3*(X x)^2+8*U m*X x+U m-Y x y) (3*a^2+1-b) := by
    simpa only [zero_mul,add_zero] using
      ((((three.mul (hx.pow 2)).add ((eight_even.mul hm).mul hx)).add hm).sub hy)
  have ht:=tan_eq P hn
  obtain ⟨l,hl⟩:=Sat.lift_product (s:=chordAt m x x y y) hu (by rw [ht];exact hN.bound)
  obtain ⟨s,g,R,he,hr,hg⟩:=lift_sum hm P P (fun hh=>hn hh.2) hx hy hx hl
  exact ⟨s,g,R,l,he,hr,hg,(hl.mul hd).related hN ht⟩

/-- Exact simultaneous reduction of P, FP, F²P in the half-unit ring. -/
theorem unit_case (hm:Sat (U m) 1)
    (P:(E m).Nonsingular x y) (Q:(E m).Nonsingular t z)
    (R:(E m).Nonsingular r w) (hi:‖X x‖=1)
    (ha:Sat (X x) a) (hb:Sat (Y x y) b)
    (ht:Sat (X t) (a^2)) (hz:Sat (Y t z) (b^2))
    (hr:Sat (X r) (a^4)) (hw:Sat (Y r w) (b^4)) :
    Tube.ball 1 ((.some x y P:Points m)+.some x y P+.some t z Q+.some r w R) := by
  have he:=scale_red P hm ha hb
  obtain ⟨v,hv⟩:=ha.inverse hi
  obtain ⟨s,g,T,l,hT,hs,hg,hl⟩:=lift_tangent hm P ha hb hi
  rw [hT]
  let p:=l^2+l-a-a
  let q:= -(l+1)*p+l*a-b
  have hp : (p-a^2)*a^2=1 := by
    obtain ⟨_,_,_,_,_,_,hh⟩:=short he hv hl (p:=p) rfl
    exact hh
  have hst:= (hs.sub ht).unit ht hp
  have hn : ¬(t=s ∧ z=(E m).negY s g) := by
    intro h
    rw [h.1,sub_self,norm_zero] at hst
    exact zero_ne_one hst
  have hh : chordAt m t s z g*(X s-X t)=Y s g-Y t z := by
    linear_combination -chord_eq Q T hn
  obtain ⟨j,hj⟩:=Sat.lift_product (s:=chordAt m t s z g) hst
    (by rw [hh];exact (hg.sub hz).bound)
  have hj' : j*(p-a^2)=q-b^2 := (hj.mul (hs.sub ht)).related (hg.sub hz) hh
  obtain ⟨h₁,h₂⟩:=chord he hv hl (p:=p) rfl (q:=q) rfl hj'
  have hh' : j^2+j-a^2-p=a^4 := by rw [sub_right_comm,h₁]
  rw [add_comm (.some s g T:Points m) (.some t z Q:Points m)]
  obtain ⟨e,f,U',hu,h₃,h₄⟩:=lift_sum hm Q T hn ht hz hs hj
  rw [hu]
  apply vertical hm U' R h₃.bound hr.bound (h₃.close hr hh')
  have h₅ : Sat (Y e f-Y r w) (-(a^4)) := by
    have h₀:=h₄.sub hw
    change Sat _ ((-(j+1)*(j^2+j-a^2-p)+j*a^2-b^2)-b^4) at h₀
    rwa [hh',h₂] at h₀
  have hnorm:=h₅.close (ha.pow 4).neg rfl
  have h₆ := norm_dominates (a:= -((X x)^4)) (b:=(Y e f-Y r w)- -((X x)^4))
    (by rw [norm_neg,norm_pow,hi,one_pow];linarith)
  rw [add_comm, sub_add_cancel,norm_neg,norm_pow,hi,one_pow] at h₆
  exact h₆
end Integral
end DotsCT.LocalTwo.Unram
#print axioms DotsCT.LocalTwo.Unram.scale
#print axioms DotsCT.LocalTwo.Unram.sum_coords
#print axioms DotsCT.LocalTwo.Unram.large_in
#print axioms DotsCT.LocalTwo.Unram.vertical
#print axioms DotsCT.LocalTwo.Unram.lift_tangent
#print axioms DotsCT.LocalTwo.Unram.unit_case
end