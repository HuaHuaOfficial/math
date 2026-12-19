import ReciprocalSums.DescentCohomology.CTFrobBall

/-! At the split node, the tangent *is* absolute Frobenius off the node.
We work in the half-unit quotient itself; it need not be a field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 490000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet.Dyadic
open IsUltrametricDist WeierstrassCurve
open scoped Classical
local notation "C" => ℂ_[2]
variable {m x y t z r w:C}

theorem node_scale_red {a b:B} (P:(E m).Nonsingular x y)
    (hm:Sat (Unram.U m) 0) (hx:Sat (X x) a) (hy:Sat (Y x y) b) :
    b^2+a*b=a^3 := by
  have he:=((hy.pow 2).add (hx.mul hy)).related
    (((hx.pow 3).add ((four_even.mul hm).mul (hx.pow 2))).add (hm.mul hx))
    (scale P)
  simpa only [zero_mul,one_mul,add_zero] using he
theorem node_sample_bound (hm:Sat (Unram.U m) 0) : ‖1-m‖≤1/4 := by
  have h:=hm.bound
  unfold Unram.U at h
  rw [norm_div,show (16:C)=2^4 by norm_num,norm_pow,two_norm,div_le_iff₀ (by norm_num)] at h
  linarith
theorem node_large_in (hm:Sat (Unram.U m) 0) (P:(E m).Nonsingular x y) (hx:4≤‖X x‖) :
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
        (mul_lt_of_lt_one_left (by linarith) ((node_sample_bound hm).trans_lt (by norm_num)))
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
theorem node_vertical (hm:Sat (Unram.U m) 0) (P:(E m).Nonsingular x y)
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
  apply node_large_in hm R
  have hb:=sub_norm_le (sub_norm_le (sub_norm_le (le_refl ‖l‖)
    ((four_even.mul hm).bound.trans (by linarith))) (hx.trans (by linarith))) (ht.trans (by linarith))
  have hc : ‖l-4*Unram.U m-X x-X t‖<‖l^2‖ := by rw [norm_pow];nlinarith
  rw [hr,show l^2+l-4*Unram.U m-X x-X t=l^2+(l-4*Unram.U m-X x-X t) by ring,
    norm_dominates hc,norm_pow]
  nlinarith
variable {a b c l:B}
theorem node_lift_sum (hm:Sat (Unram.U m) 0) (P:(E m).Nonsingular x y)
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

theorem node_lift_tangent (hm:Sat (Unram.U m) 0) (P:(E m).Nonsingular x y)
    (hx:Sat (X x) a) (hy:Sat (Y x y) b) (hi:‖X x‖=1) :
    ∃ (s g:C) (R:(E m).Nonsingular s g) (l:B),
      (.some x y P:Points m)+(.some x y P:Points m)=.some s g R ∧
      Sat (X s) (l^2+l-a-a) ∧ Sat (Y s g) (-(l+1)*(l^2+l-a-a)+l*a-b) ∧
      l*a=3*a^2-b := by
  obtain ⟨v,hv'⟩:= Sat.exists_of (x:=(X x)⁻¹) (by rw [norm_inv,hi,inv_one])
  have hv := (hx.mul hv').related Sat.one (mul_inv_cancel₀ (Tube.unit_nonzero hi))
  have hd : Sat (2*Y x y+X x) a := by
    simpa only [zero_mul,zero_add] using ((twice_even.mul hy).add hx)
  have hu:=hd.unit hv' hv
  have hn:=neg_slope (m:=m) (Tube.unit_nonzero hu)
  have hN : Sat (3*(X x)^2+8*Unram.U m*X x+Unram.U m-Y x y) (3*a^2-b) := by
    simpa only [zero_mul,add_zero] using
      ((((three.mul (hx.pow 2)).add ((eight_even.mul hm).mul hx)).add hm).sub hy)
  have ht:=tan_eq P hn
  obtain ⟨l,hl⟩:=Sat.lift_product (s:=chordAt m x x y y) hu (by rw [ht];exact hN.bound)
  obtain ⟨s,g,R,he,hr,hg⟩:=node_lift_sum hm P P (fun hh=>hn hh.2) hx hy hx hl
  exact ⟨s,g,R,l,he,hr,hg,(hl.mul hd).related hN ht⟩

theorem tangent_node {v:B} (he:b^2+a*b=a^3) (hv:a*v=1)
    (hl:l*a=3*a^2-b) :
    l^2+l-a-a=a^2 ∧ -(l+1)*(l^2+l-a-a)+l*a-b=b^2 := by
  have h : l*a=a^2-b := by
    linear_combination hl + a^2 * two
  have e : l*a^2=b^2 := by
    linear_combination a*h - he
  have heq : l^2+l-a-a=a^2 := by
    have hs : (l^2+l-a-a-a^2)*a^2=0 := by
      linear_combination (l*a+a^2-b)*h + e + (b^2-a^2*b-a^3)*two
    have hb := congrArg (fun u:B => u*v^2) hs
    rw [mul_assoc,←mul_pow,hv,one_pow,mul_one,zero_mul] at hb
    exact sub_eq_zero.mp hb
  refine ⟨heq,?_⟩
  rw [heq]
  linear_combination -e + h - (b^2+b)*two

theorem node_unit_case (hm:Sat (Unram.U m) 0)
    (P:(E m).Nonsingular x y) (Q:(E m).Nonsingular t z)
    (hi:‖X x‖=1) (ha:Sat (X x) a) (hb:Sat (Y x y) b)
    (ht:Sat (X t) (a^2)) (hz:Sat (Y t z) (b^2)) :
    Tube.ball 1 ((.some x y P:Points m)+.some x y P-.some t z Q) := by
  have he:=node_scale_red P hm ha hb
  obtain ⟨v,hv⟩:=ha.inverse hi
  obtain ⟨s,g,T,l,hT,hs,hg,hl⟩:=node_lift_tangent hm P ha hb hi
  obtain ⟨h₁,h₂⟩:=tangent_node he hv hl
  rw [hT,sub_eq_add_neg,Affine.Point.neg_some]
  apply node_vertical hm T _ hs.bound ht.bound (hs.close ht h₁)
  have hn : Y t ((E m).negY t z)= -Y t z-X t := by
    rw [neg_y]
    unfold Y X
    ring
  rw [hn]
  have h₅ : Sat (Y s g-(-Y t z-X t)) (a^2) := by
    have h₀:=hg.sub (hz.neg.sub ht)
    rw [h₂,show b^2-(-b^2-a^2)=a^2 by linear_combination b^2*two] at h₀
    exact h₀
  have hnorm:=h₅.close (ha.pow 2) rfl
  have hh := norm_dominates (a:=(X x)^2) (b:=(Y s g-(-Y t z-X t))-(X x)^2)
    (by rw [norm_pow,hi,one_pow];linarith)
  rw [add_comm,sub_add_cancel,norm_pow,hi,one_pow] at hh
  exact hh

end ReciprocalSums.CrossDyad.Node
