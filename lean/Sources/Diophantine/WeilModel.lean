import DotsWeilLines

/- Red 135 (consolidated before first elaboration). -/
/-! The actual affine group law, including the vertical exception.
The normalized symbol on p,q is the numerator line minus the vertical at
p+q. Its row is [p]+[q]−[p+q] away from the origin. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace DotsWeil
open DotsCurve Stamp WeierstrassCurve
variable {k:Type} [Field k] [DecidableEq k] {m x y u v:k}

inductive Basic (m:k) : Stamp (k×k) (UnitsAdd k)→Prop
  | none : Basic m blank
  | vert (x y:k) (h:y^2=curve m x) : Basic m (pole m x y)
  | line (L:Sec m) : Basic m L.stamp

theorem Basic.test [CharZero k] (hm:m≠0) (hl:m≠1)
    {s t:Stamp (k×k) (UnitsAdd k)} (hs:Basic m s) (ht:Basic m t) : Hit clash s t:=by
  cases hs with
  | none=>exact hit_zero _ _
  | vert x y h=>
    cases ht with
    | none=>exact hit_end _ _
    | vert _ _ e=>exact poles h e
    | line M=>exact M.pole_hit hm hl h
  | line L=>
    cases ht with
    | none=>exact hit_end _ _
    | vert u v e=>exact (L.pole_hit hm hl e).rev clash_symm clash_order (l:=[(u,v),(u,-v)]) (l':=L.items) rfl rfl
    | line M=>exact L.reciprocity M hm hl

section
variable (hp:(E m).Nonsingular x y) (hq:(E m).Nonsingular u v)
    (h:¬(x=u ∧ y=(E m).negY u v))

include hp hq h in
theorem sec_spec :
    let r:=(E m).slope x u y v
    let z:=(E m).addX x u r
    x+u+z=1+m+r^2 ∧
      x*u+x*z+u*z=m-2*r*(y-r*x) ∧
      x*u*z=(y-r*x)^2:=by
  have e:=Affine.addPolynomial_slope hp.1 hq.1 h
  rw [Affine.addPolynomial_eq,neg_inj,Cubic.prod_X_sub_C_eq,Cubic.toPoly_injective] at e
  let r:=(E m).slope x u y v
  let z:=(E m).addX x u r
  have e₁: -r^2-0*r+ -(1+m)= -(x+u+z):=congrArg Cubic.b e
  have e₂:2*x*r^2+(0*x-2*y-0)*r+(-0*y+m)=x*u+x*z+u*z:=congrArg Cubic.c e
  have e₃: -x^2*r^2+(2*x*y+0*x)*r-(y^2+0*y-0)= -(x*u*z):=congrArg Cubic.d e
  refine ⟨?_,?_,?_⟩
  · change x+u+z=1+m+r^2
    linear_combination e₁
  · change x*u+x*z+u*z=m-2*r*(y-r*x)
    linear_combination -e₂
  · change x*u*z=(y-r*x)^2
    linear_combination e₃

def secant (hp:(E m).Nonsingular x y) (hq:(E m).Nonsingular u v)
    (h:¬(x=u ∧ y=(E m).negY u v)) : Sec m where
  tilt:=(E m).slope x u y v
  ν:=y-(E m).slope x u y v*x
  x:=x
  y:=u
  z:=(E m).addX x u ((E m).slope x u y v)
  first:=(sec_spec hp hq h).1
  second:=(sec_spec hp hq h).2.1
  third:=(sec_spec hp hq h).2.2

theorem secant_rows (f:k×k→UnitsAdd k) :
    (secant hp hq h).stamp.row f =
    f (x,y)+(f (u,v)+f ((E m).addX x u ((E m).slope x u y v),
      -(E m).addY x u y ((E m).slope x u y v))) := by
  let r:=(E m).slope x u y v
  have e₁:(secant hp hq h).atX x=y:=by
    change r*x+(y-r*x)=y
    ring
  have e₂:(secant hp hq h).atX u=v:=by
    by_cases he:x=u
    · exact (congrArg (secant hp hq h).atX he.symm).trans (e₁.trans (Affine.Y_eq_of_Y_ne hp.1 hq.1 he (fun e=>h ⟨he,e⟩)))
    change (E m).slope x u y v*u+(y-(E m).slope x u y v*x)=v
    rw [Affine.slope_of_X_ne he]
    field_simp [sub_ne_zero.mpr he]
    <;> ring
  have e₃:(secant hp hq h).atX ((E m).addX x u ((E m).slope x u y v))=
      -(E m).addY x u y ((E m).slope x u y v):=by
    rw [Affine.addY,neg_y,neg_neg,Affine.negAddY]
    change r*((E m).addX x u r)+(y-r*x)=r*((E m).addX x u r-x)+y
    ring
  rw [Sec.rows]
  change ([x,u,(E m).addX x u ((E m).slope x u y v)].map
    (fun w=>f (w,(secant hp hq h).atX w))).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,e₁,e₂,e₃]

end

def chord : Points m→Points m→Stamp (k×k) (UnitsAdd k)
  | .zero,_ => blank
  | .some ..,.zero => blank
  | .some x y hp,.some u v hq =>
    if h:x=u ∧ y=(E m).negY u v then pole m x y
    else (secant hp hq h).stamp.minus
      (pole m ((E m).addX x u ((E m).slope x u y v))
        ((E m).addY x u y ((E m).slope x u y v)))

theorem chord_data (p q:Points m):
    ∃s t,Basic m s ∧ Basic m t ∧ chord p q=s.minus t:=by
  have e (u:Stamp (k×k) (UnitsAdd k)):u=u.minus blank:=by cases u; simp [minus,blank]
  cases p with
  | zero=>exact ⟨_,_,.none,.none,e blank⟩
  | some x y hp=>
    cases q with
    | zero=>exact ⟨_,_,.none,.none,e blank⟩
    | some u v hq=>
      simp only [chord]
      split
      · exact ⟨_,_,.vert x y (equation.mp hp.1),.none,e _⟩
      · rename_i h
        exact ⟨_,_,.line (secant hp hq h),
          .vert _ _ (equation.mp (Affine.nonsingular_add hp hq h).1),rfl⟩

theorem chord_row (p q:Points m) : (chord p q).row=chordRow p q:=by
  apply AddMonoidHom.ext
  intro f
  rw [chordRow_apply,edge]
  cases p with
  | zero=>
    change (0:UnitsAdd k)=0+evalAt q f-evalAt ((0:Points m)+q) f
    rw [zero_add,zero_add,sub_self]
  | some x y hp=>
    cases q with
    | zero=>
      change (0:UnitsAdd k)=f (x,y)+0-f (x,y)
      rw [add_zero,sub_self]
    | some u v hq=>
      simp only [chord]
      by_cases h:x=u ∧ y=(E m).negY u v
      · obtain ⟨hx,he⟩:=h
        subst u
        rw [dite_eq_left (show x=x ∧ y=(E m).negY x v from ⟨rfl,he⟩),pole_row,Affine.Point.add_of_Y_eq rfl he]
        change f (x,y)+f (x,-y)=f (x,y)+f (x,v)-0
        rw [neg_y] at he
        rw [he,neg_neg,sub_zero]
      rw [dite_eq_right h,minus,AddMonoidHom.sub_apply,secant_rows,pole_row,Affine.Point.add_some h]
      let z:=(E m).addX x u ((E m).slope x u y v)
      let w:=(E m).addY x u y ((E m).slope x u y v)
      change f (x,y)+(f (u,v)+f (z, -w))-(f (z,w)+f (z,-w))=f (x,y)+f (u,v)-f (z,w)
      abel

theorem chord_test [CharZero k] (hm:m≠0) (hl:m≠1) (p q r s:Points m) :
    Hit clash (chord p q) (chord r s):=by
  obtain ⟨a,b,ha,hb,h⟩:=chord_data p q
  obtain ⟨c,d,hc,hd,e⟩:=chord_data r s
  rw [h,e]
  exact ((Basic.test hm hl ha hc).right (Basic.test hm hl ha hd)).left
    ((Basic.test hm hl hb hc).right (Basic.test hm hl hb hd))

end DotsWeil
#print axioms DotsWeil.sec_spec
#print axioms DotsWeil.chord_row
#print axioms DotsWeil.chord_test

end

/- Red 136 (consolidated before first elaboration). -/
/-! Construction of the Miller data on the original Legendre model.
Associativity follows from the rigidity of the rational defect. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace DotsWeil
open DotsCurve Stamp WeierstrassCurve Filter Polynomial
variable {k:Type} [Field k] [DecidableEq k] {m:k}

def value (p q z:Points m) := evalAt z (chord p q).val

@[simp] theorem value_origin (p q:Points m) : value p q 0=0:=rfl
@[simp] theorem value_start (q z:Points m) : value 0 q z=0:=map_zero (evalAt z)

variable [CharZero k]

theorem reciprocal (hm:m≠0) (hl:m≠1) (p q u v:Points m) :
    edge (value p q) u v=
      edge (value u v) p q+edge (fun z=>edge (markSign clash z) u v) p q:=
  stamp_recip clash chord chord_row (chord_test hm hl) p q u v

private def ratioSwap (hm:m≠0) (hl:m≠1) (p q:Points m) :
    Points m →+ UnitsAdd k where
  toFun z:=value p q z-value q p z
  map_zero':=by simp
  map_add' u v:=by
    have h:edge (value p q) u v=edge (value q p) u v:=by
      rw [reciprocal hm hl p q,reciprocal hm hl q p]
      unfold edge
      rw [add_comm p q]
      abel
    rw [edge,edge] at h
    rw [←sub_eq_zero] at h ⊢
    calc
      _ = -((value p q u+value p q v-value p q (u+v))-
          (value q p u+value q p v-value q p (u+v))):=by abel
      _ = _:=by rw [h,neg_zero]

variable [IsAlgClosed k]

theorem Basic.fraction {s:Stamp (k×k) (UnitsAdd k)} (hs:Basic m s):
    Ratio (fun z:Points m=>evalAt z s.val):=by
  cases hs with
  | none=>
    change Ratio (fun z:Points m=>evalAt z (0:k×k→UnitsAdd k))
    simp only [map_zero]
    exact Ratio.trivial
  | vert x y h=>
    refine Ratio.of_chart _ (X-C x) 0 ?_
    filter_upwards [eventually_cofinite_ne (0:Points m),eventually_ne_x x] with z hz hx
    cases z with
    | zero=>exact False.elim (hz rfl)
    | some u v p=>
      change u≠x at hx
      change scalar (vertical m x y (u,v))=_
      simp [vertical,hx,omit_of_ne (sub_ne_zero.mpr hx),lin,ab]
  | line L=>
    let p:k[X]:= -(C L.tilt*X+C L.ν)
    refine Ratio.of_chart _ p 1 ?_
    filter_upwards [eventually_cofinite_ne (0:Points m),
      lin_regular (p:=p) (q:=1) (m:=m) (Or.inr one_ne_zero)] with z hz ht
    cases z with
    | zero=>exact False.elim (hz rfl)
    | some x y hp=>
      have he:lin p 1 (.some x y hp:Points m)=y-L.atX x:=by
        simp [lin,p,ab,ord,Sec.atX]
        ring
      rw [he] at ht ⊢
      change scalar (L.leading (x,y))=_
      simp [Sec.leading,sub_ne_zero.mp ht,omit_of_ne ht]

theorem value_fraction (p q:Points m) : Ratio (value p q):=by
  obtain ⟨s,t,hs,ht,h⟩:=chord_data p q
  have hr:value p q=(fun z:Points m=>evalAt z s.val-evalAt z t.val):=by
    funext z
    rw [value,h]
    exact map_sub _ _ _
  rw [hr]
  exact hs.fraction.sub ht.fraction

theorem value_swap (hm:m≠0) (hl:m≠1) (p q z:Points m) :
    value p q z=value q p z:=
  sub_eq_zero.mp (Ratio.rigid hm hl (ratioSwap hm hl p q)
    ((value_fraction p q).sub (value_fraction q p)) z)

def data (hm:m≠0) (hl:m≠1) : Symbols (Points m) (UnitsAdd k) where
  c:=value
  s:=markSign clash
  left:=value_start
  origin:=value_origin
  symm:=value_swap hm hl
  sign0 _:=rfl
  sign_end p:=by cases p <;> rfl
  order p q:=by
    cases p <;> cases q
    · exact zero_add 0
    · exact zero_add 0
    · exact zero_add 0
    · exact clash_order _ _
  recip:=reciprocal hm hl
  assoc:=chord_assoc hm hl (reciprocal hm hl) value_fraction

end DotsWeil
#print axioms DotsWeil.reciprocal
#print axioms DotsWeil.value_fraction
#print axioms DotsWeil.value_swap
#print axioms DotsWeil.data
