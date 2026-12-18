import DotsCrossKRatio
import DotsCrossKChord

/-! Normalized symbols on the original model and its actual addition law. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace DotsLift.CrossPrime.Triad
open DotsWeil (UnitsAdd lg sign lg_neg sign_order clash clash_symm clash_order
  oneOr omit_ne omit_zero omit_of_ne value_lg scalar_lg lg_zero lg_one lg_mul
  residue residue_nil residue_cons residue_ne lg_residue sum_equal root_lower
  raw raw_cons raw_nil raw_hit raw_mem slope_hit slopeAt edge Symbols
  Stamp scalar scalar_add scalar_neg scalar_zero scalar_one scalar_ne scalar_inj)
open DotsWeil.Stamp
open WeierstrassCurve
variable {k:Type} [Field k] [DecidableEq k] {α β x y u v:k}

variable {D:Type} [AddCommGroup D]
def evalAt (z:Points α β) : (k×k→D) →+ D :=
  match z with
  | .zero=>0
  | .some x y _=>{ toFun := fun f=>f (x,y),map_zero' := rfl,map_add' := fun _ _=>rfl }

variable [DecidableEq k]
def chordRow (u v:Points α β) : (k×k→D) →+ D :=
  evalAt u+evalAt v-evalAt (u+v)

theorem chordRow_apply (u v:Points α β) (f:k×k→D) :
    chordRow u v f=edge (fun z:Points α β=>evalAt z f) u v:=rfl

def markSign (s:k×k→k×k→D) (p q:Points α β) : D :=
  evalAt p (fun t=>evalAt q (s t))

theorem sign_edge (s:k×k→k×k→D) (p u v:Points α β) :
    edge (markSign s p) u v=evalAt p (fun t=>chordRow u v (s t)):=by
  cases p with
  | zero=>simp [edge,markSign,evalAt]
  | some _ _ _=>rfl

theorem stamp_recip (s:k×k→k×k→D) (L:Points α β→Points α β→Stamp (k×k) D)
    (hl:∀p q,(L p q).row=chordRow p q)
    (h:∀p q x y,Stamp.Hit s (L p q) (L x y)) (p q x y:Points α β) :
    edge (fun z=>evalAt z (L p q).val) x y=
      edge (fun z=>evalAt z (L x y).val) p q+
      edge (fun z=>edge (markSign s z) x y) p q:=by
  have e:=h p q x y
  unfold Stamp.Hit at e
  rw [hl p q,hl x y] at e
  simp only [sign_edge]
  exact e

inductive Basic (α β:k) : Stamp (k×k) (UnitsAdd k)→Prop
  | none : Basic α β blank
  | vert (x y:k) (h:y^2=curve α β x) : Basic α β (pole α β x y)
  | line (L:Sec α β) : Basic α β L.stamp

theorem Basic.test [CharZero k] (hα:α≠0) (hm:β≠0) (hl:α≠β)
    {s t:Stamp (k×k) (UnitsAdd k)} (hs:Basic α β s) (ht:Basic α β t) : Hit clash s t:=by
  cases hs with
  | none=>exact hit_zero _ _
  | vert x y h=>
    cases ht with
    | none=>exact hit_end _ _
    | vert _ _ e=>exact poles h e
    | line M=>exact M.pole_hit hα hm hl h
  | line L=>
    cases ht with
    | none=>exact hit_end _ _
    | vert u v e=>exact (L.pole_hit hα hm hl e).rev clash_symm clash_order (l:=[(u,v),(u,-v)]) (l':=L.items) rfl rfl
    | line M=>exact L.reciprocity M hα hm hl

section
variable (hp:(E α β).Nonsingular x y) (hq:(E α β).Nonsingular u v)
    (h:¬(x=u ∧ y=(E α β).negY u v))

include hp hq h in
theorem sec_spec :
    let r:=(E α β).slope x u y v
    let z:=(E α β).addX x u r
    x+u+z=α+β+r^2 ∧
      x*u+x*z+u*z=α*β-2*r*(y-r*x) ∧
      x*u*z=(y-r*x)^2:=by
  have e:=Affine.addPolynomial_slope hp.1 hq.1 h
  rw [Affine.addPolynomial_eq,neg_inj,Cubic.prod_X_sub_C_eq,Cubic.toPoly_injective] at e
  let r:=(E α β).slope x u y v
  let z:=(E α β).addX x u r
  have e₁: -r^2-0*r+ -(α+β)= -(x+u+z):=congrArg Cubic.b e
  have e₂:2*x*r^2+(0*x-2*y-0)*r+(-0*y+α*β)=x*u+x*z+u*z:=congrArg Cubic.c e
  have e₃: -x^2*r^2+(2*x*y+0*x)*r-(y^2+0*y-0)= -(x*u*z):=congrArg Cubic.d e
  refine ⟨?_,?_,?_⟩
  · change x+u+z=α+β+r^2
    linear_combination e₁
  · change x*u+x*z+u*z=α*β-2*r*(y-r*x)
    linear_combination -e₂
  · change x*u*z=(y-r*x)^2
    linear_combination e₃

def secant (hp:(E α β).Nonsingular x y) (hq:(E α β).Nonsingular u v)
    (h:¬(x=u ∧ y=(E α β).negY u v)) : Sec α β where
  tilt:=(E α β).slope x u y v
  ν:=y-(E α β).slope x u y v*x
  x:=x
  y:=u
  z:=(E α β).addX x u ((E α β).slope x u y v)
  first:=(sec_spec hp hq h).1
  second:=(sec_spec hp hq h).2.1
  third:=(sec_spec hp hq h).2.2

theorem secant_rows (f:k×k→UnitsAdd k) :
    (secant hp hq h).stamp.row f =
    f (x,y)+(f (u,v)+f ((E α β).addX x u ((E α β).slope x u y v),
      -(E α β).addY x u y ((E α β).slope x u y v))) := by
  let r:=(E α β).slope x u y v
  have e₁:(secant hp hq h).atX x=y:=by
    change r*x+(y-r*x)=y
    ring
  have e₂:(secant hp hq h).atX u=v:=by
    by_cases he:x=u
    · exact (congrArg (secant hp hq h).atX he.symm).trans (e₁.trans (Affine.Y_eq_of_Y_ne hp.1 hq.1 he (fun e=>h ⟨he,e⟩)))
    change (E α β).slope x u y v*u+(y-(E α β).slope x u y v*x)=v
    rw [Affine.slope_of_X_ne he]
    field_simp [sub_ne_zero.mpr he]
    <;> ring
  have e₃:(secant hp hq h).atX ((E α β).addX x u ((E α β).slope x u y v))=
      -(E α β).addY x u y ((E α β).slope x u y v):=by
    rw [Affine.addY,neg_y,neg_neg,Affine.negAddY]
    change r*((E α β).addX x u r)+(y-r*x)=r*((E α β).addX x u r-x)+y
    ring
  rw [Sec.rows]
  change ([x,u,(E α β).addX x u ((E α β).slope x u y v)].map
    (fun w=>f (w,(secant hp hq h).atX w))).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,e₁,e₂,e₃]

end

def chord : Points α β→Points α β→Stamp (k×k) (UnitsAdd k)
  | .zero,_ => blank
  | .some ..,.zero => blank
  | .some x y hp,.some u v hq =>
    if h:x=u ∧ y=(E α β).negY u v then pole α β x y
    else (secant hp hq h).stamp.minus
      (pole α β ((E α β).addX x u ((E α β).slope x u y v))
        ((E α β).addY x u y ((E α β).slope x u y v)))

theorem chord_data (p q:Points α β):
    ∃s t,Basic α β s ∧ Basic α β t ∧ chord p q=s.minus t:=by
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

theorem chord_row (p q:Points α β) : (chord p q).row=chordRow p q:=by
  apply AddMonoidHom.ext
  intro f
  rw [chordRow_apply,edge]
  cases p with
  | zero=>
    change (0:UnitsAdd k)=0+evalAt q f-evalAt ((0:Points α β)+q) f
    rw [zero_add,zero_add,sub_self]
  | some x y hp=>
    cases q with
    | zero=>
      change (0:UnitsAdd k)=f (x,y)+0-f (x,y)
      rw [add_zero,sub_self]
    | some u v hq=>
      simp only [chord]
      by_cases h:x=u ∧ y=(E α β).negY u v
      · obtain ⟨hx,he⟩:=h
        subst u
        rw [dite_eq_left (show x=x ∧ y=(E α β).negY x v from ⟨rfl,he⟩),pole_row,Affine.Point.add_of_Y_eq rfl he]
        change f (x,y)+f (x,-y)=f (x,y)+f (x,v)-0
        rw [neg_y] at he
        rw [he,neg_neg,sub_zero]
      rw [dite_eq_right h,minus,AddMonoidHom.sub_apply,secant_rows,pole_row,Affine.Point.add_some h]
      let z:=(E α β).addX x u ((E α β).slope x u y v)
      let w:=(E α β).addY x u y ((E α β).slope x u y v)
      change f (x,y)+(f (u,v)+f (z, -w))-(f (z,w)+f (z,-w))=f (x,y)+f (u,v)-f (z,w)
      abel

theorem chord_test [CharZero k] (hα:α≠0) (hm:β≠0) (hl:α≠β) (p q r s:Points α β) :
    Hit clash (chord p q) (chord r s):=by
  obtain ⟨a,b,ha,hb,h⟩:=chord_data p q
  obtain ⟨c,d,hc,hd,e⟩:=chord_data r s
  rw [h,e]
  exact ((Basic.test hα hm hl ha hc).right (Basic.test hα hm hl ha hd)).left
    ((Basic.test hα hm hl hb hc).right (Basic.test hα hm hl hb hd))

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.sec_spec
#print axioms DotsLift.CrossPrime.Triad.chord_row
#print axioms DotsLift.CrossPrime.Triad.chord_test

end

/- Red 136 (consolidated before first elaboration). -/
/-! Construction of the Miller data on the original Legendre model.
Associativity follows from the rigidity of the rational defect. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace DotsLift.CrossPrime.Triad
open DotsWeil (UnitsAdd lg sign lg_neg sign_order clash clash_symm clash_order
  oneOr omit_ne omit_zero omit_of_ne value_lg scalar_lg lg_zero lg_one lg_mul
  residue residue_nil residue_cons residue_ne lg_residue sum_equal root_lower
  raw raw_cons raw_nil raw_hit raw_mem slope_hit slopeAt edge Symbols
  Stamp scalar scalar_add scalar_neg scalar_zero scalar_one scalar_ne scalar_inj)
open DotsWeil.Stamp
open WeierstrassCurve Filter Polynomial
variable {k:Type} [Field k] [DecidableEq k] {α β:k}

def value (p q z:Points α β) := evalAt z (chord p q).val

@[simp] theorem value_origin (p q:Points α β) : value p q 0=0:=rfl
@[simp] theorem value_start (q z:Points α β) : value 0 q z=0:=map_zero (evalAt z)

variable [CharZero k]

theorem reciprocal (hα:α≠0) (hm:β≠0) (hl:α≠β) (p q u v:Points α β) :
    edge (value p q) u v=
      edge (value u v) p q+edge (fun z=>edge (markSign clash z) u v) p q:=
  stamp_recip clash chord chord_row (chord_test hα hm hl) p q u v

private def ratioSwap (hα:α≠0) (hm:β≠0) (hl:α≠β) (p q:Points α β) :
    Points α β →+ UnitsAdd k where
  toFun z:=value p q z-value q p z
  map_zero':=by simp
  map_add' u v:=by
    have h:edge (value p q) u v=edge (value q p) u v:=by
      rw [reciprocal hα hm hl p q,reciprocal hα hm hl q p]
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

theorem Basic.fraction {s:Stamp (k×k) (UnitsAdd k)} (hs:Basic α β s):
    Ratio (fun z:Points α β=>evalAt z s.val):=by
  cases hs with
  | none=>
    change Ratio (fun z:Points α β=>evalAt z (0:k×k→UnitsAdd k))
    simp only [map_zero]
    exact Ratio.trivial
  | vert x y h=>
    refine Ratio.of_chart _ (X-C x) 0 ?_
    filter_upwards [eventually_cofinite_ne (0:Points α β),eventually_ne_x x] with z hz hx
    cases z with
    | zero=>exact False.elim (hz rfl)
    | some u v p=>
      change u≠x at hx
      change scalar (vertical α β x y (u,v))=_
      simp [vertical,hx,omit_of_ne (sub_ne_zero.mpr hx),lin,ab]
  | line L=>
    let p:k[X]:= -(C L.tilt*X+C L.ν)
    refine Ratio.of_chart _ p 1 ?_
    filter_upwards [eventually_cofinite_ne (0:Points α β),
      lin_regular (p:=p) (q:=1) (α:=α) (β:=β) (Or.inr one_ne_zero)] with z hz ht
    cases z with
    | zero=>exact False.elim (hz rfl)
    | some x y hp=>
      have he:lin p 1 (.some x y hp:Points α β)=y-L.atX x:=by
        simp [lin,p,ab,ord,Sec.atX]
        ring
      rw [he] at ht ⊢
      change scalar (L.leading (x,y))=_
      simp [Sec.leading,sub_ne_zero.mp ht,omit_of_ne ht]

theorem value_fraction (p q:Points α β) : Ratio (value p q):=by
  obtain ⟨s,t,hs,ht,h⟩:=chord_data p q
  have hr:value p q=(fun z:Points α β=>evalAt z s.val-evalAt z t.val):=by
    funext z
    rw [value,h]
    exact map_sub _ _ _
  rw [hr]
  exact hs.fraction.sub ht.fraction

theorem value_swap (hα:α≠0) (hm:β≠0) (hl:α≠β) (p q z:Points α β) :
    value p q z=value q p z:=
  sub_eq_zero.mp (Ratio.rigid hα hm hl (ratioSwap hα hm hl p q)
    ((value_fraction p q).sub (value_fraction q p)) z)

def data (hα:α≠0) (hm:β≠0) (hl:α≠β) : Symbols (Points α β) (UnitsAdd k) where
  c:=value
  s:=markSign clash
  left:=value_start
  origin:=value_origin
  symm:=value_swap hα hm hl
  sign0 _:=rfl
  sign_end p:=by cases p <;> rfl
  order p q:=by
    cases p <;> cases q
    · exact zero_add 0
    · exact zero_add 0
    · exact zero_add 0
    · exact clash_order _ _
  recip:=reciprocal hα hm hl
  assoc:=chord_assoc hα hm hl (reciprocal hα hm hl) value_fraction

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.reciprocal
#print axioms DotsLift.CrossPrime.Triad.value_fraction
#print axioms DotsLift.CrossPrime.Triad.value_swap
#print axioms DotsLift.CrossPrime.Triad.data
