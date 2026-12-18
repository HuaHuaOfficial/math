import DotsCrossKSec

/-! Arbitrary split cubic: complete normalized secant and pole tables. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsLift.CrossPrime.Triad
open DotsWeil (UnitsAdd lg sign lg_neg sign_order clash clash_symm clash_order
  oneOr omit_ne omit_zero omit_of_ne value_lg scalar_lg lg_zero lg_one lg_mul
  residue residue_nil residue_cons residue_ne lg_residue sum_equal root_lower
  raw raw_cons raw_nil raw_hit raw_mem slope_hit slopeAt edge Symbols
  Stamp scalar scalar_add scalar_neg scalar_zero scalar_one scalar_ne scalar_inj)
open DotsWeil.Stamp
variable {k:Type} [Field k] [DecidableEq k] {α β:k}

theorem self_table (l:List (k×k)) :
    table l (fun x=>table l (clash x))=(0:UnitsAdd k):=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have e:(fun x=>table (a::l) (clash x)) =
        (clash a)+(fun x=>table l (clash x)):=by
      funext x
      rw [table_cons,Pi.add_apply,clash_symm x a]
    rw [table_cons,e,map_add,table_cons,ih,add_zero,show clash a a=0 by simp [clash],zero_add]
    exact table_twice l (clash a) (clash_order a)

theorem thrice_sign : (3:ℕ) • sign k=sign k:=by
  rw [show (3:ℕ)=2+1 by rfl,succ_nsmul,two_smul,sign_order,zero_add]

theorem twice_sign : (2:ℕ) • sign k=0:=by rw [two_smul,sign_order]

namespace Sec
variable (L M:Sec α β)
def items := L.roots.map fun x=>(x,L.atX x)
def atRoot (t:k) : UnitsAdd k :=
  if L.atX t=0 then 0 else lg (residue t L.roots)-lg (2*L.atX t)
def leading (p:k×k) : UnitsAdd k :=
  if p.2=L.atX p.1 then L.atRoot p.1 else lg (p.2-L.atX p.1)
def stamp : Stamp (k×k) (UnitsAdd k) := ⟨L.leading,table L.items⟩
abbrev weight (t:k) := L.roots.count t
theorem weight_le (t:k):L.weight t≤3:=List.count_le_length (l:=L.roots)

theorem rows (f:k×k→UnitsAdd k) :
    L.stamp.row f=(L.roots.map fun x=>f (x,L.atX x)).sum:=by
  simp [stamp,items,Function.comp_def]

theorem sign_read (x y:k) : L.stamp.row (clash (x,y))=
    if y=L.atX x then (3-L.weight x) • sign k else sign k:=by
  rw [rows]
  by_cases h:y=L.atX x
  · rw [ite_eq_left h]
    have e:(fun t=>clash (x,y) (t,L.atX t))=(fun t=>if t=x then 0 else sign k):=by
      funext t
      by_cases he:t=x
      · subst t;simp [h,clash]
      simp [clash,he,Ne.symm he]
    rw [e,sum_equal,smul_zero,zero_add]
    rfl
  rw [ite_eq_right h]
  have e:(fun t=>clash (x,y) (t,L.atX t))=(fun _=>sign k):=by
    funext t
    unfold clash
    exact ite_eq_right (by
      intro he
      obtain ⟨e,e'⟩:=Prod.mk.inj he
      subst t
      exact h e')
  rw [e]
  simp [roots,sign_order]

theorem sign_parallel (h:∀x,L.atX x≠M.atX x) :
    L.stamp.row (fun p=>M.stamp.row (clash p))=sign k:=by
  rw [rows]
  simp [roots,sign_read,h,sign_order]

theorem read_parallel (ha:L.tilt=M.tilt) (hb:L.ν≠M.ν) :
    L.stamp.row M.leading=(3:ℕ) • lg (L.ν-M.ν):=by
  have h (x:k):L.atX x-M.atX x=L.ν-M.ν:=by simp [atX,ha]
  have e (x:k):L.atX x≠M.atX x:=sub_ne_zero.mp ((h x).trans_ne (sub_ne_zero.mpr hb))
  rw [rows]
  simp [roots,leading,e,h,show (3:ℕ)=2+1 by rfl,succ_nsmul,two_smul,add_assoc]

omit [DecidableEq k] in
theorem distinct_x {t x:k} (ha:L.tilt≠M.tilt) (ht:L.atX t=M.atX t) :
    L.atX x=M.atX x ↔ x=t:=by
  constructor
  · intro hx
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (L.tilt-M.tilt)*(x-t)=0 by
      unfold atX at hx ht
      linear_combination hx - ht)).resolve_left (sub_ne_zero.mpr ha)
  · rintro rfl;exact ht

theorem sign_cross {t:k} (ha:L.tilt≠M.tilt) (ht:L.atX t=M.atX t) :
    L.stamp.row (fun p=>M.stamp.row (clash p))=
      L.weight t • ((3-M.weight t) • sign k)+(3-L.weight t) • sign k:=by
  have e:(fun x=>M.stamp.row (clash (x,L.atX x)))=
      fun x=>if x=t then (3-M.weight t) • sign k else sign k:=by
    funext x
    rw [M.sign_read]
    by_cases hx:x=t
    · subst x;rw [ite_eq_left ht,ite_eq_left rfl]
    rw [ite_eq_right (mt (L.distinct_x M ha ht).mp hx),ite_eq_right hx]
  rw [rows,e,sum_equal]
  rfl

theorem read_cross {t:k} (ha:L.tilt≠M.tilt) (ht:L.atX t=M.atX t) :
    L.stamp.row M.leading=
      L.weight t • M.atRoot t+(3-L.weight t) • lg (M.tilt-L.tilt)+lg (residue t L.roots):=by
  rw [rows]
  refine root_lower L.roots t _ _ _ ?_
  intro x
  change (if L.atX x=M.atX x then M.atRoot x else lg (L.atX x-M.atX x))=_
  by_cases hx:x=t
  · subst x;simp [ht]
  have hx':L.atX x≠M.atX x:=mt (L.distinct_x M ha ht).mp hx
  have he:L.atX x-M.atX x=(M.tilt-L.tilt)*(t-x):=by
    unfold atX at ht ⊢
    linear_combination ht
  rw [ite_eq_right hx',ite_eq_right hx,he,lg_mul (sub_ne_zero.mpr ha.symm) (sub_ne_zero.mpr (Ne.symm hx))]

end Sec
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.Sec.sign_read
#print axioms DotsLift.CrossPrime.Triad.Sec.read_parallel
#print axioms DotsLift.CrossPrime.Triad.Sec.sign_cross
#print axioms DotsLift.CrossPrime.Triad.Sec.read_cross

end

/- Red 133 (consolidated before first elaboration). -/
/-! Reciprocity for nonvertical lines with every multiplicity retained.
Only the elementary identity of the two contact derivatives is needed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace DotsLift.CrossPrime.Triad.Sec
open DotsWeil (UnitsAdd lg sign lg_neg sign_order clash clash_symm clash_order
  oneOr omit_ne omit_zero omit_of_ne value_lg scalar_lg lg_zero lg_one lg_mul
  residue residue_nil residue_cons residue_ne lg_residue sum_equal root_lower
  raw raw_cons raw_nil raw_hit raw_mem slope_hit slopeAt edge Symbols
  Stamp scalar scalar_add scalar_neg scalar_zero scalar_one scalar_ne scalar_inj)
open DotsWeil.Stamp
variable {k:Type} [Field k] [DecidableEq k] [CharZero k] {α β:k}
    (L M:Sec α β) {t:k}

theorem same_stamp (ha:L.tilt=M.tilt) (hb:L.ν=M.ν) :
    L.stamp=M.stamp:=by
  have h:=same ha hb
  have e: L.atX=M.atX:=by funext x;rw [atX,atX,ha,hb]
  have r: L.atRoot=M.atRoot:=by
    funext t
    have hr:residue t L.roots=residue t M.roots:=
      (h.map (fun x=>oneOr (t-x))).prod_eq
    rw [atRoot,atRoot,e,hr]
  have hv:L.leading=M.leading:=by funext p;rw [leading,leading,e,r]
  have hw:table L.items=table (D:=UnitsAdd k) M.items:=by
    apply AddMonoidHom.ext
    intro f
    unfold items
    rw [e,table_apply,table_apply]
    exact ((h.map _).map f).sum_eq
  rw [stamp,stamp,hv,hw]

private theorem spread {D:Type} [AddCommGroup D] (n:ℕ) (x y:D) :
    n • (x+y)=n • x+n • y:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [succ_nsmul,succ_nsmul,succ_nsmul,ih];ac_rfl

private theorem collect {D:Type} [AddCommGroup D] (a b c d e f:D) (h:d+d=0) :
    (a=b+(d+c)+e+(f+d)) ↔ (a=b+c+e+f):=by
  have he:b+(d+c)+e+(f+d)=b+c+e+f+(d+d):=by ac_rfl
  rw [he,h,add_zero]

theorem parallel (ha:L.tilt=M.tilt) :
    Hit clash L.stamp M.stamp:=by
  by_cases hb:L.ν=M.ν
  · rw [L.same_stamp M ha hb]
    unfold Hit
    rw [show M.stamp.row (fun x=>M.stamp.row (clash x))=0 from self_table M.items,add_zero]
  have h:∀x,L.atX x≠M.atX x:=by intro x;simp [atX,ha,hb]
  change M.stamp.row L.leading=L.stamp.row M.leading+_
  rw [M.read_parallel L ha.symm (Ne.symm hb),L.read_parallel M ha hb,L.sign_parallel M h,
    ←neg_sub L.ν M.ν,lg_neg (sub_ne_zero.mpr hb),spread,thrice_sign,add_comm]

omit [CharZero k] in
private theorem equation (ha:L.tilt≠M.tilt) (ht:L.atX t=M.atX t) :
    Hit clash L.stamp M.stamp ↔
       M.weight t • L.atRoot t+(3-M.weight t) • lg (L.tilt-M.tilt)+lg (residue t M.roots)=
       L.weight t • M.atRoot t+(3-L.weight t) • lg (L.tilt-M.tilt)+lg (residue t L.roots)+
         L.weight t • ((3-M.weight t) • sign k):=by
  unfold Hit
  change M.stamp.row L.leading=L.stamp.row M.leading+_ ↔ _
  rw [M.read_cross L ha.symm ht.symm,L.read_cross M ha ht,L.sign_cross M ha ht,
    ←neg_sub L.tilt M.tilt,lg_neg (sub_ne_zero.mpr ha),spread]
  apply collect
  rw [←spread,sign_order,smul_zero]

private theorem repeated (ha:L.tilt≠M.tilt) (ht:L.atX t=M.atX t)
    (hl:t∈L.roots) (hr:t∈M.roots) (hu:L.atX t≠0) (hn:L.weight t≠1) :
    Hit clash L.stamp M.stamp:=by
  have dl:=L.touch hl
  have dr:=M.touch hr
  rw [ite_eq_right hn] at dl
  rw [←ht] at dr
  have hne:=mul_ne_zero (mul_ne_zero (show (2:k)≠0 by norm_num) hu) (sub_ne_zero.mpr ha)
  have hh:grad α β t-2*M.tilt*L.atX t=2*L.atX t*(L.tilt-M.tilt):=by
    linear_combination dl
  rw [hh] at dr
  have h₁:M.weight t=1:=by
    by_contra h
    rw [ite_eq_right h] at dr
    exact hne dr
  rw [ite_eq_left h₁] at dr
  have he:lg (residue t M.roots)=lg (2*L.atX t)+lg (L.tilt-M.tilt):=by
    rw [←dr,lg_mul (mul_ne_zero (by norm_num) hu) (sub_ne_zero.mpr ha)]
  rw [L.equation M ha ht,h₁,show 3-1=(2:ℕ) by rfl,twice_sign,smul_zero,add_zero,one_smul,
    atRoot,atRoot,←ht,ite_eq_right hu,ite_eq_right hu,he,add_sub_cancel_left,
    ←add_smul,Nat.add_sub_of_le (L.weight_le t)]
  rw [show (3:ℕ)=2+1 by rfl,succ_nsmul]
  abel

theorem crossing (hα:α≠0) (hm:β≠0) (hl:α≠β) (ha:L.tilt≠M.tilt)
    (ht:L.atX t=M.atX t) : Hit clash L.stamp M.stamp:=by
  have hi:t∈L.roots ↔ t∈M.roots:=by rw [L.on_curve,M.on_curve,ht]
  by_cases hx:t∈L.roots
  · have hy:=hi.mp hx
    by_cases hu:L.atX t=0
    · obtain ⟨h₁,h₂⟩:=L.branch hα hm hl hx hu
      obtain ⟨h₃,h₄⟩:=M.branch hα hm hl hy (ht.symm.trans hu)
      rw [L.equation M ha ht]
      simp only [weight,h₁,h₃,h₂,h₄,atRoot,←ht,hu,ite_true,show (3-1:ℕ)=2 by rfl,
        twice_sign,one_smul,add_zero]
    by_cases hn:L.weight t=1
    · by_cases hp:M.weight t=1
      · rw [L.equation M ha ht,hn,hp,show (3-1:ℕ)=2 by rfl,twice_sign,one_smul,
          one_smul,one_smul,add_zero,atRoot,atRoot,←ht,ite_eq_right hu,ite_eq_right hu]
        abel
      exact (M.repeated L ha.symm ht.symm hy hx (ht.symm.trans_ne hu) hp).rev
        clash_symm clash_order (l:=M.items) (l':=L.items) rfl rfl
    exact L.repeated M ha ht hx hy hu hn
  have hy:=mt hi.mpr hx
  have h₁:L.weight t=0:=List.count_eq_zero.mpr hx
  have h₂:M.weight t=0:=List.count_eq_zero.mpr hy
  have hr:residue t L.roots=residue t M.roots:=by
    have e:raw t L.roots=raw t M.roots:=by rw [L.factor,M.factor,ht]
    rwa [raw_hit,raw_hit,ite_eq_left h₁,ite_eq_left h₂] at e
  rw [L.equation M ha ht]
  simp only [h₁,h₂,hr,zero_smul,add_zero]

theorem reciprocity (hα:α≠0) (hm:β≠0) (hl:α≠β) : Hit clash L.stamp M.stamp:=by
  by_cases ha:L.tilt=M.tilt
  · exact L.parallel M ha
  apply L.crossing M hα hm hl ha (t:=(M.ν-L.ν)/(L.tilt-M.tilt))
  unfold atX
  field_simp [sub_ne_zero.mpr ha]
  ring

end DotsLift.CrossPrime.Triad.Sec
#print axioms DotsLift.CrossPrime.Triad.Sec.parallel
#print axioms DotsLift.CrossPrime.Triad.Sec.crossing
#print axioms DotsLift.CrossPrime.Triad.Sec.reciprocity

end

/- Red 134 (consolidated before first elaboration). -/
/-! Vertical lines, including the double zero at a branch point.
No disjoint-support convention. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsLift.CrossPrime.Triad
open DotsWeil (UnitsAdd lg sign lg_neg sign_order clash clash_symm clash_order
  oneOr omit_ne omit_zero omit_of_ne value_lg scalar_lg lg_zero lg_one lg_mul
  residue residue_nil residue_cons residue_ne lg_residue sum_equal root_lower
  raw raw_cons raw_nil raw_hit raw_mem slope_hit slopeAt edge Symbols
  Stamp scalar scalar_add scalar_neg scalar_zero scalar_one scalar_ne scalar_inj)
open DotsWeil.Stamp
variable {k:Type} [Field k] [DecidableEq k] {α β x y u v:k}

def vertical (α β x y:k) (p:k×k) : UnitsAdd k :=
  if p.1=x then (if y=0 then -lg (grad α β x) else 0) else lg (p.1-x)
def pole (α β x y:k): Stamp (k×k) (UnitsAdd k) :=
  ⟨vertical α β x y,table [(x,y),(x,-y)]⟩

theorem pole_row (α β x y:k) (f:k×k→UnitsAdd k) :
    (pole α β x y).row f=f (x,y)+f (x,-y):=by simp [pole]

theorem pole_rev (α β x y:k):pole α β x y=pole α β x (-y):=by
  have h:vertical α β x y=vertical α β x (-y):=by funext p;simp [vertical]
  have e:table [(x,y),(x,-y)]=table (D:=UnitsAdd k) [(x,-y),(x,- -y)]:=by
    apply AddMonoidHom.ext
    intro f
    simp [add_comm]
  unfold pole
  rw [h,e]

theorem poles (h:y^2=curve α β x) (hu:v^2=curve α β u) :
    Hit clash (pole α β x y) (pole α β u v):=by
  by_cases hx:x=u
  · subst u
    have he:pole α β x y=pole α β x v:=by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans hu.symm) with e|e
      · rw [e]
      · rw [e,←pole_rev]
    rw [he]
    unfold Hit
    rw [show (pole α β x v).row (fun p=>(pole α β x v).row (clash p))=0 from
        self_table [(x,v),(x,-v)],add_zero]
  unfold Hit
  simp only [pole_row]
  simp [pole,vertical,clash,hx,(Ne.symm hx),sign_order]
  rw [←neg_sub x u,lg_neg (sub_ne_zero.mpr hx)]
  calc
    _ = sign k+sign k+(lg (x-u)+lg (x-u)):=by abel
    _ = _:=by rw [sign_order,zero_add]

variable [CharZero k]
namespace Sec
variable (L:Sec α β)

omit [CharZero k] in
theorem read_pole (x y:k) :
    L.stamp.row (vertical α β x y)=
    L.weight x • (if y=0 then -lg (grad α β x) else 0) +
    (3-L.weight x) • sign k + lg (residue x L.roots):=by
  rw [rows]
  refine root_lower L.roots x _ _ _ ?_
  intro t
  change (if t=x then (if y=0 then -lg (grad α β x) else 0) else lg (t-x))=_
  by_cases h:t=x
  · subst t;simp
  rw [ite_eq_right h,ite_eq_right h,←neg_sub x t,lg_neg (sub_ne_zero.mpr (Ne.symm h))]

private theorem at_contact (hα:α≠0) (hm:β≠0) (hl:α≠β) (hx:x∈L.roots) :
    Hit clash (pole α β x (L.atX x)) L.stamp:=by
  change L.stamp.row (vertical α β x (L.atX x))=
    (pole α β x (L.atX x)).row L.leading+
      (pole α β x (L.atX x)).row (fun p=>L.stamp.row (clash p))
  rw [L.read_pole,pole_row,pole_row,L.sign_read,L.sign_read]
  by_cases hy:L.atX x=0
  · obtain ⟨hw,hr⟩:=L.branch hα hm hl hx hy
    simp [weight,hw,leading,atRoot,hy,hr,twice_sign]
  have hd:-L.atX x≠L.atX x:=by
    intro h
    exact mul_ne_zero (show (2:k)≠0 by norm_num) hy (by rw [two_mul];exact neg_eq_iff_add_eq_zero.mp h)
  simp only [leading,atRoot,ite_eq_right hy,ite_eq_right hd,ite_true,smul_zero,zero_add]
  rw [show -L.atX x-L.atX x= -(2*L.atX x) by ring,
       lg_neg (mul_ne_zero (by norm_num) hy)]
  calc
    _ = sign k+sign k+((3-L.weight x) • sign k+lg (residue x L.roots)):=by rw [sign_order,zero_add]
    _ = _:=by
      rw [add_comm (sign k) (lg (2*L.atX x)),←add_assoc (_-_) (lg (2*L.atX x)) _,sub_add_cancel]
      ac_rfl

theorem pole_hit (hα:α≠0) (hm:β≠0) (hl:α≠β) (h:y^2=curve α β x) :
    Hit clash (pole α β x y) L.stamp:=by
  by_cases hx:x∈L.roots
  · have hg:=L.on_curve.mp hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans hg.symm) with hu|hu
    · rw [hu]
      exact L.at_contact hα hm hl hx
    rw [hu,←pole_rev]
    exact L.at_contact hα hm hl hx
  have h₁:y≠L.atX x:=by intro he;rw [he] at h;exact hx (L.on_curve.mpr h)
  have h₂:-y≠L.atX x:=by
    intro he
    exact hx (L.on_curve.mpr (by rw [←he,neg_sq,h]))
  have hw:L.weight x=0:=List.count_eq_zero.mpr hx
  have he:(y-L.atX x)*(-y-L.atX x)= -residue x L.roots:=by
    have hr:=L.factor x
    rw [raw_hit,ite_eq_left hw] at hr
    rw [hr,←h]
    ring
  change L.stamp.row (vertical α β x y)=
    (pole α β x y).row L.leading+(pole α β x y).row (fun p=>L.stamp.row (clash p))
  rw [L.read_pole,pole_row,pole_row,L.sign_read,L.sign_read]
  simp only [leading,ite_eq_right h₁,ite_eq_right h₂,hw,zero_smul,Nat.sub_zero,zero_add,thrice_sign,sign_order,add_zero]
  rw [←lg_mul (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂),he,lg_neg (residue_ne _ _)]

end Sec
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.poles
#print axioms DotsLift.CrossPrime.Triad.Sec.read_pole
#print axioms DotsLift.CrossPrime.Triad.Sec.pole_hit
