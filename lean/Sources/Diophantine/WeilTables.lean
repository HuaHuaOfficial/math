import DotsWeilFunction

/- Red 130 (consolidated before first elaboration). -/
/-! Two-sided incidence calculus for signed leading coefficients.
Writing a chord as (a vertical or a secant) minus its vertical
denominator is valid even if the two endpoints coincide. -/
noncomputable section
set_option autoImplicit false
namespace DotsWeil
variable {X D:Type} [AddCommGroup D]

structure Stamp (X D:Type) [AddCommGroup D] where
  val : X→D
  row : (X→D) →+ D

namespace Stamp

def minus (u v:Stamp X D) : Stamp X D := ⟨u.val-v.val,u.row-v.row⟩

def blank : Stamp X D := ⟨0,0⟩

/-- The signed leading coefficient reciprocity relation. -/
def Hit (s:X→X→D) (u v:Stamp X D) :=
  v.row u.val = u.row v.val + u.row (fun x=>v.row (s x))

variable {s:X→X→D} {u v w:Stamp X D}

theorem hit_zero (s:X→X→D) (u:Stamp X D):Hit s blank u := by
  simp [Hit,blank]

theorem hit_end (s:X→X→D) (u:Stamp X D):Hit s u blank := by
  simp [Hit,blank]
  exact (map_zero u.row).symm

theorem Hit.left (hu:Hit s u w) (hv:Hit s v w) : Hit s (u.minus v) w := by
  unfold Hit at *
  simp only [minus,map_sub,AddMonoidHom.sub_apply,hu,hv]
  abel

theorem Hit.right (hu:Hit s w u) (hv:Hit s w v) : Hit s w (u.minus v) := by
  unfold Hit at *
  have he:(fun x=> (u.row-v.row) (s x)) =
      (fun x=>u.row (s x))-(fun x=>v.row (s x)):=rfl
  change (u.row-v.row) w.val=w.row (u.val-v.val)+w.row (fun x=>(u.row-v.row) (s x))
  rw [he,map_sub,map_sub,AddMonoidHom.sub_apply,hu,hv]
  abel

def table (t:List X) : (X→D) →+ D where
  toFun f := (t.map f).sum
  map_zero' := by induction t <;> simp_all
  map_add' f g := by
    induction t with
    | nil=>simp
    | cons a t ih=>simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih];abel

@[simp] theorem table_apply (t:List X) (f:X→D):table t f=(t.map f).sum:=rfl
@[simp] theorem table_nil (f:X→D):table [] f=0:=rfl
@[simp] theorem table_cons (x:X) (t:List X) (f:X→D):
    table (x::t) f=f x+table t f:=by simp

theorem table_swap (t t':List X) (s:X→X→D) :
    table t (fun x=>table t' (s x))=table t' (fun y=>table t (fun x=>s x y)):=by
  induction t with
  | nil=>
    rw [table_nil]
    change 0=table t' (0:X→D)
    rw [map_zero]
  | cons a t ih=>
    have he:(fun y=>table (a::t) (fun x=>s x y))=
        s a+(fun y=>table t (fun x=>s x y)):=by
      funext y
      exact table_cons a t _
    rw [table_cons,he,map_add,ih]

theorem table_twice (t:List X) (f:X→D) (h:∀x,f x+f x=0) :
    table t f + table t f=0:=by
  rw [←map_add,show f+f=0 by exact funext h,map_zero]

theorem Hit.rev (h:Hit s u v) (hs:∀x y,s x y=s y x) (ht:∀x y,s x y+s x y=0)
    {l l':List X} (hu:u.row=table l) (hv:v.row=table l') : Hit s v u:=by
  unfold Hit at *
  rw [hu,hv] at h ⊢
  rw [h,add_assoc]
  have hw:(fun x=>table l (s x))=(fun x=>table l (fun y=>s y x)):=by
    funext x
    exact congrArg (table l) (funext (hs x))
  rw [hw,←table_swap l l',table_twice _ _ (fun x=>table_twice _ _ (ht x)),add_zero]

end Stamp

open DotsCurve

variable {k:Type} [Field k] {m:k}

def evalAt (z:Points m) : (k×k→D) →+ D :=
  match z with
  | .zero=>0
  | .some x y _=>{ toFun := fun f=>f (x,y),map_zero' := rfl,map_add' := fun _ _=>rfl }

variable [DecidableEq k]

def chordRow (u v:Points m) : (k×k→D) →+ D :=
  evalAt u+evalAt v-evalAt (u+v)

theorem chordRow_apply (u v:Points m) (f:k×k→D) :
    chordRow u v f=edge (fun z:Points m=>evalAt z f) u v:=rfl

def markSign (s:k×k→k×k→D) (p q:Points m) : D :=
  evalAt p (fun t=>evalAt q (s t))

theorem sign_edge (s:k×k→k×k→D) (p u v:Points m) :
    edge (markSign s p) u v=evalAt p (fun t=>chordRow u v (s t)):=by
  cases p with
  | zero=>simp [edge,markSign,evalAt]
  | some _ _ _=>rfl

theorem stamp_recip (s:k×k→k×k→D) (L:Points m→Points m→Stamp (k×k) D)
    (hl:∀p q,(L p q).row=chordRow p q)
    (h:∀p q x y,Stamp.Hit s (L p q) (L x y)) (p q x y:Points m) :
    edge (fun z=>evalAt z (L p q).val) x y=
      edge (fun z=>evalAt z (L x y).val) p q+
      edge (fun z=>edge (markSign s z) x y) p q:=by
  have e:=h p q x y
  unfold Stamp.Hit at e
  rw [hl p q,hl x y] at e
  simp only [sign_edge]
  exact e

end DotsWeil
#print axioms DotsWeil.stamp_recip
#print axioms DotsWeil.Stamp.Hit.rev
#print axioms DotsWeil.Stamp.Hit.left
#print axioms DotsWeil.Stamp.Hit.right

end

/-! Nonzero products over a list of roots. The additive notation is that
of the units, not a choice of a logarithm. -/
noncomputable section
set_option autoImplicit false
namespace DotsWeil
variable {k:Type} [Field k] [DecidableEq k]

def oneOr (x:k) := if x=0 then 1 else x

@[simp] theorem omit_ne (x:k) : oneOr x≠0 := by unfold oneOr;split <;> simp_all
@[simp] theorem omit_zero : oneOr (0:k)=1:=by simp [oneOr]
theorem omit_of_ne {x:k} (hx:x≠0):oneOr x=x:=ite_eq_right hx

def lg (x:k) : UnitsAdd k:=Additive.ofMul (Units.mk0 (oneOr x) (omit_ne x))
@[simp] theorem value_lg (x:k): scalar (lg x)=oneOr x:=rfl
theorem scalar_lg {x:k} (h:x≠0):scalar (lg x)=x:=omit_of_ne h
@[simp] theorem lg_zero : lg (0:k)=0:=scalar_inj (by simp)
@[simp] theorem lg_one : lg (1:k)=0:=scalar_inj (by simp [oneOr])

theorem lg_mul {x y:k} (hx:x≠0) (hy:y≠0) : lg (x*y)=lg x+lg y:=by
  apply scalar_inj
  rw [scalar_add,scalar_lg hx,scalar_lg hy,scalar_lg (mul_ne_zero hx hy)]

def sign (k:Type) [Field k] [DecidableEq k]:UnitsAdd k:=lg (-1)

theorem lg_neg {x:k} (hx:x≠0):lg (-x)=sign k+lg x:=by
  rw [sign,←lg_mul (neg_ne_zero.mpr one_ne_zero) hx,neg_one_mul]

@[simp] theorem sign_order : sign k+sign k=0:=by
  rw [sign,←lg_mul (neg_ne_zero.mpr (one_ne_zero (α:=k))) (neg_ne_zero.mpr (one_ne_zero (α:=k))),neg_mul_neg,one_mul,lg_one]

def clash (x y:k×k) : UnitsAdd k:= if x=y then 0 else sign k

theorem clash_symm (x y:k×k) : clash x y=clash y x:=by simp [clash,eq_comm]
theorem clash_order (x y:k×k) : clash x y + clash x y=0:=by
  unfold clash
  split <;> simp

def residue (t:k) (xs:List k):k := (xs.map fun x=>oneOr (t-x)).prod

@[simp] theorem residue_nil (t:k) : residue t []=1:=rfl
@[simp] theorem residue_cons (t x:k) (xs:List k) :
    residue t (x::xs)=oneOr (t-x)*residue t xs:=by simp [residue]
@[simp] theorem residue_ne (t:k) (xs:List k):residue t xs≠0:=by
  induction xs <;> simp_all

theorem lg_residue (t:k) (xs:List k) :
    ((xs.map fun x=>lg (t-x))).sum=lg (residue t xs):=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    rw [List.map_cons,List.sum_cons,ih,residue_cons,lg_mul (omit_ne _) (residue_ne _ _)]
    congr 1
    apply scalar_inj
    rw [scalar_lg (omit_ne _),value_lg]

theorem sum_equal {D:Type} [AddCommGroup D] (t:k) (a b:D) (xs:List k) :
    (xs.map fun x=>if x=t then a else b).sum =
      xs.count t • a + (xs.length-xs.count t) • b:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons]
    by_cases hx:x=t
    · subst x
      rw [ite_eq_left rfl,List.count_cons_self,Nat.add_sub_add_right,succ_nsmul]
      abel
    · have ht:xs.count t≤xs.length:=List.count_le_length
      rw [ite_eq_right hx,List.count_cons_of_ne hx,show xs.length+1-xs.count t=xs.length-xs.count t+1 by omega,
        succ_nsmul]
      abel

theorem root_lower (xs:List k) (t:k) (f:k→UnitsAdd k) (a b:UnitsAdd k)
    (hf:∀x,f x=(if x=t then a else b)+lg (t-x)) :
    (xs.map f).sum=xs.count t • a+(xs.length-xs.count t) • b+lg (residue t xs):=by
  have h:(xs.map f).sum=(xs.map fun x=>if x=t then a else b).sum+
      (xs.map fun x=>lg (t-x)).sum:=by
    induction xs with
    | nil=>simp
    | cons x xs ih=>
      simp only [List.map_cons,List.sum_cons,ih,hf x]
      abel
  rw [h,sum_equal,lg_residue]

end DotsWeil
#print axioms DotsWeil.lg_residue
#print axioms DotsWeil.sum_equal
#print axioms DotsWeil.root_lower

end

/- Red 131 (consolidated before first elaboration). -/
/-! Normalized products, the ordinary and vertical derivatives,
and the meeting multiplicity of two nonparallel lines. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsWeil
open Polynomial
variable {k:Type} [Field k]

def raw (t:k) (l:List k):k := (l.map fun x=>t-x).prod
def slopeAt (t:k) : List k→k
  | []=>0
  | x::l=>raw t l+(t-x)*slopeAt t l

@[simp] theorem raw_nil (t:k):raw t []=1:=rfl
@[simp] theorem raw_cons (t x:k) (l:List k):
    raw t (x::l)=(t-x)*raw t l:=by simp [raw]

def curve (m t:k) := t*(t-1)*(t-m)
def grad (m t:k) := 3*t^2 - 2*(1+m)*t + m

structure Sec (m:k) where
  tilt : k
  ν : k
  x : k
  y : k
  z : k
  first : x+y+z=1+m+tilt^2
  second : x*y+x*z+y*z=m-2*tilt*ν
  third : x*y*z=ν^2

variable {m:k}
namespace Sec
variable (L:Sec m)
def atX (t:k) := L.tilt*t+L.ν
def roots : List k := [L.x,L.y,L.z]
@[simp] theorem len : L.roots.length=3:=rfl

theorem factor (t:k) :
    raw t L.roots=curve m t-(L.atX t)^2 := by
  simp only [roots,raw_cons,raw_nil,atX,curve]
  linear_combination - t^2 * L.first + t * L.second - L.third

theorem derivative (t:k) :
    slopeAt t L.roots=grad m t - 2*L.tilt*L.atX t := by
  simp only [roots,slopeAt,raw_cons,raw_nil,grad,atX]
  linear_combination -2*t * L.first + L.second

theorem same [Infinite k] {L M:Sec m} (ha:L.tilt=M.tilt) (hb:L.ν=M.ν) :
    L.roots.Perm M.roots:=by
  have h:∀t,raw t L.roots=raw t M.roots:=by
    intro t
    rw [L.factor,M.factor,atX,atX,ha,hb]
  have e:((L.roots:Multiset k).map fun x=>X-C x).prod=
      ((M.roots:Multiset k).map fun x=>X-C x).prod:=by
    apply Polynomial.funext
    intro t
    simpa [roots] using h t
  exact Quotient.exact (by simpa only [roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots e :
    (L.roots:Multiset k)=(M.roots:Multiset k))
end Sec

variable [DecidableEq k]
theorem raw_hit (t:k) (l:List k) :
    raw t l=if l.count t=0 then residue t l else 0:=by
  induction l with
  | nil=>simp
  | cons x l ih=>
    by_cases hx:x=t
    · subst x;simp
    rw [raw_cons,residue_cons,ih,List.count_cons_of_ne hx,omit_of_ne (sub_ne_zero.mpr (Ne.symm hx))]
    split <;> simp

theorem raw_mem (t:k) (l:List k):raw t l=0 ↔ t∈l:=by
  rw [raw_hit]
  by_cases h:t∈l
  · rw [ite_eq_right (mt List.count_eq_zero.mp (not_not.mpr h))]
    simp [h]
  rw [ite_eq_left (List.count_eq_zero.mpr h)]
  simp [h]

theorem slope_hit {t:k} {l:List k} (h:t∈l) :
    slopeAt t l=if l.count t=1 then residue t l else 0:=by
  induction l with
  | nil=>simp at h
  | cons x l ih=>
    by_cases hx:x=t
    · subst x
      simp [slopeAt,raw_hit]
    have ht:t∈l:=(List.mem_cons.mp h).resolve_left (Ne.symm hx)
    rw [slopeAt,ih ht,(raw_mem _ _).mpr ht,zero_add,residue_cons,
        List.count_cons_of_ne hx,omit_of_ne (sub_ne_zero.mpr (Ne.symm hx))]
    split <;> simp

omit [DecidableEq k] in
theorem grad_ne (hm:m≠0) (hl:m≠1) {t:k} (h:curve m t=0) :
    grad m t≠0:=by
  simp only [curve,mul_eq_zero,sub_eq_zero] at h
  rcases h with (h|h)|h <;> subst t
  · simpa [grad] using hm
  · rw [show grad m 1=1-m by unfold grad;ring]
    exact sub_ne_zero.mpr hl.symm
  · rw [show grad m m=m*(m-1) by unfold grad;ring]
    exact mul_ne_zero hm (sub_ne_zero.mpr hl)

namespace Sec
variable (L:Sec m) {t:k}

theorem on_curve :
    t∈L.roots ↔ (L.atX t)^2=curve m t:=by rw [←raw_mem,L.factor,sub_eq_zero,eq_comm]

theorem touch (h:t∈L.roots) :
    grad m t-2*L.tilt*L.atX t =
      if L.roots.count t=1 then residue t L.roots else 0 :=
  (L.derivative t).symm.trans (slope_hit h)

theorem branch (hm:m≠0) (hl:m≠1) (h:t∈L.roots) (hu:L.atX t=0) :
    L.roots.count t=1 ∧ residue t L.roots=grad m t:=by
  have he:=L.touch h
  have hz:=L.on_curve.mp h
  rw [hu,mul_zero,sub_zero] at he
  rw [hu,zero_pow (by decide)] at hz
  split at he
  · exact ⟨by assumption,he.symm⟩
  · exact False.elim (grad_ne hm hl hz.symm he)

end Sec
end DotsWeil
#print axioms DotsWeil.Sec.factor
#print axioms DotsWeil.Sec.same
#print axioms DotsWeil.Sec.touch
#print axioms DotsWeil.Sec.branch
