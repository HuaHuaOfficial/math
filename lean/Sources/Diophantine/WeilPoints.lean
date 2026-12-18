import DotsWeilModel
import DotsWeilCup

/- Red 137 (consolidated before first elaboration). -/
/-! Pulling the actual normalized chords through an arbitrary field
embedding. Everything, including the normalization at a double root,
uses the same affine coordinates on both sides. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace DotsWeil
open DotsCurve Stamp WeierstrassCurve AstraSelmer
variable {k L:Type} [Field k] [Field L] [DecidableEq k] [DecidableEq L]
    {m:k} {t:L} (f:k →+* L)

def unitPush : UnitsAdd k →+ UnitsAdd L where
  toFun x:=Additive.ofMul (Units.map f.toMonoidHom x.toMul)
  map_zero':=by apply scalar_inj;exact map_one f
  map_add' x y:=by apply scalar_inj;exact map_mul f (scalar x) (scalar y)

omit [DecidableEq k] [DecidableEq L] in
@[simp] theorem scalar_push (x:UnitsAdd k) : scalar (unitPush f x)=f (scalar x):=rfl

theorem oneOr_push (x:k) : f (oneOr x)=oneOr (f x):=by
  by_cases hx:x=0
  · simp [hx]
  rw [omit_of_ne hx,omit_of_ne ((map_ne_zero_iff f f.injective).mpr hx)]

theorem lg_push (x:k) : unitPush f (lg x)=lg (f x):=by
  apply scalar_inj
  rw [scalar_push,value_lg,value_lg,oneOr_push]

theorem residue_push (x:k) (r:List k) :
    f (residue x r)=residue (f x) (r.map f):=by
  induction r with
  | nil=>simp
  | cons y r ih=>
    rw [residue_cons,List.map_cons,residue_cons,map_mul,ih,oneOr_push,map_sub]

theorem sec_push {C:Sec m} {B:Sec t} (hs:B.tilt=f C.tilt) (hb:B.ν=f C.ν)
    (hr:B.roots=C.roots.map f) (x y:k) :
    unitPush f (C.leading (x,y))=B.leading (f x,f y):=by
  have hw:B.atX (f x)=f (C.atX x):=by rw [Sec.atX,hs,hb,Sec.atX,map_add,map_mul]
  by_cases he:y=C.atX x
  · simp only [Sec.leading,Sec.atRoot,hw,he,ite_true,hr]
    by_cases hx:C.atX x=0
    · simp [hx]
    rw [ite_eq_right hx,ite_eq_right ((map_ne_zero_iff f f.injective).mpr hx),
      map_sub,lg_push,lg_push,residue_push,map_mul,map_ofNat]
  have hn:f y≠f (C.atX x):=fun e=>he (f.injective e)
  simp only [Sec.leading,hw,ite_eq_right he,ite_eq_right hn,lg_push,map_sub]

theorem vert_push (h:f m=t) (x y u v:k) :
    unitPush f (vertical m x y (u,v))=vertical t (f x) (f y) (f u,f v):=by
  simp only [vertical,f.injective.eq_iff,map_eq_zero_iff f f.injective]
  split
  · split
    · rw [map_neg,lg_push]
      simp [grad,h,map_ofNat]
    · exact map_zero _
  · rw [lg_push,map_sub]

theorem value_push (h:f m=t) (p q z:Points m) :
    unitPush f (value p q z)=value (onPoints f h p) (onPoints f h q) (onPoints f h z):=by
  cases p with
  | zero=>simp [value,chord,blank,onPoints]
  | some x y hp=>
    cases q with
    | zero=>simp [value,chord,blank,onPoints]
    | some u v hq=>
      cases z with
      | zero=>exact map_zero (unitPush f)
      | some a b hz=>
        simp only [value,onPoints_some,chord]
        by_cases he:x=u ∧ y=(E m).negY u v
        · have he':f x=f u ∧ f y=(E t).negY (f u) (f v):=by
            rw [he.1,he.2,neg_y,neg_y,map_neg]
            exact ⟨rfl,rfl⟩
          rw [dite_eq_left he,dite_eq_left he']
          exact vert_push f h _ _ _ _
        have he':¬(f x=f u ∧ f y=(E t).negY (f u) (f v)):=by
          rintro ⟨ha,hb⟩
          rw [neg_y,←map_neg] at hb
          exact he ⟨f.injective ha,by rw [neg_y];exact f.injective hb⟩
        let e:=(E m).slope x u y v
        let e':=(E t).slope (f x) (f u) (f y) (f v)
        have hs:e'=f e:=by unfold e e';rw [←model_map f h,Affine.map_slope]
        have hx:(E t).addX (f x) (f u) e'=f ((E m).addX x u e):=by
          rw [hs,←model_map f h,Affine.map_addX]
        have hy:(E t).addY (f x) (f u) (f y) e'=f ((E m).addY x u y e):=by
          rw [hs,←model_map f h,Affine.map_addY]
        let V:=secant hp hq he
        let W:=secant ((nonsingular_map f h _ _).mpr hp)
          ((nonsingular_map f h _ _).mpr hq) he'
        have hl:W.ν=f V.ν:=by
          change f y-e'*f x=f (y-e*x)
          rw [hs,map_sub,map_mul]
        have hr:W.roots=V.roots.map f:=by
          change [f x,f u,(E t).addX (f x) (f u) e']=[f x,f u,f ((E m).addX x u e)]
          rw [hx]
        rw [dite_eq_right he,dite_eq_right he']
        change unitPush f (V.leading (a,b)-vertical m ((E m).addX x u e)
            ((E m).addY x u y e) (a,b))=
          W.leading (f a,f b)-vertical t ((E t).addX (f x) (f u) e')
            ((E t).addY (f x) (f u) (f y) e') (f a,f b)
        rw [map_sub,sec_push f (C:=V) (B:=W) hs hl hr,hx,hy,vert_push f h]

theorem natural [CharZero k] [CharZero L] [IsAlgClosed k] [IsAlgClosed L]
    (h:f m=t) (hm:m≠0) (hl:m≠1) (ht:t≠0) (hu:t≠1) :
    Symbols.Moves (data hm hl) (data ht hu) (pointHom f h) (unitPush f):=
  value_push f h

end DotsWeil
#print axioms DotsWeil.value_push
#print axioms DotsWeil.natural

end

/- Red 138 (consolidated before first elaboration). -/
/-! Exact first layer and separation on the full dyadic tower, not only on
a basis or on points already in the field of definition. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace DotsWeil
open DotsCurve WeierstrassCurve AstraSelmer

lemma dyadic_even (a:ℕ) : Even ((2:ℕ)^(a+1)) :=
  ⟨2^a,by rw [pow_succ,mul_two]⟩

lemma lift_kill {A:Type*} [AddCommGroup A] {n:ℕ} {p:A} (hp:n • p=0) :
    (n*2) • p=0 := by rw [mul_comm,mul_smul,hp,smul_zero]

lemma lift_two {A:Type*} [AddCommGroup A] {p:A} (hp:(2:ℕ) • p=0) (a:ℕ) :
    ((2:ℕ)^(a+1)) • p=0 := by rw [pow_succ,mul_smul,hp,smul_zero]

theorem Symbols.to_two {A D:Type*} [AddCommGroup A] [AddCommGroup D]
    (C:Symbols A D) {p:A} (hp:(2:ℕ) • p=0) (a:ℕ) (q:A) :
    C.pair (2^(a+1)) p q=C.pair 2 p (((2:ℕ)^a) • q) := by
  induction a generalizing q with
  | zero=>simp
  | succ a ih=>
    rw [pow_succ 2 (a+1),C.swapped,C.lower (dyadic_even a) (lift_two hp a) q,
      C.swapped (2^(a+1)) (q+q) p,neg_neg,ih,pow_succ,mul_smul,two_smul]

variable {k:Type} [Field k] [DecidableEq k] [CharZero k] {m:k}

theorem sign_ne : sign k≠0 := by
  intro he
  have e:=congrArg scalar he
  rw [sign,scalar_lg (neg_ne_zero.mpr one_ne_zero),scalar_zero] at e
  norm_num at e

private lemma two_line {x u v:k} (hx:(E m).Nonsingular x 0) (hu:(E m).Nonsingular u v)
    (h:u≠x) :
    value (.some x 0 hx) (.some x 0 hx) (.some u v hu)=lg (u-x):=by
  rw [value,chord]
  rw [dite_eq_left (show x=x ∧ 0=(E m).negY x 0 from ⟨rfl,by rw [neg_y,neg_zero]⟩)]
  change vertical m x 0 (u,v)=_
  exact ite_eq_right h

variable [IsAlgClosed k] (hm:m≠0) (hl:m≠1)

theorem sign_two {p q:Points m} (hp:(2:ℕ) • p=0) (hq:(2:ℕ) • q=0)
    (ep:p≠0) (eq:q≠0) (hd:p≠q) :
    (data hm hl).pair 2 p q=sign k:=by
  rw [two_smul] at hp hq
  rw [Symbols.base_two]
  cases p with
  | zero=>exact (ep rfl).elim
  | some x y hx=>
    cases q with
    | zero=>exact (eq rfl).elim
    | some u v hu=>
      have hy:=nonsingular_y_zero hx hp
      have hv:=nonsingular_y_zero hu hq
      subst y;subst v
      have he:x≠u:=by rintro rfl;exact hd rfl
      change value (.some x 0 hx) (.some x 0 hx) (.some u 0 hu)-
        value (.some u 0 hu) (.some u 0 hu) (.some x 0 hx)=_
      rw [two_line hx hu he.symm,two_line hu hx he,←neg_sub x u,lg_neg (sub_ne_zero.mpr he),
        add_sub_cancel_right]

theorem sign_iff {p q:Points m} (hp:(2:ℕ) • p=0) (hq:(2:ℕ) • q=0) :
    (data hm hl).pair 2 p q=sign k ↔ p≠0 ∧ q≠0 ∧ p≠q:=by
  refine ⟨fun h=>⟨?_,?_,?_⟩,fun ⟨a,b,c⟩=>sign_two hm hl hp hq a b c⟩
  · rintro rfl;exact sign_ne (k:=k) (h.symm.trans (by rw [Symbols.swapped];simp))
  · rintro rfl;exact sign_ne (k:=k) (h.symm.trans (Symbols.at_null _ _ _))
  · rintro rfl;exact sign_ne (k:=k) (h.symm.trans (Symbols.alternating _ _ _))

private lemma twice {p:Points m} (hp:(2:ℕ) • p=0) (ep:p≠0) :
    ∃q:Points m,(2:ℕ) • q=0 ∧ (data hm hl).pair 2 p q≠0:=by
  have h₀:(2:ℕ) • T₀ hm hl=0:=by rw [two_smul,t0_double]
  have h₁:(2:ℕ) • T₁ hm hl=0:=by rw [two_smul,t1_double]
  by_cases he:p=T₀ hm hl
  · have hne:p≠T₁ hm hl:=by
      rw [he]
      exact fun h=>zero_ne_one (α:=k) (congrArg ab h)
    refine ⟨_,h₁,?_⟩
    rw [sign_two hm hl hp h₁ ep (Affine.Point.some_ne_zero _) hne]
    exact sign_ne
  refine ⟨_,h₀,?_⟩
  rw [sign_two hm hl hp h₀ ep (Affine.Point.some_ne_zero _) he]
  exact sign_ne

theorem separates (a:ℕ) {p:Points m} (hp:((2:ℕ)^(a+1)) • p=0) (ep:p≠0) :
    ∃q:Points m,((2:ℕ)^(a+1)) • q=0 ∧ (data hm hl).pair (2^(a+1)) p q≠0:=by
  induction a generalizing p with
  | zero=>
    simp only [zero_add,pow_one] at hp ⊢
    exact twice hm hl hp ep
  | succ a ih=>
    rw [pow_succ 2 (a+1)] at hp ⊢
    by_cases he:((2:ℕ)^(a+1)) • p=0
    · obtain ⟨q,hq,hne⟩:=ih he ep
      have sq (x:k):IsSquare x:=by
        obtain ⟨u,hu⟩:=IsAlgClosed.exists_pow_nat_eq x (show 0<2 by decide)
        exact (isSquare_iff_exists_sq _).mpr ⟨u,hu.symm⟩
      obtain ⟨r,hr⟩:=half_of_pair hm hl q (sq _) (sq _)
      refine ⟨r,by rw [mul_smul,two_smul,hr,hq],?_⟩
      rw [Symbols.swapped,Symbols.lower _ (dyadic_even a) he,hr,
        Symbols.swapped _ _ q p,neg_neg]
      exact hne
    have hne:p+p≠0:=by
      intro h
      exact he (lift_two (by rwa [two_smul]) a)
    rw [mul_smul,two_smul] at hp
    obtain ⟨q,hq,h⟩:=ih hp hne
    exact ⟨q,lift_kill hq,by rw [Symbols.lower _ (dyadic_even a) hq];exact h⟩
end DotsWeil
#print axioms DotsWeil.Symbols.to_two
#print axioms DotsWeil.sign_two
#print axioms DotsWeil.sign_iff
#print axioms DotsWeil.separates
