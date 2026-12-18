import DotsCrossKSymbol
import DotsCrossKSign
import DotsWeilPoints

/-! The genuine field-change law and separation for three roots. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace DotsLift.CrossPrime.Triad
open DotsWeil (UnitsAdd lg sign lg_neg sign_order clash clash_symm clash_order
  oneOr omit_ne omit_zero omit_of_ne value_lg scalar_lg lg_zero lg_one lg_mul
  residue residue_nil residue_cons residue_ne lg_residue sum_equal root_lower
  raw raw_cons raw_nil raw_hit raw_mem slope_hit slopeAt edge Symbols
  Stamp scalar scalar_add scalar_neg scalar_zero scalar_one scalar_ne scalar_inj)
open DotsWeil.Stamp 
open DotsWeil (sign_ne unitPush lg_push residue_push dyadic_even lift_two lift_kill)
open WeierstrassCurve G5.CTSk
variable {k L:Type} [Field k] [Field L] [DecidableEq k] [DecidableEq L]
    {α β:k} {A B:L} (f:k →+* L)

theorem sec_push {C:Sec α β} {W:Sec A B} (hs:W.tilt=f C.tilt) (hb:W.ν=f C.ν)
    (hr:W.roots=C.roots.map f) (x y:k) :
    unitPush f (C.leading (x,y))=W.leading (f x,f y):=by
  have hw:W.atX (f x)=f (C.atX x):=by rw [Sec.atX,hs,hb,Sec.atX,map_add,map_mul]
  by_cases he:y=C.atX x
  · simp only [Sec.leading,Sec.atRoot,hw,he,ite_true,hr]
    by_cases hx:C.atX x=0
    · simp [hx]
    rw [ite_eq_right hx,ite_eq_right ((map_ne_zero_iff f f.injective).mpr hx),
      map_sub,lg_push,lg_push,residue_push,map_mul,map_ofNat]
  have hn:f y≠f (C.atX x):=fun e=>he (f.injective e)
  simp only [Sec.leading,hw,ite_eq_right he,ite_eq_right hn,lg_push,map_sub]

theorem vert_push (h:f α=A) (h₂:f β=B) (x y u v:k) :
    unitPush f (vertical α β x y (u,v))=vertical A B (f x) (f y) (f u,f v):=by
  simp only [vertical,f.injective.eq_iff,map_eq_zero_iff f f.injective]
  split
  · split
    · rw [map_neg,lg_push]
      simp [grad,h,h₂,map_ofNat]
    · exact map_zero _
  · rw [lg_push,map_sub]

theorem value_push (h:f α=A) (h₂:f β=B) (p q z:Points α β) :
    unitPush f (value p q z)=value (onPoints f (model_map f h h₂) p) (onPoints f (model_map f h h₂) q) (onPoints f (model_map f h h₂) z):=by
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
        by_cases he:x=u ∧ y=(E α β).negY u v
        · have he':f x=f u ∧ f y=(E A B).negY (f u) (f v):=by
            rw [he.1,he.2,neg_y,neg_y,map_neg]
            exact ⟨rfl,rfl⟩
          rw [dite_eq_left he,dite_eq_left he']
          exact vert_push f h h₂ _ _ _ _
        have he':¬(f x=f u ∧ f y=(E A B).negY (f u) (f v)):=by
          rintro ⟨ha,hb⟩
          rw [neg_y,←map_neg] at hb
          exact he ⟨f.injective ha,by rw [neg_y];exact f.injective hb⟩
        let e:=(E α β).slope x u y v
        let e':=(E A B).slope (f x) (f u) (f y) (f v)
        have hs:e'=f e:=by unfold e e';rw [←model_map f h h₂,Affine.map_slope]
        have hx:(E A B).addX (f x) (f u) e'=f ((E α β).addX x u e):=by
          rw [hs,←model_map f h h₂,Affine.map_addX]
        have hy:(E A B).addY (f x) (f u) (f y) e'=f ((E α β).addY x u y e):=by
          rw [hs,←model_map f h h₂,Affine.map_addY]
        let V:=secant hp hq he
        let W:=secant ((nonsingular f _ _ (model_map f h h₂)).mpr hp)
          ((nonsingular f _ _ (model_map f h h₂)).mpr hq) he'
        have hl:W.ν=f V.ν:=by
          change f y-e'*f x=f (y-e*x)
          rw [hs,map_sub,map_mul]
        have hr:W.roots=V.roots.map f:=by
          change [f x,f u,(E A B).addX (f x) (f u) e']=[f x,f u,f ((E α β).addX x u e)]
          rw [hx]
        rw [dite_eq_right he,dite_eq_right he']
        change unitPush f (V.leading (a,b)-vertical α β ((E α β).addX x u e)
            ((E α β).addY x u y e) (a,b))=
          W.leading (f a,f b)-vertical A B ((E A B).addX (f x) (f u) e')
            ((E A B).addY (f x) (f u) (f y) e') (f a,f b)
        rw [map_sub,sec_push f (C:=V) (W:=W) hs hl hr,hx,hy,vert_push f h h₂]

theorem natural [CharZero k] [CharZero L] [IsAlgClosed k] [IsAlgClosed L]
    (h:f α=A) (h₂:f β=B) (hα:α≠0) (hm:β≠0) (hl:α≠β) (ha:A≠0) (ht:B≠0) (hu:A≠B) :
    Symbols.Moves (data hα hm hl) (data ha ht hu) (pointHom f (model_map f h h₂)) (unitPush f):=
  value_push f h h₂

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.value_push
#print axioms DotsLift.CrossPrime.Triad.natural

end

/- Red 138 (consolidated before first elaboration). -/
/-! Exact first layer and separation on the full dyadic tower, not only on
a basis or on points already in the field of definition. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace DotsLift.CrossPrime.Triad
open DotsWeil (UnitsAdd lg sign lg_neg sign_order clash clash_symm clash_order
  oneOr omit_ne omit_zero omit_of_ne value_lg scalar_lg lg_zero lg_one lg_mul
  residue residue_nil residue_cons residue_ne lg_residue sum_equal root_lower
  raw raw_cons raw_nil raw_hit raw_mem slope_hit slopeAt edge Symbols
  Stamp scalar scalar_add scalar_neg scalar_zero scalar_one scalar_ne scalar_inj)
open DotsWeil.Stamp 
open DotsWeil (sign_ne unitPush lg_push residue_push dyadic_even lift_two lift_kill)
open WeierstrassCurve

variable {k:Type} [Field k] [DecidableEq k] [CharZero k] {α β:k}

private lemma two_line {x u v:k} (hx:(E α β).Nonsingular x 0) (hu:(E α β).Nonsingular u v)
    (h:u≠x) :
    value (.some x 0 hx) (.some x 0 hx) (.some u v hu)=lg (u-x):=by
  rw [value,chord]
  rw [dite_eq_left (show x=x ∧ 0=(E α β).negY x 0 from ⟨rfl,by rw [neg_y,neg_zero]⟩)]
  change vertical α β x 0 (u,v)=_
  exact ite_eq_right h

variable [IsAlgClosed k] (hα:α≠0) (hm:β≠0) (hl:α≠β)

theorem sign_two {p q:Points α β} (hp:(2:ℕ) • p=0) (hq:(2:ℕ) • q=0)
    (ep:p≠0) (eq:q≠0) (hd:p≠q) :
    (data hα hm hl).pair 2 p q=sign k:=by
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

theorem sign_iff {p q:Points α β} (hp:(2:ℕ) • p=0) (hq:(2:ℕ) • q=0) :
    (data hα hm hl).pair 2 p q=sign k ↔ p≠0 ∧ q≠0 ∧ p≠q:=by
  refine ⟨fun h=>⟨?_,?_,?_⟩,fun ⟨a,b,c⟩=>sign_two hα hm hl hp hq a b c⟩
  · rintro rfl;exact sign_ne (k:=k) (h.symm.trans (by rw [Symbols.swapped];simp))
  · rintro rfl;exact sign_ne (k:=k) (h.symm.trans (Symbols.at_null _ _ _))
  · rintro rfl;exact sign_ne (k:=k) (h.symm.trans (Symbols.alternating _ _ _))

private lemma twice {p:Points α β} (hp:(2:ℕ) • p=0) (ep:p≠0) :
    ∃q:Points α β,(2:ℕ) • q=0 ∧ (data hα hm hl).pair 2 p q≠0:=by
  have h₀:(2:ℕ) • T₀ hα hm hl=0:=by rw [two_smul,t0_double]
  have h₁:(2:ℕ) • Ta hα hm hl=0:=by rw [two_smul,t1_double]
  by_cases he:p=T₀ hα hm hl
  · have hne:p≠Ta hα hm hl:=by
      rw [he]
      exact fun h=>hα (congrArg ab h.symm)
    refine ⟨_,h₁,?_⟩
    rw [sign_two hα hm hl hp h₁ ep (Affine.Point.some_ne_zero _) hne]
    exact sign_ne
  refine ⟨_,h₀,?_⟩
  rw [sign_two hα hm hl hp h₀ ep (Affine.Point.some_ne_zero _) he]
  exact sign_ne

theorem separates (a:ℕ) {p:Points α β} (hp:((2:ℕ)^(a+1)) • p=0) (ep:p≠0) :
    ∃q:Points α β,((2:ℕ)^(a+1)) • q=0 ∧ (data hα hm hl).pair (2^(a+1)) p q≠0:=by
  induction a generalizing p with
  | zero=>
    simp only [zero_add,pow_one] at hp ⊢
    exact twice hα hm hl hp ep
  | succ a ih=>
    rw [pow_succ 2 (a+1)] at hp ⊢
    by_cases he:((2:ℕ)^(a+1)) • p=0
    · obtain ⟨q,hq,hne⟩:=ih he ep

      obtain ⟨r,hr⟩:=halve hα hm hl q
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
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.sign_two
#print axioms DotsLift.CrossPrime.Triad.sign_iff
#print axioms DotsLift.CrossPrime.Triad.separates
