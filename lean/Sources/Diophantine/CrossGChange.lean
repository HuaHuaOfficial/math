import DotsCrossGClock
import DotsWeilChange

/-! Half-displacements at odd primes on the actual two-root module. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Moving
open AstraSelmer (Γ Ω ι emb_zero)
open G5.CTSk (actHom act act_add act_mul)
open DotsCT.OddBound (Law plain_pow)
open DotsWeil.Moving (affine_commuting)
open OddBound Filter
open scoped Classical Topology
variable {r:ℕ} [hr:Fact r.Prime] {e:ℕ}

private theorem act_sub {K:Type} [Field K] {α β:K} (g:Γ K) (x y:Geom α β) :
    act (stable α β) g (x-y)=act (stable α β) g x-act (stable α β) g y :=
  map_sub (actHom (stable α β) g) x y

private theorem half_geom {K:Type} [Field K] [CharZero K] {α β:K}
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (x:Geom α β) : ∃y:Geom α β,y+y=x :=
  halve (emb_zero hα) (emb_zero hm) ((ι K).injective.ne hl) x

theorem point_commuting (ho:r≠2) (hmod:r≡1 [MOD 2^(e+e)])
    {α β:ℚ_[r]} (hα:α≠0) (hm:β≠0) (hl:α≠β) (g h:Γ ℚ_[r])
    (x:Geom α β) (hx:(2:ℕ)^e • x=0) :
    act (stable α β) g (act (stable α β) h x)=act (stable α β) h (act (stable α β) g x):=by
  let :=finite_vectors hα hm hl e
  let z:Γ ℚ_[r]→Vect α β e:=fun _=>0
  have hz:Law (vectors α β e) z:=by intro g h;simp [z]
  have he (x:Vect α β e) : (2:ℕ)^e • x=0:=Subtype.ext x.property
  have ha (g:Γ ℚ_[r]) (x:Vect α β e) : vectors α β e (g^(2^e:ℕ)) x=x:=
    plain_pow (vectors_mod_two hα hm hl) g (he x)
  have hR:=(affine_commuting ho hmod hz (fun _=>Eventually.of_forall fun _=>rfl)
    vectors_near he ha g h).2
  rw [←act_mul,←act_mul]
  exact congrArg Subtype.val (DFunLike.congr_fun hR (⟨x,hx⟩:Vect α β e))

section
variable {K:Type} [Field K] [CharZero K] {α β:K} (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (g:Γ K)

private def liftPoint (x:Geom α β):Geom α β:=(half_geom hα hm hl x).choose

private theorem liftPoint_spec (x:Geom α β) : (2:ℕ) • liftPoint hα hm hl x=x:=
  (two_smul _ _).trans (half_geom hα hm hl x).choose_spec

include hα hm hl in
private theorem half_diff {x y:Geom α β} (h:(2:ℕ) • x=(2:ℕ) • y) :
    act (stable α β) g x-x=act (stable α β) g y-y:=by
  have hs:=geom_fixed_of_two hα hm hl (x-y)
    ((two_smul ℕ _).symm.trans (by rw [nsmul_sub,h,sub_self])) g
  rw [act_sub] at hs
  apply sub_eq_zero.mp
  rw [show act (stable α β) g x-x-(act (stable α β) g y-y)=(act (stable α β) g x-act (stable α β) g y)-(x-y) by abel,hs,sub_self]

def changePoint: Geom α β→+Geom α β:=AddMonoidHom.mk'
  (fun x=>act (stable α β) (g*g) (liftPoint hα hm hl x)-liftPoint hα hm hl x) (fun x y=>by
    refine Eq.trans (half_diff hα hm hl (g*g) (y:=liftPoint hα hm hl x+liftPoint hα hm hl y)
      (by rw [nsmul_add,liftPoint_spec,liftPoint_spec,liftPoint_spec])) ?_
    rw [act_add]
    abel)

theorem change_apply {x y:Geom α β} (h:(2:ℕ) • y=x) :
    changePoint hα hm hl g x=act (stable α β) (g*g) y-y:=
  half_diff hα hm hl (g*g) ((liftPoint_spec hα hm hl x).trans h.symm)

theorem change_twice (x:Geom α β) :
    (2:ℕ) • changePoint hα hm hl g x=act (stable α β) (g*g) x-x:=by
  rw [←map_nsmul]
  exact change_apply hα hm hl g rfl

theorem change_first (x:Geom α β) (h:(2:ℕ) • x=0) :changePoint hα hm hl g x=0:=by
  obtain ⟨y,hy⟩:=half_geom hα hm hl x
  have hy':(2:ℕ) • y=x:=(two_smul _ _).trans hy
  have h₁:(2:ℕ) • (act (stable α β) g y-y)=0:=by
    change (2:ℕ) • (actHom (stable α β) g y-y)=0
    rw [nsmul_sub,←map_nsmul,hy']
    exact sub_eq_zero.mpr (geom_fixed_of_two hα hm hl x ((two_smul ℕ _).symm.trans h) g)
  have h₂:=geom_fixed_of_two hα hm hl (act (stable α β) g y-y) ((two_smul ℕ _).symm.trans h₁) g
  rw [act_sub] at h₂
  rw [change_apply hα hm hl g hy',act_mul]
  rw [two_smul] at h₁
  calc
    _=(act (stable α β) g (act (stable α β) g y)-act (stable α β) g y)+(act (stable α β) g y-y):=by abel
    _=0:=by rw [h₂,h₁]

theorem change_lower {e:ℕ} {x:Geom α β} (h:(2:ℕ)^(e+1) • x=0) :
    (2:ℕ)^e • changePoint hα hm hl g x=0:=by
  rw [←map_nsmul]
  apply change_first
  rwa [←mul_smul,←pow_succ']

theorem change_commute {α β:ℚ_[r]} (hα:α≠0) (hm:β≠0) (hl:α≠β) {e:ℕ}
    (ho:r≠2) (hmod:r≡1 [MOD 2^((e+1)+(e+1))]) (g f:Γ ℚ_[r])
    {x:Geom α β} (h:(2:ℕ)^e • x=0) :
    changePoint hα hm hl g (act (stable α β) f x)=act (stable α β) f (changePoint hα hm hl g x):=by
  obtain ⟨y,hy⟩:=half_geom hα hm hl x
  have hy':(2:ℕ) • y=x:=(two_smul _ _).trans hy
  have hk:(2:ℕ)^(e+1) • y=0:=by rw [pow_succ,mul_smul,hy',h]
  have ht:(2:ℕ) • act (stable α β) f y=act (stable α β) f x:=(map_nsmul (actHom (stable α β) f) 2 y).symm.trans
    (congrArg (actHom (stable α β) f) hy')
  rw [change_apply hα hm hl g ht,change_apply hα hm hl g hy',act_sub,
    point_commuting ho hmod hα hm hl (g*g) f y hk]

end

section
variable {K:Type} [Field K] [CharZero K] {α β:K} (hα:α≠0) (hm:β≠0) (hl:α≠β) (g:Γ K)

def unwind : ℕ→Geom α β→+Geom α β
  | 0=>0
  | i+1=>AddMonoidHom.id _ - (unwind i).comp (changePoint hα hm hl g)

theorem unwind_left {x:Geom α β} (h:(2:ℕ)^e • x=0):
    unwind hα hm hl g e (x+changePoint hα hm hl g x)=x:=by
  induction e generalizing x with
  | zero=>
    rw [pow_zero,one_smul] at h
    rw [h,map_zero,add_zero,map_zero]
  | succ i ih=>
    rw [unwind,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,AddMonoidHom.comp_apply,
      map_add (changePoint hα hm hl g),ih (change_lower hα hm hl g h),add_sub_cancel_right]

theorem unwind_twice {x:Geom α β} (h:(2:ℕ)^e • x=0) :
    unwind hα hm hl g e (act (stable α β) (g*g) x+x)=(2:ℕ) • x:=by
  have he:act (stable α β) (g*g) x+x=(2:ℕ) • (x+changePoint hα hm hl g x):=by
    rw [nsmul_add,change_twice,two_smul];abel
  rw [he,map_nsmul,unwind_left hα hm hl g h]

section
variable {α β:ℚ_[r]} (hα:α≠0) (hm:β≠0) (hl:α≠β) (g:Γ ℚ_[r])
    (ho:r≠2) (hmod:r≡1 [MOD 2^((e+1)+(e+1))])

include ho hmod in
theorem unwind_commute (f:Γ ℚ_[r]) {x:Geom α β} (hx:(2:ℕ)^e • x=0):
    unwind hα hm hl g e (act (stable α β) f x)=act (stable α β) f (unwind hα hm hl g e x):=by
  induction e generalizing x with
  | zero=>rw [unwind,AddMonoidHom.zero_apply,AddMonoidHom.zero_apply,show act (stable α β) f 0=0 from rfl]
  | succ i ih=>
    have hmod':r≡1 [MOD 2^((i+1)+(i+1))]:=Nat.ModEq.of_dvd
      (pow_dvd_pow 2 (by omega)) hmod
    rw [unwind,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,AddMonoidHom.comp_apply,
      AddMonoidHom.sub_apply,AddMonoidHom.id_apply,AddMonoidHom.comp_apply,
      change_commute hα hm hl ho hmod g f hx,
      ih hmod' (change_lower hα hm hl g hx),act_sub]

end
end

#print axioms point_commuting
#print axioms change_twice
#print axioms change_lower
#print axioms change_commute
#print axioms unwind_twice
#print axioms unwind_commute
end DotsLift.CrossPrime.Triad.Moving
end
