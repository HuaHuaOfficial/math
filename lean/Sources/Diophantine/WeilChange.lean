import DotsWeilRotate
import DotsPulseGenerator
import AstraOneRealLevel
import AstraCoboundary

/- Red 172 / DotsWeilAbelian: static source joined before first elaboration. -/
/-! At a moving odd prime r, all local two-group quotients of prescribed
exponent are abelian as soon as r is one modulo that exponent. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace DotsWeil.Moving
open AstraSelmer G5.AstraFrob DotsCurve DotsCurve.Good DotsCurve.Tower DotsCT.Tame
open IntermediateField Ideal MulAction Filter
open scoped Classical Topology Pointwise NNReal
variable {r:ℕ} [hr:Fact r.Prime]

open G5.AstraOnePlace

theorem fixed_unity {a:ℕ} (ho:¬r∣2) (hm:r≡1 [MOD 2^a])
    (f:Γ ℚ_[r]) (z:Ω ℚ_[r]) (hz:z^(2^a)=1) : f z=z:=by
  obtain ⟨Q,hQ,hc,hf⟩:=chosen_prime (p:=r) 1
  let K:=FractionRing (ZI ⧸ Q)
  let ι:=algebraMap (ZI ⧸ Q) K
  letI : CharP K r:=IsFractionRing.charP (ZI ⧸ Q) r
  let ρ:=ι.comp (Ideal.Quotient.mk Q)
  have hker {x:ZI} : ρ x=0 ↔ x∈Q:=by
    rw [RingHom.comp_apply,map_eq_zero_iff ι (IsFractionRing.injective _ _),
      Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨v,hv⟩:=integral_unity (by positivity : 0<2^a)
  have hn:¬r∣2^a:=mt hr.out.dvd_of_dvd_pow ho
  have hw:=AstraSelmer.reduce_primitive ρ (mt (CharP.cast_eq_zero_iff K r _).mp hn) hv
  have hfix:(ρ v)^r=ρ v:=(pow_eq_pow_of_modEq hm hw.pow_eq_one).trans (pow_one _)
  obtain ⟨u,hu⟩:=AstraSelmer.fixed_of_frobenius hfix
  have ha:ρ v=(u.val:K):=by
    rw [←hu,←map_natCast (ZMod.castHom (dvd_refl r) K) u.val,ZMod.natCast_zmod_val]
  let g:=atVertex r 1 f
  have hg:g • (v-(u.val:ZI))∈Q:=by
    have h0:v-(u.val:ZI)∈Q:=hker.mp (by rw [map_sub,map_natCast,ha,sub_self])
    have h1:g • (v-(u.val:ZI))∈g • Q:=by
      rw [mem_pointwise_smul_iff_inv_smul_mem,inv_smul_smul]
      exact h0
    rwa [mem_stabilizer_iff.mp (show g∈stabilizer GI Q from hf f)] at h1
  rw [smul_sub,i_nat,←hker,map_sub,map_natCast,←ha,sub_eq_zero] at hg
  have hg1:(g • v)^(2^a)=1:=by rw [←i_pow,hv.pow_eq_one,show g • (1:ZI)=1 from i_nat _ 1]
  obtain ⟨i,_,hi⟩:=hv.eq_pow_of_pow_eq_one hg1
  have hh:(ρ v)^i=(ρ v)^1:=by rw [←map_pow,hi,hg,pow_one]
  have hd:=(hw.isOfFinOrder (by positivity : 2^a≠0)).pow_eq_pow_iff_modEq.mp hh
  rw [←hw.eq_orderOf] at hd
  have hv':g • v=v:=hi.symm.trans ((pow_eq_pow_of_modEq hd hv.pow_eq_one).trans (pow_one _))
  obtain ⟨E,hE⟩:=reference (p:=r) 1
  let j:=E.comp (algebraMap ZI AA)
  have hj:Function.Injective j:=E.injective.comp (FaithfulSMul.algebraMap_injective ZI AA)
  have hhold:f (j v)=j v:=by
    rw [RingHom.comp_apply,←hE]
    exact congrArg j hv'
  obtain ⟨l,_,ht⟩:=(hv.map_of_injective hj).eq_pow_of_pow_eq_one hz
  rw [←ht,map_pow,hhold]

theorem local_commuting {a:ℕ} (ho:r≠2) (hm:r≡1 [MOD 2^a])
    {Q:Type} [Group Q] [Finite Q] (q:Γ ℚ_[r]→*Q)
    (hq:Loc q) (he:∀x:Q,x^(2^a:ℕ)=1) (g h:Γ ℚ_[r]) :
    Commute (q g) (q h):=by
  have hp:IsPGroup 2 Q:=fun x=>⟨a,he x⟩
  obtain ⟨f,t,d,_,gen,rel,hF⟩:=local_generators r ho q hq hp a
  obtain ⟨z,hz⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot (Ω ℚ_[r]) (2^a)
  have h₁:z^d=z^1:=by
    rw [←(hF z hz.pow_eq_one).1,pow_one]
    exact fixed_unity (mt (Nat.prime_dvd_prime_iff_eq hr.out Nat.prime_two).mp ho)
      hm f z hz.pow_eq_one
  have hd:=(hz.isOfFinOrder (by positivity : 2^a≠0)).pow_eq_pow_iff_modEq.mp h₁
  rw [←hz.eq_orderOf] at hd
  rw [pow_eq_pow_of_modEq hd (he (q t)),pow_one] at rel
  have hft:Commute (q f) (q t):=rel
  obtain ⟨i,j,hi⟩:=gen g
  obtain ⟨k,l,hk⟩:=gen h
  rw [hi,hk]
  exact ((Commute.pow_pow_self _ i k).mul_right (hft.symm.pow_pow i l)).mul_left
    ((hft.pow_pow j k).mul_right (Commute.pow_pow_self _ j l))

end DotsWeil.Moving
#print axioms DotsWeil.Moving.fixed_unity
#print axioms DotsWeil.Moving.local_commuting
end

/- Red 173 / DotsWeilAffine: static source joined before first elaboration. -/
/-! Commutation of affine, not merely linear, Galois images is what
allows the argument to treat all clock slots at a single price. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace DotsWeil.Moving
open AstraSelmer G5.AstraFrob DotsCurve DotsCurve.Good DotsCurve.Tower DotsCT.Tame
open IntermediateField Ideal MulAction Filter
open scoped Classical Topology Pointwise NNReal
variable {r:ℕ} [hr:Fact r.Prime]

open DotsCT.OddBound Finset

variable {V:Type} [AddCommGroup V] [Finite V] {a e:ℕ}

theorem affine_commuting (ho:r≠2) (hm:r≡1 [MOD 2^(a+e)])
    {R:Γ ℚ_[r]→*AddMonoid.End V} {z:Γ ℚ_[r]→V} (hz:Law R z)
    (hc:Loc z) (ht:∀x:V,Loc (fun g=>R g x)) (he:∀x:V,(2:ℕ)^e • x=0)
    (ha:∀(g:Γ ℚ_[r]) (x:V),R (g^(2^a:ℕ)) x=x) (g h:Γ ℚ_[r]) :
    z (g*h)=z (h*g) ∧ R (g*h)=R (h*g):=by
  have hpow:∀x:(affine hz).range,x^(2^(a+e):ℕ)=1:=by
    rintro ⟨u,f,rfl⟩
    let t:=f^(2^a:ℕ)
    have rt (i:ℕ) (x:V):R (t^i) x=x:=fixed_iter R t (ha f x) i
    have hw:z (t^(2^e:ℕ))=0:=by
      rw [hz.iterate,tube]
      simp only [rt,sum_const,card_range,he]
    apply Subtype.ext
    change affine hz f ^ (2^(a+e):ℕ)=1
    rw [←map_pow,pow_add (2:ℕ) a e,pow_mul]
    apply Equiv.ext
    intro x
    change z (t^(2^e:ℕ))+R (t^(2^e:ℕ)) x=x
    rw [hw,zero_add,rt]
  apply affine_cut hz
  rw [map_mul,map_mul]
  exact (local_commuting ho hm _ (affine_near hz hc ht) hpow g h).eq

theorem point_commuting (ho:r≠2) (hmod:r≡1 [MOD 2^(e+e)])
    {m:ℚ_[r]} (hm:m≠0) (hl:m≠1) (g h:Γ ℚ_[r])
    (x:Geom m) (hx:(2:ℕ)^e • x=0) :
    act m g (act m h x)=act m h (act m g x):=by
  letI:=finite_vectors hm hl e
  let z:Γ ℚ_[r]→Vect m e:=fun _=>0
  have hz:Law (vectors m e) z:=by intro g h;simp [z]
  have he (x:Vect m e) : (2:ℕ)^e • x=0:=Subtype.ext x.property
  have ha (g:Γ ℚ_[r]) (x:Vect m e) : vectors m e (g^(2^e:ℕ)) x=x:=
    plain_pow (vectors_mod_two hm hl) g (he x)
  have hR:=(affine_commuting ho hmod hz (fun _=>Eventually.of_forall fun _=>rfl)
    vectors_near he ha g h).2
  rw [←act_mul,←act_mul]
  exact congrArg Subtype.val (DFunLike.congr_fun hR (⟨x,hx⟩:Vect m e))

end DotsWeil.Moving
#print axioms DotsWeil.Moving.affine_commuting
#print axioms DotsWeil.Moving.point_commuting
end

/- Red 174 / DotsWeilChange: static source joined before first elaboration. -/
/-! The signed displacement is minus twice an automorphism. The operator
T=(g²−1)/2 is an actual geometric endomorphism of the point group,
independent of the chosen halves. It lowers the torsion exponent. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace DotsWeil.Moving
open AstraSelmer G5.AstraFrob DotsCurve DotsCurve.Good DotsCurve.Tower DotsCT.Tame
open IntermediateField Ideal MulAction Filter
open scoped Classical Topology Pointwise NNReal
variable {r:ℕ} [hr:Fact r.Prime]

open DotsCT.OddBound
variable {K:Type} [Field K] [CharZero K] {m:K} (hm:m≠0) (hl:m≠1)
    (g:Γ K)

private def liftPoint (x:Geom m):Geom m:=(geometric_half hm hl x).choose

private theorem liftPoint_spec (x:Geom m) : (2:ℕ) • liftPoint hm hl x=x:=
  (two_smul _ _).trans (geometric_half hm hl x).choose_spec

include hm hl in
private theorem half_diff {x y:Geom m} (h:(2:ℕ) • x=(2:ℕ) • y) :
    act m g x-x=act m g y-y:=by
  have hs:=geom_fixed_of_two hm hl (x-y)
    ((two_smul ℕ _).symm.trans (by rw [smul_sub,h,sub_self])) g
  rw [act_sub] at hs
  apply sub_eq_zero.mp
  rw [show act m g x-x-(act m g y-y)=(act m g x-act m g y)-(x-y) by abel,hs,sub_self]

def changePoint: Geom m→+Geom m:=AddMonoidHom.mk'
  (fun x=>act m (g*g) (liftPoint hm hl x)-liftPoint hm hl x) (fun x y=>by
    refine Eq.trans (half_diff hm hl (g*g) (y:=liftPoint hm hl x+liftPoint hm hl y)
      (by rw [smul_add,liftPoint_spec,liftPoint_spec,liftPoint_spec])) ?_
    rw [act_add]
    abel)

theorem change_apply {x y:Geom m} (h:(2:ℕ) • y=x) :
    changePoint hm hl g x=act m (g*g) y-y:=
  half_diff hm hl (g*g) ((liftPoint_spec hm hl x).trans h.symm)

theorem change_twice (x:Geom m) :
    (2:ℕ) • changePoint hm hl g x=act m (g*g) x-x:=by
  rw [←map_nsmul]
  exact change_apply hm hl g rfl

theorem change_first (x:Geom m) (h:(2:ℕ) • x=0) :changePoint hm hl g x=0:=by
  obtain ⟨y,hy⟩:=geometric_half hm hl x
  have hy':(2:ℕ) • y=x:=(two_smul _ _).trans hy
  have h₁:(2:ℕ) • (act m g y-y)=0:=by
    change (2:ℕ) • (actHom m g y-y)=0
    rw [smul_sub,←map_nsmul,hy']
    exact sub_eq_zero.mpr (geom_fixed_of_two hm hl x ((two_smul ℕ _).symm.trans h) g)
  have h₂:=geom_fixed_of_two hm hl (act m g y-y) ((two_smul ℕ _).symm.trans h₁) g
  rw [act_sub] at h₂
  rw [change_apply hm hl g hy',act_mul]
  rw [two_smul] at h₁
  calc
    _=(act m g (act m g y)-act m g y)+(act m g y-y):=by abel
    _=0:=by rw [h₂,h₁]

theorem change_lower {e:ℕ} {x:Geom m} (h:(2:ℕ)^(e+1) • x=0) :
    (2:ℕ)^e • changePoint hm hl g x=0:=by
  rw [←map_nsmul]
  apply change_first
  rwa [←mul_smul,←pow_succ']

theorem change_commute {m:ℚ_[r]} (hm:m≠0) (hl:m≠1) {e:ℕ}
    (ho:r≠2) (hmod:r≡1 [MOD 2^((e+1)+(e+1))]) (g f:Γ ℚ_[r])
    {x:Geom m} (h:(2:ℕ)^e • x=0) :
    changePoint hm hl g (act m f x)=act m f (changePoint hm hl g x):=by
  obtain ⟨y,hy⟩:=geometric_half hm hl x
  have hy':(2:ℕ) • y=x:=(two_smul _ _).trans hy
  have hk:(2:ℕ)^(e+1) • y=0:=by rw [pow_succ,mul_smul,hy',h]
  have ht:(2:ℕ) • act m f y=act m f x:=(map_nsmul (actHom m f) 2 y).symm.trans
    (congrArg (actHom m f) hy')
  rw [change_apply hm hl g ht,change_apply hm hl g hy',act_sub,
    point_commuting ho hmod hm hl (g*g) f y hk]

end DotsWeil.Moving
#print axioms DotsWeil.Moving.change_apply
#print axioms DotsWeil.Moving.change_twice
#print axioms DotsWeil.Moving.change_first
#print axioms DotsWeil.Moving.change_lower
#print axioms DotsWeil.Moving.change_commute
end
