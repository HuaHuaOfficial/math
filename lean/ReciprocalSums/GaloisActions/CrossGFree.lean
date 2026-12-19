import ReciprocalSums.GaloisActions.CrossGChange

/-! A price independent of the moving address height. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Moving
open ReciprocalSums.Selmer (Γ Ω)
open ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.DescentCohomology.OddBound (Law)
open ReciprocalSums.WeilPairing.Moving (affine_commuting)
open ReciprocalSums.EllipticCurves.Tower (Loc)
open ReciprocalSums.WeilPairing.FixedOdd (Hand Wave)
open OddBound Triad.FixedOdd Filter
open scoped Classical Topology
variable {r e j:ℕ} [hr:Fact r.Prime] {α β:ℚ_[r]}
variable {V:Type} [CommRing V]
variable {R:Γ ℚ_[r]→*AddMonoid.End (V→+Vect α β e)}
  {z:Γ ℚ_[r]→(V→+Vect α β e)}

def twist_back (hα:α≠0) (hm:β≠0) (hl:α≠β) (g:Γ ℚ_[r]) (e:ℕ) : Vect α β e→+Vect α β e where
  toFun x:=⟨unwind hα hm hl g e x.val,by
    change (2:ℕ)^e • unwind hα hm hl g e x.val=0
    rw [←map_nsmul,show (2:ℕ)^e • x.val=0 from x.property,map_zero]⟩
  map_zero':=Subtype.ext (map_zero (unwind hα hm hl g e))
  map_add' x y:=Subtype.ext (map_add (unwind hα hm hl g e) x.val y.val)

theorem twist_back_price (hα:α≠0) (hm:β≠0) (hl:α≠β) (g:Γ ℚ_[r]) (x:Vect α β e) :
    twist_back hα hm hl g e (vectors α β e (g*g) x+x)=(2:ℕ) • x:=
  Subtype.ext (unwind_twice hα hm hl g (e:=e) (x:=x.val) x.property)

theorem twist_back_equivariant (hα:α≠0) (hm:β≠0) (hl:α≠β) (g:Γ ℚ_[r])
    (ho:r≠2) (hmod:r≡1 [MOD 2^((e+1)+(e+1))]) (f:Γ ℚ_[r]) (x:Vect α β e) :
    twist_back hα hm hl g e (vectors α β e f x)=vectors α β e f (twist_back hα hm hl g e x):=
  Subtype.ext (unwind_commute hα hm hl g ho hmod f (x:=x.val) x.property)

theorem row_exponent (x:V→+Vect α β e) : (2:ℕ)^e • x=0:=by
  apply AddMonoidHom.ext
  intro v
  rw [AddMonoidHom.nsmul_apply,AddMonoidHom.zero_apply]
  exact Subtype.ext (x v).property

section
variable [Finite (V→+Vect α β e)]

theorem scalar_price (hα:α≠0) (hm:β≠0) (hl:α≠β) (ho:r≠2)
    (hmod:r≡1 [MOD 2^(2*e+j+2)]) (hz:Law R z) (hc:Loc z)
    (hR:∀v,Loc (fun g=>R g v)) (ha:∀g v,R (g^(2^j:ℕ)) v=v)
    (hF:∀f,∃u:V,∀v x,R f v x=vectors α β e f (v (u*x)))
    (g:Γ ℚ_[r]) (hg:∀v x,R (g*g) v x= -vectors α β e (g*g) (v x)) :
    ∃u:V→+Vect α β e,∀f,R f u-u=(2:ℕ) • z f:=by
  have hq:r≡1 [MOD 2^((e+1)+(e+1))]:=Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega)) hmod
  have hq':r≡1 [MOD 2^(j+e)]:=Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega)) hmod
  let A:=twist_back hα hm hl g e
  refine ⟨-(A.comp (z (g*g))),fun f=>?_⟩
  obtain ⟨u,hu⟩:=hF f
  have he:=(affine_commuting ho hq' hz hc hR row_exponent ha (g*g) f).1
  rw [hz (g*g) f,hz f (g*g)] at he
  apply AddMonoidHom.ext
  intro x
  have hh:=DFunLike.congr_fun he x
  rw [AddMonoidHom.add_apply,AddMonoidHom.add_apply,hg,hu] at hh
  have aux:z (g*g) x-vectors α β e f (z (g*g) (u*x))=
      vectors α β e (g*g) (z f x)+z f x:=by
    calc
      _=vectors α β e (g*g) (z f x)+(z (g*g) x+ -vectors α β e (g*g) (z f x))-
        vectors α β e f (z (g*g) (u*x)):=by abel
      _=_:=by rw [hh];abel
  have hw:=congrArg (twist_back hα hm hl g e) aux
  rw [map_sub,twist_back_price,twist_back_equivariant hα hm hl g ho hq] at hw
  rw [AddMonoidHom.sub_apply,hu,AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,
    AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,map_neg,neg_sub_neg,
    AddMonoidHom.nsmul_apply]
  exact hw

end
variable [Algebra ℤ_[2] V] {I:Type} [AddCommGroup I] {a:I→V} {s:Γ ℚ_[r]→I}

theorem effective_period (hα:α≠0) (hm:β≠0) (hl:α≠β) (ha:Wave e a) (hs:Hand s)
    (hb:∀g,(2:V)^e∣a ((2:ℕ)^j • s g)-1)
    (g:Γ ℚ_[r]) (v:Tangent V α β e) :
    rotary α β ha hs (g^(2^(e+j):ℕ)) v=v:=by
  have hx:(2:V)^e∣a (s (g^(2^(e+j):ℕ)))-1:=by
    rw [pow_add,pow_mul]
    have he:=hb (g^(2^e:ℕ))
    have h₀ (u:Γ ℚ_[r]) (n:ℕ) : s (u^n)=n • s u:=by
      induction n with
      | zero=>rw [pow_zero,hs.origin,zero_smul]
      | succ n ih=>rw [pow_succ,hs.add,ih,succ_nsmul]
    rw [h₀ (g^(2^e:ℕ))]
    exact he
  apply AddMonoidHom.ext
  intro x
  have ht:v (a (s (g^(2^(e+j):ℕ)))*x)=v x:=by
    apply ReciprocalSums.CrossPrime.Triad.FixedOdd.residue v
    simpa only [sub_mul,one_mul] using dvd_mul_of_dvd_left hx x
  rw [rotary_at,ht,pow_add,mul_comm ((2:ℕ)^e),pow_mul]
  exact square_vector hα hm hl _ _ _ (stop _)

theorem free_price {J:Type} [Fintype J]
    (b:Module.Basis J ℤ_[2] V) (hα:α≠0) (hm:β≠0) (hl:α≠β) (ho:r≠2)
    (hmod:r≡1 [MOD 2^(3*e+j+2)]) (ha:Wave e a) (hs:Hand s)
    (hb:∀g,(2:V)^e∣a ((2:ℕ)^j • s g)-1)
    (hz:Law (rotary α β ha hs) z) (hc:Loc z)
    (g:Γ ℚ_[r]) (hg:(2:V)^e∣a (s (g*g))-(-1)) :
    ∃u:Tangent V α β e,∀f,rotary α β ha hs f u-u=(2:ℕ) • z f:=by
  letI:=finite_tangent b hα hm hl e
  have hmod':r≡1 [MOD 2^(2*e+(e+j)+2)]:=by
    rwa [show 2*e+(e+j)+2=3*e+j+2 by omega]
  refine scalar_price hα hm hl ho hmod' hz hc (rotary_near hα hm hl ha hs)
    (effective_period hα hm hl ha hs hb) (fun f=>⟨a (s f),fun _ _=>rfl⟩) g ?_
  intro v x
  have hv:v (a (s (g*g))*x)=v ((-1:V)*x):=ReciprocalSums.CrossPrime.Triad.FixedOdd.residue v (by rw [←sub_mul];exact dvd_mul_of_dvd_left hg x)
  rw [rotary_at,hv,neg_one_mul,map_neg,map_neg]

end ReciprocalSums.CrossPrime.Triad.Moving
end
