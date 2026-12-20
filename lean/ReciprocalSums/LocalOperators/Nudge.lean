import ReciprocalSums.RayClassGroups.Inertia
import ReciprocalSums.RayClassGroups.Move
import ReciprocalSums.LocalFields.OneCycOnto
import ReciprocalSums.LocalOperators.SignsAll
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-! Even if the auxiliary imaginary quadratic field
ramifies at p, the square of the absolute p²-cyclotomic inertia
element survives on the full quadratic cut. Its action on p²-th
roots distinguishes it from every inertia over a different prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField Ideal IntermediateField
open ReciprocalSums.Selmer Polynomial ReciprocalSums.ResidualRepresentations ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Block
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open scoped Classical Topology Pointwise

variable {p:ℕ} [hp:Fact p.Prime] {v:ZI} {Q:Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) p]

theorem at_one (hv:v^(p^2)=1) : Ideal.Quotient.mk Q v=1 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n:=p^2)
  rw [sub_pow_char_pow,one_pow,←map_pow,hv,map_one,sub_self]

theorem fixed_polynomial (hv:IsPrimitiveRoot v (p^2)) (x:ZI)
    (hx:∀g:(IntermediateField.adjoin ℚ {(v:AA)}).fixingSubgroup,g.val • x=x) :
    ∃P:ℤ[X],P.eval₂ (algebraMap ℤ ZI) v=x:=by
  let L:=IntermediateField.adjoin ℚ {(v:AA)}
  let z:L:=⟨v,mem_adjoin_simple_self _ _⟩
  let _ : NeZero (p^2):=⟨pow_ne_zero 2 hp.out.ne_zero⟩
  have hz:IsPrimitiveRoot (z:L) (p^2):=IsPrimitiveRoot.of_map_of_injective
    (f:=algebraMap L AA) (hv.map_of_injective (FaithfulSMul.algebraMap_injective ZI AA))
      (algebraMap L AA).injective
  have : IsCyclotomicExtension {p^2} ℚ L:=
    (hv.map_of_injective (FaithfulSMul.algebraMap_injective ZI AA)).intermediateField_adjoin_isCyclotomicExtension ℚ
  have : IsIntegralClosure (Algebra.adjoin ℤ {z}) ℤ L:=
    IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow hz
  obtain ⟨y,hy⟩:=fixed_integer (L:=L) x hx
  obtain ⟨t,ht⟩:=(IsIntegralClosure.isIntegral_iff (A:=Algebra.adjoin ℤ {z})).mp
    (show IsIntegral ℤ (y:L) from y.property)
  have hw:(y:L)∈Algebra.adjoin ℤ ({z}:Set L):=by rw [←ht];exact t.property
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hw
  obtain ⟨P,hP⟩:=hw
  refine ⟨P,?_⟩
  apply RingOfIntegers.ext
  change aeval z P=(y:L) at hP
  have h0:=congrArg (algebraMap L AA) hP
  rw [aeval_def,Polynomial.hom_eval₂] at h0
  change algebraMap ZI AA (P.eval₂ (algebraMap ℤ ZI) v)=_
  rw [Polynomial.hom_eval₂]
  rw [←hy]
  rwa [Subsingleton.elim ((algebraMap L AA).comp (algebraMap ℤ L))
    ((algebraMap ZI AA).comp (algebraMap ℤ ZI))] at h0

theorem power_at (ho:p≠2) (hv:IsPrimitiveRoot v (p^2)) (Q:Ideal ZI)
    [Q.IsPrime] [CharP (ZI ⧸ Q) p] : ∃g:GI,InQ Q g ∧ g • v=v^2 := by
  have hn:0<p^2:=pow_pos hp.out.pos _
  have hc:Nat.Coprime 2 (p^2):=
    ((Nat.coprime_primes Nat.prime_two hp.out).mpr (Ne.symm ho)).pow_right _
  have h:=hv.map_of_injective (FaithfulSMul.algebraMap_injective ZI AA)
  obtain ⟨τ,hτ⟩:=IsConjRoot.exists_algEquiv (show IsConjRoot ℚ
      ((algebraMap ZI AA v)^2) (algebraMap ZI AA v) from
    (Polynomial.cyclotomic_eq_minpoly_rat (h.pow_of_coprime _ hc) hn).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat h hn))
  have he:τ • v=v^2:=by
    apply RingOfIntegers.ext
    change τ (algebraMap ZI AA v)=algebraMap ZI AA (v^2)
    rw [map_pow,hτ]
  let L:=IntermediateField.adjoin ℚ {(v:AA)}
  let : CompactSpace L.fixingSubgroup:=
    isCompact_iff_compactSpace.mp ((InfiniteGalois.fixingSubgroup_isClosed L).isCompact)
  have hu (x:ZI) (hx:∀g:L.fixingSubgroup,g.val • x=x) :
      Ideal.Quotient.mk Q (τ • x)=Ideal.Quotient.mk Q x:=by
    obtain ⟨P,rfl⟩:=fixed_polynomial hv x hx
    let f:ZI→+*ZI:=MulSemiringAction.toRingHom GI ZI τ
    change Ideal.Quotient.mk Q (f _)=_
    rw [Polynomial.hom_eval₂,Polynomial.hom_eval₂,Polynomial.hom_eval₂]
    rw [show f v=v^2 from he,map_pow,at_one hv.pow_eq_one,one_pow]
    congr 1
    exact Subsingleton.elim _ _
  obtain ⟨u,hu⟩:=inertia_adjust L.fixingSubgroup Q τ hu
  have hfix:u.val • v=v:=RingOfIntegers.ext
    ((mem_fixingSubgroup_iff L _).mp u.property _ (mem_adjoin_simple_self _ _))
  exact ⟨τ*u.val,hu,by rw [mul_smul,hfix,he]⟩

theorem prime_away {l:ℕ} (hl:l.Prime) (hne:l≠p) {t:GI} (ht:AtInertia l t)
    (hv:IsPrimitiveRoot v (p^2)) : t • v=v := by
  obtain ⟨J,hJ,hc,hh⟩:=ht
  let k:=FractionRing (ZI ⧸ J)
  let f:=algebraMap (ZI ⧸ J) k
  let ρ:=f.comp (Ideal.Quotient.mk J)
  let : CharP k l:=IsFractionRing.charP (ZI ⧸ J) l
  have hn:(p:k)≠0:=mt (CharP.cast_eq_zero_iff k l p).mp
    (mt (Nat.prime_dvd_prime_iff_eq hl hp.out).mp hne)
  have hn':((p^2:ℕ):k)≠0:=by rw [Nat.cast_pow];exact pow_ne_zero 2 hn
  have h0:(t • v)^(p^2)=1:=by
    change (MulSemiringAction.toRingHom GI ZI t v)^(p^2)=1
    rw [←map_pow,hv.pow_eq_one,map_one]
  have hw:(t • v)*v^(p^2-1)=1:=reduce_torsion ρ hn'
    (by rw [mul_pow,h0,←pow_mul,mul_comm (p^2-1),pow_mul,hv.pow_eq_one,one_pow,mul_one]) (by
      rw [map_mul,map_pow,show ρ (t • v)=ρ v from congrArg f (hh v),←pow_succ',
        Nat.sub_add_cancel (pow_pos hp.out.pos _),←map_pow,hv.pow_eq_one,map_one])
  have hx:=congrArg (fun x:ZI=>x*v) hw
  rwa [mul_assoc,←pow_succ,Nat.sub_add_cancel (pow_pos hp.out.pos _),hv.pow_eq_one,
    one_mul,mul_one] at hx

theorem turn_prime (ho:p≠2) (Q:Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) p]
    {χ:Quad ℚ} {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (hρ:Function.Surjective ρ) :
    ∃(v:ZI) (s:Γ (cutField χ)), IsPrimitiveRoot v (p^2) ∧
      InQ Q (ρ s).val ∧ (ρ s).val • v≠v := by
  obtain ⟨v,hv⟩:=integral_unity (pow_pos hp.out.pos 2)
  obtain ⟨g,hi,hg⟩:=power_at ho hv Q
  have hk:g*g∈(cutField χ).fixingSubgroup:=by
    rw [ReciprocalSums.EllipticCurves.Center.cut_fixing]
    change χ (g*g)=1
    rw [map_mul]
    rcases Int.units_eq_one_or (χ g) with h|h <;> rw [h] <;> norm_num
  obtain ⟨s,hs⟩:=hρ ⟨g*g,hk⟩
  refine ⟨v,s,hv,?_,?_⟩
  · rw [hs]; exact atInertia_mul Q hi hi
  rw [hs]
  change (g*g) • v≠v
  rw [mul_smul,hg,show g • v^2=(g • v)^2 from map_pow (MulSemiringAction.toRingHom GI ZI g) v 2,
    hg,←pow_mul]
  have h:2<p:=lt_of_le_of_ne hp.out.two_le (Ne.symm ho)
  intro he
  have :=hv.pow_inj (show 2*2<p^2 by nlinarith) (show 1<p^2 by nlinarith)
    (by rw [pow_one];exact he)
  omega

include hp in
theorem blunt {χ:Quad ℚ} {r:ℕ} {S:Finset ℕ} {F:cutField χ→+*ℚ_[2]}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (hρ:Function.Surjective ρ)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (ho:p≠2) (hn:¬p∣r*∏q∈S,q)
    {c:Γ (cutField χ)→Γ (cutField χ)→ZMod 2}
    (hc:Two (placed (outside ρ r S) F) (binary (cutField χ)) c)
    {x:Γ (cutField χ)} (hx:AtInertia p (ρ x).val) (z:Γ (cutField χ)) :
    c x z=0 ∧ c z x=0:=by
  obtain ⟨Q,hQ,hq,hi⟩:=hx
  have hp2:¬p∣2:=mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho
  have hnr:¬p∣r:=fun h=>hn (dvd_mul_of_dvd_left h _)
  have hn':(2:ZI)*r∉Q:=by
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_mul,map_ofNat,map_natCast]
    exact mul_ne_zero (by simpa using mt (CharP.cast_eq_zero_iff (ZI ⧸ Q) p 2).mp hp2)
      (mt (CharP.cast_eq_zero_iff (ZI ⧸ Q) p r).mp hnr)
  by_cases h:∀q∈S,¬AtInertia q (ρ x).val
  · exact hc.inert x (Or.inl ⟨⟨Q,hQ,hn',hi⟩,h⟩) z
  push Not at h
  obtain ⟨l,hl,hl'⟩:=h
  obtain ⟨v,s,hv,hs,hw⟩:=turn_prime ho Q hρ
  have eq {g:GI} {q:ℕ} (aq:q∈S) (ag:AtInertia q g) : g • v=v :=
    prime_away (p:=p) (hS q aq).1 (fun hq=>hn (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun i=>i) (hq ▸ aq : p∈S)) _)) ag hv
  have cut (y:Γ (cutField χ)) (hy:InQ Q (ρ y).val) (hb:(ρ y).val • v≠v) :
      ∀u,c y u=0 ∧ c u y=0:=hc.inert y
    (Or.inl ⟨⟨Q,hQ,hn',hy⟩,fun _ hk hky=>hb (eq hk hky)⟩)
  have hh:=cut s hs hw
  have hk:=cut (s*x) (by rw [map_mul];exact atInertia_mul Q hs hi)
    (by rw [map_mul,Subgroup.coe_mul,mul_smul,eq hl hl'];exact hw)
  constructor
  · have h':c s x+c (s*x) z=c x z+c s (x*z):=hc.eqn _ _ _
    rwa [(hh _).1,(hk _).1,(hh _).1,add_zero,add_zero,eq_comm] at h'
  have hu:=hc.eqn (z*s⁻¹) s x
  change c (z*s⁻¹) s+c (z*s⁻¹*s) x=c s x+c (z*s⁻¹) (s*x) at hu
  rwa [inv_mul_cancel_right,(hh _).2,(hh _).1,(hk _).2,zero_add,zero_add] at hu

end ReciprocalSums.DescentCohomology.Repair
end
