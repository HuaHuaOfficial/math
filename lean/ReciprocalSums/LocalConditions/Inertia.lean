import ReciprocalSums.LocalOperators.Outer
import ReciprocalSums.Frobenius.InertiaCast

/-! A residue class at one chosen prime is lifted using a root of unity
of order prime to the residual characteristic.  Its pointwise invariance
can be certified at *another* prime above the same rational prime.
No simultaneous conjugation of the two rows is needed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.Selmer NumberField MulAction Ideal
open scoped Classical Pointwise
variable {p:ℕ} [hp:Fact p.Prime]
    {Q Q':Ideal ZI} [Q.IsPrime] [Q'.IsPrime] [hQ:CharP (ZI ⧸ Q) p] [hQ':CharP (ZI ⧸ Q') p] {g:GI}

private theorem finite_order {F:Type*} [Field F] [CharP F p] (ρ:ZI→+*F)
    (a:ZI) (ha:ρ a≠0) : ∃n:ℕ,0<n ∧ ¬p∣n ∧ (ρ a)^n=1:=by
  let : Algebra (ZMod p) F := (ZMod.castHom (dvd_refl p) F).toAlgebra
  have hi:IsIntegral (ZMod p) (ρ a) :=
    IsIntegral.map_of_comp_eq (algebraMap ℤ (ZMod p)) ρ (Subsingleton.elim _ _)
      (Algebra.IsIntegral.isIntegral a)
  let D:=IntermediateField.adjoin (ZMod p) ({ρ a}:Set F)
  let : FiniteDimensional (ZMod p) D := IntermediateField.adjoin.finiteDimensional hi
  let : Finite D := Module.finite_of_finite (ZMod p)
  let : Fintype D := Fintype.ofFinite D
  let z:D:=⟨ρ a,IntermediateField.mem_adjoin_simple_self _ _⟩
  have hz:z≠0:=fun h=>ha (congrArg Subtype.val h)
  have hh:1<Fintype.card D:=Fintype.one_lt_card
  have he : Fintype.card D=p^(Module.finrank (ZMod p) D) := by
    rw [Module.card_eq_pow_finrank (K:=ZMod p), ZMod.card]
  have hD:p∣Fintype.card D:=by
    cases e:Module.finrank (ZMod p) D with
    | zero => rw [e,pow_zero] at he;omega
    | succ d => rw [he,e,pow_succ];exact dvd_mul_left _ _
  refine ⟨Fintype.card D-1,by omega,fun hd=>?_,?_⟩
  · have hd':=Nat.dvd_sub hD hd
    rw [Nat.sub_sub_self hh.le] at hd'
    exact hp.out.not_dvd_one hd'
  have H:=congrArg D.subtype (FiniteField.pow_card_sub_one_eq_one z hz)
  rw [map_pow,map_one] at H
  exact H

private theorem unity_fixed {n:ℕ} (hn:0<n) (hpn:¬p∣n) {z:ZI} (hz:IsPrimitiveRoot z n)
    (hg:InQ Q g) : g • z=z:=by
  letI : Q.IsMaximal:=Tame.maximal_above (p:=p) Q
  letI := Ideal.Quotient.field Q
  letI : NeZero n:=⟨hn.ne'⟩
  obtain ⟨i,_,hi⟩:=hz.eq_pow_of_pow_eq_one (show (g • z)^n=1 by
    rw [←i_pow,hz.pow_eq_one,smul_one])
  let ρ:=Ideal.Quotient.mk Q
  have hred:=reduce_primitive ρ (mt (CharP.cast_eq_zero_iff (ZI ⧸ Q) p n).mp hpn) hz
  have e:(ρ z)^i=(ρ z)^1:=by rw [←map_pow,hi,pow_one]; exact hg _
  have hmod:=(hred.isOfFinOrder hn.ne').pow_eq_pow_iff_modEq.mp e
  rw [←hred.eq_orderOf,hz.eq_orderOf] at hmod
  have hh:=(hz.isOfFinOrder hn.ne').pow_eq_pow_iff_modEq.mpr hmod
  rwa [hi,pow_one] at hh

include hp hQ hQ' in
theorem InQ_transfer (hs:g∈stabilizer GI Q') (hg:InQ Q g) : InQ Q' g:=by
  letI : Q'.IsMaximal:=Tame.maximal_above (p:=p) Q'
  letI := Ideal.Quotient.field Q'
  let P:=Q'.under ℤ
  letI : Q'.LiesOver P:=⟨rfl⟩
  let t:=Ideal.Quotient.stabilizerHom Q' P GI ⟨g,hs⟩
  let ρ:=Ideal.Quotient.mk Q'
  intro a
  change t (ρ a)=ρ a
  by_cases h:ρ a=0
  · rw [h,map_zero]
  obtain ⟨n,hn,hpn,he⟩:=finite_order (p:=p) ρ a h
  letI : NeZero n:=⟨hn.ne'⟩
  obtain ⟨z,hz⟩:=integral_unity hn
  have hred:=reduce_primitive ρ (mt (CharP.cast_eq_zero_iff (ZI ⧸ Q') p n).mp hpn) hz
  obtain ⟨i,_,hi⟩:=hred.eq_pow_of_pow_eq_one he
  have ht:t (ρ z)=ρ z:=congrArg ρ (unity_fixed (p:=p) hn hpn hz hg)
  rw [←hi,map_pow,ht]

end ReciprocalSums.DescentCohomology.Weave
end
