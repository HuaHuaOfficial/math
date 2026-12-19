import ReciprocalSums.LocalOperators.Cyclo
import ReciprocalSums.Diophantine.ConjugateSites
import ReciprocalSums.LocalFields.OneCyclotomic
import ReciprocalSums.TameSymbols.LocalRing
import ReciprocalSums.Arithmetic.Restriction
import ReciprocalSums.Frobenius.FrobOver
import ReciprocalSums.LocalOperators.Loop
import ReciprocalSums.Frobenius.InertiaAdjust
import ReciprocalSums.RayClassGroups.Move
import Mathlib.FieldTheory.Finite.Basic
import ReciprocalSums.LocalOperators.Nudge
import ReciprocalSums.LocalOperators.OddBound

/-! A single actual prime cut out by a conjugated
embedding into the local algebraic closure controls both the
decomposition action and the cyclotomic winding in every open
subgroup. No class field theory is used to choose a Frobenius. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open IsLocalRing Ideal MulAction ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology NNReal Pointwise

variable {p:ℕ} [hp:Fact p.Prime]

abbrev vertex (p:ℕ) [Fact p.Prime]:Site:=some ⟨p,Fact.out⟩

def atVertex (p:ℕ) [Fact p.Prime] (a:GI):Γ ℚ_[p]→ₜ*GI:=
  twistedRes (vertex p) a

theorem reference (a:GI) :
    ∃e:AA→+*PadicAlgCl p, ∀(g:Γ ℚ_[p]) (x:AA),e (atVertex p a g x)=g (e x):=by
  obtain ⟨i,_,hi⟩:=compatible (placeMap (vertex p))
  let e:=i.comp (a⁻¹).toRingEquiv.toRingHom
  refine ⟨e,fun g x=>?_⟩
  change i (a⁻¹ ((a*resGal (placeMap (vertex p)) g*a⁻¹) x))=g (i (a⁻¹ x))
  rw [←AlgEquiv.mul_apply,←mul_assoc,←mul_assoc,inv_mul_cancel,one_mul,AlgEquiv.mul_apply]
  exact hi _ _

theorem chosen_prime (a:GI) :
    ∃Q:Ideal ZI,Q.IsPrime ∧ CharP (ZI ⧸ Q) p ∧
      ∀g:Γ ℚ_[p],atVertex p a g∈stabilizer GI Q:=by
  obtain ⟨e,he⟩:=reference (p:=p) a
  let v:Valuation (PadicAlgCl p) ℝ≥0:=(PadicAlgCl.valued p).v
  let V:=v.valuationSubring
  let j:=e.comp (algebraMap ZI AA)
  have hj (x:ZI) : v (j x) ≤ 1 := by
    have ht:IsIntegral ℤ (algebraMap ZI AA x):=x.property
    exact (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp
      (IsIntegral.map_of_comp_eq (algebraMap ℤ v.integer) e (Subsingleton.elim _ _) ht)
  let f:ZI→+*V:={
    toFun x:=⟨j x,hj x⟩
    map_zero':=Subtype.ext (map_zero j)
    map_one':=Subtype.ext (map_one j)
    map_add' x y:=Subtype.ext (map_add j _ _)
    map_mul' x y:=Subtype.ext (map_mul j _ _) }
  let ψ:ZI→+*ResidueField V:=(residue V).comp f
  have hψ (x:ZI):ψ x=0 ↔ v (j x)<1:=by
    change residue V (f x)=0 ↔ _
    rw [residue_eq_zero_iff]
    exact Valuation.mem_maximalIdeal_iff (v:=v)
  have hchar:CharP (ResidueField V) p:=by
    apply (CharP.charP_iff_prime_eq_zero (R:=ResidueField V) hp.out).mpr
    rw [←map_natCast ψ]
    apply (hψ _).mpr
    rw [map_natCast]
    have h:v (p:PadicAlgCl p)=1/(p:ℝ≥0):=PadicAlgCl.valuation_p p
    rw [h]
    rw [div_lt_iff₀ (by exact_mod_cast hp.out.pos : (0:ℝ≥0)<p),one_mul]
    exact_mod_cast hp.out.one_lt
  refine ⟨RingHom.ker ψ,RingHom.ker_isPrime _,⟨fun n=>?_⟩,?_⟩
  · rw [←map_natCast (Ideal.Quotient.mk _),Ideal.Quotient.eq_zero_iff_mem,
      RingHom.mem_ker,map_natCast,CharP.cast_eq_zero_iff (ResidueField V) p]
  intro g
  apply mem_stabilizer_iff.mpr
  ext x
  rw [mem_pointwise_smul_iff_inv_smul_mem,←map_inv,RingHom.mem_ker,RingHom.mem_ker,hψ,hψ]
  have hi (z:PadicAlgCl p) : v (g⁻¹ z)=v z:=by
    apply NNReal.coe_injective
    exact (spectralNorm_eq_of_equiv g⁻¹ z).symm
  rw [show j (atVertex p a g⁻¹ • x)=g⁻¹ (j x) from he _ _,hi]

theorem compare_units (a:GI) (g:Γ ℚ_[p]) :
    unitsG ℚ_[p] g=cyc (atVertex p a g):=by
  obtain ⟨e,he⟩:=reference (p:=p) a
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨z,hz⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot AA (2^n)
  have hy:=hz.map_of_injective e.injective
  have h₁:=cyclotomicCharacter.spec 2 (MulSemiringAction.toRingAut GI AA (atVertex p a g))
    z hz.pow_eq_one
  have h₂:=cyclotomicCharacter.spec 2 (MulSemiringAction.toRingAut (Γ ℚ_[p]) (Ω ℚ_[p]) g)
    (e z) hy.pow_eq_one
  change g (e z)=(e z)^(red n (unitsG ℚ_[p] g).val).val at h₂
  change atVertex p a g z=z^(red n (cyc (atVertex p a g)).val).val at h₁
  rw [←he,h₁,map_pow] at h₂
  change red n (unitsG ℚ_[p] g).val=red n (cyc (atVertex p a g)).val
  apply ZMod.val_injective
  exact hy.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h₂.symm

theorem open_angle (ho:p≠2) (U:Subgroup (Γ ℚ_[p])) (ou:IsOpen (U:Set (Γ ℚ_[p])))
    (a:GI) :
    ∃b:U→ℤ_[2],Continuous b ∧ (∀g h,b (g*h)=b g+b h) ∧
      (∃g,b g≠0) ∧ ∀g:U,AtInertia p (atVertex p a g.val)→b g=0:=by
  let d:Γ ℚ_[p]→ℤ_[2]:=fun g=>log4 (unitsG ℚ_[p] g)
  have hd:Continuous d:=ReciprocalSums.CMCharacters.logarithm_cont.comp
    (cyclotomicCharacter.continuous 2 ℚ_[p] (Ω ℚ_[p]))
  have ha (g h:Γ ℚ_[p]):d (g*h)=d g+d h:=by unfold d;rw [map_mul,log4_mul]
  have h1:log4 1=0:=by
    have h:=log4_mul 1 1
    rwa [one_mul,eq_comm,add_eq_left] at h
  refine ⟨fun g=>d g.val,hd.comp continuous_subtype_val,fun g h=>ha _ _,?_,?_⟩
  · obtain ⟨g,hg⟩:=nonzero_angle p (K:=ℚ_[p]) ho
    have :U.FiniteIndex:=ReciprocalSums.DescentCohomology.Repair.finite_open_core ⟨U,ou⟩
    obtain ⟨n,hn,_,hu⟩:=Subgroup.exists_pow_mem_of_index_ne_zero
      (H:=U) Subgroup.index_ne_zero_of_finite g
    have hr (m:ℕ):d (g^m)=(m:ℤ_[2])*d g:=by
      induction m with
      | zero => unfold d; rw [pow_zero,map_one,h1,Nat.cast_zero,zero_mul]
      | succ m ih => rw [pow_succ,ha,ih,Nat.cast_succ,add_mul,one_mul]
    refine ⟨⟨_,hu⟩,?_⟩
    change d (g^n)≠0
    rw [hr]
    exact mul_ne_zero (by exact_mod_cast hn.ne') hg
  intro g hg
  change log4 (unitsG ℚ_[p] g.val)=0
  rw [compare_units a,cyc_trivial (mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho) hg,h1]

end ReciprocalSums.DescentCohomology.Tame
end

/-! At a fixed integral prime the residual action admits
finite cyclic envelopes. This is an absolute statement, not a density
argument and does not prescribe any Frobenius element. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups NumberField ReciprocalSums.EllipticCurves.Tower
open Ideal MulAction Filter IntermediateField
open scoped Classical Topology Pointwise

variable {G:Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  {p:ℕ} [Fact p.Prime]

theorem finite_eyes {k:Type} [Field k] [Algebra (ZMod p) k]
    (τ:G→*Gal(k/ZMod p))
    (hl:∀x:k,Loc (fun g=>τ g x))
    {V:Set G} (hv:IsOpen V) (hw:(τ.ker:Set G)⊆V) :
    ∃T:Finset k,∀g:G,(∀x∈T,τ g x=x) → g ∈ V := by
  let B (x:k):Set G:={g|τ g x≠x}
  have ho:∀x,IsOpen (B x):=by
    intro x
    apply isOpen_iff_mem_nhds.mpr
    intro g hg
    filter_upwards [hl x g] with h hh
    exact fun he=>hg (hh.symm.trans he)
  have hc:Vᶜ⊆⋃x:k,B x:=by
    intro g hg
    by_contra h
    apply hg
    apply hw
    apply AlgEquiv.ext
    intro x
    exact not_not.mp fun hx=>h (Set.mem_iUnion.mpr ⟨x,hx⟩)
  obtain ⟨T,hT⟩:=hv.isClosed_compl.isCompact.elim_finite_subcover B ho hc
  refine ⟨T,fun g h=>Classical.byContradiction fun hg=>?_⟩
  obtain ⟨x,hx,h'⟩:=Set.mem_iUnion₂.mp (hT hg)
  exact h' (h x hx)

theorem finite_rings {k:Type} [Field k] [Algebra (ZMod p) k]
    (ha:∀x:k,IsIntegral (ZMod p) x)
    (τ:G→*Gal(k/ZMod p)) (hl:∀x:k,Loc (fun g=>τ g x)) :
    Rings (τ.ker:Set G) := by
  intro V hv hw
  obtain ⟨T,hT⟩:=finite_eyes τ hl hv hw
  let E:=IntermediateField.adjoin (ZMod p) (T:Set k)
  have :FiniteDimensional (ZMod p) E:=IntermediateField.finiteDimensional_adjoin (fun x _=>ha x)
  have :Finite E:=Module.finite_of_finite (ZMod p)
  let f:G→*Gal(E/ZMod p):=(AlgEquiv.restrictNormalHom E).comp τ
  have hh (g:G) (x:E):((f g x:E):k)=τ g (x:k):=
    AlgEquiv.restrictNormal_commutes (τ g) E x
  have hf:Loc f:=by
    intro g
    have hu:∀ᶠ y in 𝓝 g,∀x:E,τ y (x:k)=τ g (x:k):=
      eventually_all.mpr (fun x=>hl x g)
    filter_upwards [hu] with y hy
    apply AlgEquiv.ext
    intro x
    exact Subtype.ext ((hh y x).trans ((hy x).trans (hh g x).symm))
  refine ⟨f.range,inferInstance,inferInstance,f.rangeRestrict,fun g=>?_,
    f.rangeRestrict_surjective,inferInstance,?_,?_⟩
  · filter_upwards [hf g] with y hy
    exact Subtype.ext hy
  · intro g hg
    apply Subtype.ext
    change f g=1
    exact (congrArg (AlgEquiv.restrictNormalHom E) (show τ g=1 from hg)).trans (map_one _)
  intro g hg
  have he:f g=1:=congrArg Subtype.val (show f.rangeRestrict g=1 from hg)
  apply hT g
  intro x hx
  let t:E:=⟨x,IntermediateField.subset_adjoin _ _ hx⟩
  have e:=hh g t
  rw [he] at e
  exact e.symm

theorem maximal_above (Q:Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) p] : Q.IsMaximal := by
  have hp:(p:ℤ)∈ Q.under ℤ:=by
    rw [Ideal.mem_under,←Ideal.Quotient.eq_zero_iff_mem,map_natCast,map_natCast]
    exact CharP.cast_eq_zero _ p
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R:=ℤ)
  exact (Ideal.IsPrime.isMaximal (inferInstance : (Q.under ℤ).IsPrime))
    (fun h=>by rw [h,Ideal.mem_bot] at hp;exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp)

theorem prime_rings (ε:G→*GI) (hc:Continuous ε) (Q:Ideal ZI)
    [Q.IsPrime] [CharP (ZI ⧸ Q) p] (hs:∀g,ε g∈stabilizer GI Q) :
    Rings {g:G|InQ Q (ε g)} := by
  let _ : Q.IsMaximal:=maximal_above (p:=p) Q
  let _ := Ideal.Quotient.field Q
  let k:=ZI ⧸ Q
  let _ : Algebra (ZMod p) k:=(ZMod.castHom (dvd_refl p) k).toAlgebra
  let P:=Q.under ℤ
  let : Q.LiesOver P:=⟨rfl⟩
  let t (g:G):Gal(k/ZMod p):={
    __:=Ideal.Quotient.stabilizerHom Q P GI ⟨ε g,hs g⟩
    commutes':=by
      intro x
      rw [←ZMod.natCast_zmod_val x,map_natCast]
      exact map_natCast (Ideal.Quotient.stabilizerHom Q P GI ⟨ε g,hs g⟩) x.val }
  have ht (g:G) (x:ZI):t g (Ideal.Quotient.mk Q x)=Ideal.Quotient.mk Q (ε g • x):=rfl
  let τ:G→*Gal(k/ZMod p):={
    toFun:=t
    map_one':=by
      apply AlgEquiv.ext
      intro x
      obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
      rw [ht,map_one,one_smul];rfl
    map_mul':=by
      intro g h
      apply AlgEquiv.ext
      intro x
      obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
      rw [AlgEquiv.mul_apply,ht,ht,ht,map_mul,mul_smul] }
  have e:{g:G|InQ Q (ε g)}=(τ.ker:Set G):=by
    ext g
    constructor
    · intro hg
      apply AlgEquiv.ext
      intro x
      obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
      exact hg a
    · intro hg x
      exact DFunLike.congr_fun (show τ g=1 from hg) (Ideal.Quotient.mk Q x)
  rw [e]
  refine finite_rings (p:=p) ?_ τ ?_
  · intro x
    obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
    exact IsIntegral.map_of_comp_eq (algebraMap ℤ (ZMod p)) (Ideal.Quotient.mk Q)
      (Subsingleton.elim _ _) (Algebra.IsIntegral.isIntegral a)
  intro x g
  obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  let :TopologicalSpace ZI:=⊥
  let :DiscreteTopology ZI:=⟨rfl⟩
  let :ContinuousSMul GI ZI:=integer_continuous
  have hu:Continuous (fun y=>ε y • a):=hc.smul continuous_const
  filter_upwards [(hu.tendsto g).eventually ((isOpen_discrete ({ε g • a}:Set ZI)).eventually_mem
    (Set.mem_singleton _))] with y hy
  exact congrArg (Ideal.Quotient.mk Q) (show ε y • a=ε g • a from hy)

end ReciprocalSums.DescentCohomology.Tame
end

/-! The restrictions outside the prescribed odd primes
are actual boundaries for the same absolute cocycle. No disjointness
assumption on the different conjugates of inertia. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations
open ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Block
open ReciprocalSums.EllipticCurves.Center (cutField)
open scoped Classical Topology Pointwise

theorem off_restriction (p:ℕ) [Fact p.Prime] (ho:p≠2)
    (U:Subgroup (Γ ℚ_[p])) (ou:IsOpen (U:Set (Γ ℚ_[p])))
    {χ:Quad ℚ} {r:ℕ} {S:Finset ℕ} {F:cutField χ→+*ℚ_[2]}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (hρ:Function.Surjective ρ) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hn:¬p∣r*∏q∈S,q) (a:GI)
    (e:U→*Γ (cutField χ)) (he:Continuous e)
    (ha:∀x:U,(ρ (e x)).val=atVertex p a x.val)
    {c:Γ (cutField χ)→Γ (cutField χ)→ZMod 2}
    (hc:Two (placed (ReciprocalSums.ResidualRepresentations.outside ρ r S) F) (binary (cutField χ)) c) :
    SplitOn ⊤ (along e c) := by
  have hcl : IsClosed (U:Set (Γ ℚ_[p])):=U.isClosed_of_isOpen ou
  have : CompactSpace U:=isCompact_iff_compactSpace.mp hcl.isCompact
  obtain ⟨Q,hq,hp,hs⟩:=chosen_prime (p:=p) a
  let ε:U→*GI:=(atVertex p a).toMonoidHom.comp U.subtype
  have hε:Continuous ε:=(atVertex p a).continuous.comp continuous_subtype_val
  let I:Set U:={x|InQ Q (ε x)}
  have hr:Rings I:=prime_rings (p:=p) ε hε Q (fun g=>hs g.val)
  obtain ⟨b,hb,hsum,hne,hb0⟩:=open_angle ho U ou a
  have hi (x:U) (hx:x∈I) : AtInertia p (atVertex p a x.val):=⟨Q,hq,hp,hx⟩
  have hf:Form c:=by
    refine ⟨hc.near,?_,fun g hg=>hc.inert g (Or.inr hg),hc.eqn⟩
    intro x hx y _
    change x∈(⊥:Subgroup _) at hx
    rw [Subgroup.mem_bot.mp hx]
    exact (hc.inert 1 (Or.inr odd_unit) y).1
  refine ring_away hr hb hsum hne (fun g hg=>hb0 g (hi g hg)) (along_form he hf) ?_
  intro x hx y
  exact blunt hρ hS ho hn hc (x:=e x) (by rw [ha];exact hi _ hx) (e y)

end ReciprocalSums.DescentCohomology.Tame
end
