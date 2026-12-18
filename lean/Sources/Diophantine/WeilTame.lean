import DotsWeilSilent
import Mathlib.FieldTheory.Finite.Extension

/- Red 183 / DotsWeilResidue: static source joined before first elaboration. -/
/-! A prescribed arithmetic Frobenius, rather than an unspecified
topological generator, spans every finite residual observation. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace DotsWeil.FixedOdd
open DotsCT.Tame AstraSelmer
open G5.AstraFrob AstraRay NumberField DotsCurve.Tower
open Ideal MulAction Filter IntermediateField
open scoped Classical Topology Pointwise

variable {G:Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  {p:ℕ} [Fact p.Prime]
variable {W:Type} [Group W]

theorem finite_frob {k:Type} [Field k] [Algebra (ZMod p) k]
    (ha:∀x:k,IsIntegral (ZMod p) x)
    (τ:G→*Gal(k/ZMod p)) (hl:∀x:k,Loc (fun g=>τ g x))
    (F:G) (hf:∀x:k,τ F x=x^p)
    (q:G→*W) (hq:Loc q) (g:G) :
    ∃(t:G)(i:ℕ), t∈τ.ker ∧ q g=q t*q F^i:=by
  let V:Set G:={x|∃t:G,t∈τ.ker ∧ q x=q t}
  have hv:IsOpen V:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro g ⟨t,ht,he⟩
    filter_upwards [hq g] with y hy
    exact ⟨t,ht,hy.trans he⟩
  have hw:(τ.ker:Set G)⊆V:=fun x hx=>⟨x,hx,rfl⟩
  obtain ⟨T,hT⟩:=finite_eyes τ hl hv hw
  let E:=IntermediateField.adjoin (ZMod p) (T:Set k)
  have :FiniteDimensional (ZMod p) E:=IntermediateField.finiteDimensional_adjoin (fun x _=>ha x)
  have :Finite E:=Module.finite_of_finite (ZMod p)
  let f:G→*Gal(E/ZMod p):=(AlgEquiv.restrictNormalHom E).comp τ
  have hh (g:G) (x:E):((f g x:E):k)=τ g (x:k):=
    AlgEquiv.restrictNormal_commutes (τ g) E x
  obtain ⟨i,hi⟩:=FiniteField.exists_forall_apply_eq_pow (ZMod p) p E (f g)
  have he:(f (F^i))=f g:=by
    rw [map_pow]
    apply AlgEquiv.ext
    intro x
    rw [hi,Nat.card_eq_fintype_card,ZMod.card]
    clear hi
    induction i with
    | zero=>simp
    | succ i ih=>
      rw [pow_succ' (f F) i,AlgEquiv.mul_apply,ih,pow_succ,pow_mul]
      apply Subtype.ext
      rw [hh,hf]
      rfl
  have hz:f (g*(F^i)⁻¹)=1:=by rw [map_mul,map_inv,he,mul_inv_cancel]
  have hc:g*(F^i)⁻¹∈V:=by
    apply hT
    intro x hx
    let y:E:=⟨x,IntermediateField.subset_adjoin (ZMod p) (T:Set k) hx⟩
    change τ (g*(F^i)⁻¹) (y:k)=(y:k)
    rw [←hh,hz];rfl
  obtain ⟨t,ht,he⟩:=hc
  rw [map_mul,map_inv,map_pow,mul_inv_eq_iff_eq_mul] at he
  exact ⟨t,i,ht,he⟩

theorem prime_frob (ε:G→*GI) (hc:Continuous ε) (Q:Ideal ZI)
    [Q.IsPrime] [CharP (ZI ⧸ Q) p] (hs:∀g,ε g∈stabilizer GI Q)
    (f:G) (hf:∀x:ZI,Ideal.Quotient.mk Q (ε f • x)=Ideal.Quotient.mk Q x ^p)
    (q:G→*W) (hq:Loc q) (g:G) :
    ∃(t:G)(i:ℕ), InQ Q (ε t) ∧ q g=q t*q f^i:=by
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
  have hF:∀x:k,τ f x=x^p:=by
    intro x
    obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
    exact hf a
  have hA:∀x:k,IsIntegral (ZMod p) x:=by
    intro x
    obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
    exact IsIntegral.map_of_comp_eq (algebraMap ℤ (ZMod p)) (Ideal.Quotient.mk Q)
      (Subsingleton.elim _ _) (Algebra.IsIntegral.isIntegral a)
  have hL:∀x:k,Loc (fun g=>τ g x):=by
    intro x g
    obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
    let :TopologicalSpace ZI:=⊥
    let :DiscreteTopology ZI:=⟨rfl⟩
    let :ContinuousSMul GI ZI:=integer_continuous
    have hu:Continuous (fun y=>ε y • a):=hc.smul continuous_const
    filter_upwards [(hu.tendsto g).eventually ((isOpen_discrete ({ε g • a}:Set ZI)).eventually_mem
      (Set.mem_singleton _))] with y hy
    exact congrArg (Ideal.Quotient.mk Q) (show ε y • a=ε g • a from hy)
  obtain ⟨u,i,hu,h⟩:=finite_frob hA τ hL f hF q hq g
  exact ⟨u,i,fun x=>DFunLike.congr_fun (show τ u=1 from hu) (Ideal.Quotient.mk Q x),h⟩

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.finite_frob
#print axioms DotsWeil.FixedOdd.prime_frob
end

/- Red 184 / DotsWeilRetag: static source joined before first elaboration. -/
/-! Retain inertia and a prescribed Frobenius in every two-group quotient.
A sufficiently high auxiliary root detects the unramified exponents.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace DotsWeil.FixedOdd
open scoped Classical
variable {G Q C:Type} [Group G] [Group Q] [Group C]
variable {p a n d:ℕ}

theorem high_order {x:C} (h₁:x^(2^n:ℕ)=1) (h₂:x^(2^a:ℕ)≠1) {i:ℕ}
    (hi:x^i=1) : 2^a ∣ i :=by
  have hd:=orderOf_dvd_of_pow_eq_one h₁
  obtain ⟨k,_,hk⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp hd
  have ha:a≤k:=by
    by_contra! h
    exact h₂ (orderOf_dvd_iff_pow_eq_one.mp (by rw [hk];exact pow_dvd_pow 2 h.le))
  exact dvd_trans (pow_dvd_pow 2 ha) (by rw [←hk];exact orderOf_dvd_of_pow_eq_one hi)

theorem rise_power {X Y:Q} (h:X*Y=Y^d*X) (j:ℕ) :
    X^j*Y=Y^(d^j)*X^j:=by
  have step (k:ℕ) : X*Y^k=Y^(d*k)*X:=by
    induction k with
    | zero=>simp
    | succ k hk=>rw [pow_succ,←mul_assoc,hk,mul_assoc,h,←mul_assoc,
        ←pow_add,Nat.mul_succ]
  induction j with
  | zero=>simp
  | succ j hj=>rw [pow_succ' X j,mul_assoc,hj,←mul_assoc,step,mul_assoc,
      ←pow_succ' d j]

/-- Two finite observations at once: q is arbitrary; c is the auxiliary
cyclotomic observation and is not assumed faithful on inertia. -/
theorem retag (q:G→*Q) (c:G→*C) (I:Set G) (f w t:G)
    (he:∀x:Q,x^(2^a:ℕ)=1) (hc:∀x:C,x^(2^n:ℕ)=1)
    (hr:(c f)^(2^a:ℕ)≠1) (hi:∀g∈I,c g=1)
    (hf:∀g:G,∃u∈I,∃i:ℕ,q g=q u*q f^i ∧ c g=c u*c f^i)
    (ht:c t=1)
    (hw:∀g:G,∃i j:ℕ,q g=q t^i*q w^j ∧ c g=c w^j)
    (hl:q w*q t=q t^d*q w)
    (hd:∀k:ℕ,c f=c w^k → d^k≡p [MOD 2^a]) :
    ∃v∈I,(∀g∈I,∃i:ℕ,q g=q v^i) ∧
      (∀g:G,∃i j:ℕ,q g=q v^i*q f^j) ∧ q f*q v=q v^p*q f:=by
  obtain ⟨v,hv,k,hv₁,hv₂⟩:=hf t
  rw [ht,hi v hv,one_mul] at hv₂
  have hfk:=high_order (hc (c f)) hr hv₂.symm
  have hev: q t=q v:=by
    rw [hv₁,orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (he (q f))).trans hfk),mul_one]
  obtain ⟨i,j,hf₁,hf₂⟩:=hw f
  have hm:(c w)^(2^a:ℕ)≠1:=by
    intro h
    apply hr
    rw [hf₂,←pow_mul,mul_comm,pow_mul,h,one_pow]
  have hspan (u:G) (hu:u∈I) : ∃i:ℕ,q u=q v^i:=by
    obtain ⟨r,s,hu₂,hu₃⟩:=hw u
    have hws:=high_order (hc (c w)) hm (hu₃.symm.trans (hi u hu))
    exact ⟨r,by rw [hu₂,orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_pow_eq_one (he (q w))).trans hws),mul_one,hev]⟩
  refine ⟨v,hv,hspan,?_,?_⟩
  · intro g
    obtain ⟨u,hu,l,hu₁,_⟩:=hf g
    obtain ⟨i,hi⟩:=hspan u hu
    exact ⟨i,l,by rw [hu₁,hi]⟩
  · rw [←hev,hf₁,mul_assoc,rise_power hl, ←mul_assoc,
      pow_eq_pow_of_modEq (hd j hf₂) (he (q t)),(Commute.pow_pow_self (q t) i p).eq,
      mul_assoc]

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.high_order
#print axioms DotsWeil.FixedOdd.rise_power
#print axioms DotsWeil.FixedOdd.retag
end

/- Red 185 / DotsWeilTame: static source joined before first elaboration. -/
/-! Absolute Frobenius and inertia for a finite two-group observation of
the local group. The relation has the actual exponent p. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace DotsWeil.FixedOdd
open G5.AstraFrob G5.AstraOnePlace AstraRay NumberField DotsCurve.Tower
open DotsCT.Tame AstraSelmer MulAction Filter
open DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical Topology Pointwise
variable {p a n:ℕ} [hp:Fact p.Prime] {W:Type} [Group W] [Finite W]

def sight (p:ℕ) [Fact p.Prime] (n:ℕ) : Γ ℚ_[p]→* (ZMod (2^(n+2)))ˣ:=
  (unitLevel n).comp (unitsG ℚ_[p])

theorem sight_near : Loc (sight p n):=by
  have he:Continuous (sight p n):=(unitLevel_cont n).comp
    (cyclotomicCharacter.continuous 2 ℚ_[p] (Ω ℚ_[p]))
  intro g
  filter_upwards [(he.tendsto g).eventually ((isOpen_discrete ({sight p n g}:Set _)).eventually_mem
    (Set.mem_singleton _))] with y hy
  exact hy

theorem sight_read {g:Γ ℚ_[p]} {d:ℕ}
    (h:∀z:Ω ℚ_[p],z^(2^(n+2))=1 → g z=z^d) :
    (sight p n g).val=(d:ZMod (2^(n+2))) := by
  obtain ⟨z,hz⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot (Ω ℚ_[p]) (2^(n+2))
  have hh:=cyclotomicCharacter.spec 2
    (MulSemiringAction.toRingAut (Γ ℚ_[p]) (Ω ℚ_[p]) g) z hz.pow_eq_one
  change g z=z^(sight p n g).val.val at hh
  have ht:=(hz.isOfFinOrder (by positivity : 2^(n+2)≠0)).pow_eq_pow_iff_modEq.mp
    (hh.symm.trans (h z hz.pow_eq_one))
  rw [←hz.eq_orderOf] at ht
  exact (ZMod.natCast_zmod_val _).symm.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mpr ht)

private theorem sight_tall {x:(ZMod (2^(n+2)))ˣ}
    (h:x.val=p) (ha:p^(2^a)<2^(n+2)) : x^(2^a:ℕ)≠1:=by
  intro he
  have h₀:1<p^(2^a):=Nat.one_lt_pow (by positivity) hp.out.one_lt
  have h₁:x.val^(2^a:ℕ)=1:=by
    rw [←Units.val_pow_eq_pow_val,he,Units.val_one]
  rw [h,←Nat.cast_pow] at h₁
  have h₂:=congrArg ZMod.val h₁
  let _ : Fact (1 < 2^(n+2)) :=
    ⟨Nat.one_lt_pow (show n+2≠0 by omega) (by decide)⟩
  rw [ZMod.val_natCast_of_lt ha,ZMod.val_one] at h₂
  exact h₀.ne' h₂

private theorem two_product {C:Type} [Group C]
    (he:∀x:W,x^(2^a:ℕ)=1) (hc:∀x:C,x^(2^n:ℕ)=1) : IsPGroup 2 (W×C) :=by
  intro x
  refine ⟨a+n,Prod.ext ?_ ?_⟩
  · change MonoidHom.fst W C (x^(2^(a+n):ℕ))=1
    rw [map_pow,pow_add,pow_mul,he,one_pow]
  change MonoidHom.snd W C (x^(2^(a+n):ℕ))=1
  rw [map_pow,add_comm a n,pow_add,pow_mul,hc,one_pow]

theorem prescribed_pair (ho:p≠2) (b:GI) (Q:Ideal ZI)
    [hQ:Q.IsPrime] [hc:CharP (ZI ⧸ Q) p]
    (hs:∀g,atVertex p b g∈stabilizer GI Q)
    (f:Γ ℚ_[p]) (hf:∀x:ZI,Ideal.Quotient.mk Q (atVertex p b f • x)=Ideal.Quotient.mk Q x ^p)
    (q:Γ ℚ_[p]→*W) (hq:Loc q) (he:∀x:W,x^(2^a:ℕ)=1) :
    ∃t:Γ ℚ_[p],InQ Q (atVertex p b t) ∧
       (∀g:Γ ℚ_[p],InQ Q (atVertex p b g)→∃i:ℕ,q g=q t^i) ∧
       (∀g:Γ ℚ_[p],∃i j:ℕ,q g=q t^i*q f^j) ∧ q f*q t=q t^p*q f:=by
  have hp₂:=mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho
  let n:=p^(2^a)+a
  have hn:p^(2^a)<2^(n+2):=
    lt_of_le_of_lt (by unfold n;omega : p^(2^a)≤n+2) Nat.lt_two_pow_self
  let c:=sight p n
  have hF:(c f).val=p:=by
    change G5.AstraTate.digits (n+2) (unitsG ℚ_[p] f).val=_
    rw [compare_units b,cyc_frob hp.out hp₂ (show AbsoluteFrob p (atVertex p b f) from ⟨Q,hQ,hc,hf⟩),map_natCast]
  have hi (g:Γ ℚ_[p]) (hg:InQ Q (atVertex p b g)) : c g=1:=by
    change unitLevel n (unitsG ℚ_[p] g)=_
    rw [compare_units b,cyc_trivial hp₂ (show AtInertia p (atVertex p b g) from ⟨Q,hQ,hc,hg⟩),map_one]
  let u:=q.prod c
  have hu:Loc u:=by
    intro g
    filter_upwards [hq g,sight_near (p:=p) (n:=n) g] with y hy hy'
    exact Prod.ext hy hy'
  obtain ⟨w,t,d,_,gen,rel,roots⟩:=local_generators p ho u hu
    (two_product he (unitLevel_power n)) (n+2)
  have ht:c t=1:=by
    apply Units.ext
    exact (sight_read (g:=t) (d:=1) (n:=n)
      (fun z hz=>(roots z hz).2.trans (pow_one z).symm)).trans (Nat.cast_one)
  have hw:(c w).val=d:=sight_read (fun z hz=>(roots z hz).1)
  refine retag (p:=p) q c {x|InQ Q (atVertex p b x)} f w t he (unitLevel_power n)
    (sight_tall hF hn) hi ?_ ht ?_ (d:=d) ?_ ?_
  · intro g
    obtain ⟨v,i,hv,e⟩:=prime_frob (p:=p) (atVertex p b).toMonoidHom
      (atVertex p b).continuous Q hs f hf u hu g
    rw [←map_pow,←map_mul] at e
    exact ⟨v,hv,i,by simpa only [map_mul,map_pow] using
      (show q g=q (v*f^i) from congrArg Prod.fst e),
      by simpa only [map_mul,map_pow] using (show c g=c (v*f^i) from congrArg Prod.snd e)⟩
  · intro g
    obtain ⟨i,j,h⟩:=gen g
    rw [←map_pow,←map_pow,←map_mul] at h
    exact ⟨i,j,by simpa only [map_mul,map_pow] using
      (show q g=q (t^i*w^j) from congrArg Prod.fst h),
      by simpa only [map_mul,map_pow,ht,one_pow,one_mul] using
      (show c g=c (t^i*w^j) from congrArg Prod.snd h)⟩
  · rw [←map_pow,←map_mul,←map_mul] at rel
    simpa only [map_mul,map_pow] using (show q (w*t)=q (t^d*w) from congrArg Prod.fst rel)
  intro j hj
  have h:((d:ZMod (2^(n+2)))^j)=(p:ZMod (2^(n+2))):=by
    rw [←hw,←Units.val_pow_eq_pow_val,←hj,hF]
  rw [←Nat.cast_pow,ZMod.natCast_eq_natCast_iff] at h
  exact h.of_dvd (pow_dvd_pow 2 (by unfold n;omega))

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.sight_near
#print axioms DotsWeil.FixedOdd.sight_read
#print axioms DotsWeil.FixedOdd.prescribed_pair
end
