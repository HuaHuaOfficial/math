import ReciprocalSums.WeilPairing.Away
import ReciprocalSums.WeilPairing.Wheel
import ReciprocalSums.LocalFields.OneVisible
import ReciprocalSums.RayClassGroups.Anti
import ReciprocalSums.RayClassGroups.Move

/-! A genuine decomposition group, not merely a subgroup fixing a prime.
We recover the full range of a local restriction by rational approximation
in the completion and closed-subgroup Galois correspondence. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace ReciprocalSums.WeilPairing.Moving
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Tame
open IntermediateField Ideal MulAction Filter
open scoped Classical Topology Pointwise NNReal
variable {r:ℕ} [hr:Fact r.Prime]

section
open IsLocalRing
private theorem integral_criterion (e:AA→+*PadicAlgCl r) :
    ∃(k:Type) (_:Field k), CharP k r ∧ ∃ρ:ZI→+*k,
    (∀a:ZI,‖e (algebraMap ZI AA a)‖≤1) ∧
    ∀a:ZI,ρ a=0 ↔ ‖e (algebraMap ZI AA a)‖<1:=by
  let v:Valuation (PadicAlgCl r) ℝ≥0:=(PadicAlgCl.valued r).v
  let V:=v.valuationSubring
  let j:ZI→+*PadicAlgCl r:=e.comp (algebraMap ZI AA)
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
  let ψ:ZI→+*ResidueField V:=(IsLocalRing.residue V).comp f
  have hψ (x:ZI):ψ x=0 ↔ v (j x)<1:=by
    change IsLocalRing.residue V (f x)=0 ↔ _
    rw [residue_eq_zero_iff]
    exact Valuation.mem_maximalIdeal_iff (v:=v)
  have hchar:CharP (ResidueField V) r:=by
    apply (CharP.charP_iff_prime_eq_zero (R:=ResidueField V) hr.out).mpr
    rw [←map_natCast ψ]
    apply (hψ _).mpr
    rw [map_natCast]
    have h:v (r:PadicAlgCl r)=1/(r:ℝ≥0):=PadicAlgCl.valuation_p r
    rw [h,div_lt_iff₀ (by exact_mod_cast hr.out.pos : (0:ℝ≥0)<r),one_mul]
    exact_mod_cast hr.out.one_lt
  exact ⟨_,inferInstance,hchar,ψ,hj,hψ⟩
end

variable {k:Type} [Field k] [CharP k r] {ρ:ZI→+*k} (e:AA→+*PadicAlgCl r)
    (ho:∀a:ZI,‖e (algebraMap ZI AA a)‖≤1)
    (hp:∀a:ZI,ρ a=0 ↔ ‖e (algebraMap ZI AA a)‖<1)

include ho hp in
private theorem stored_bound {x:AA} (hx:x∈store ρ) : ‖e x‖≤1:=by
  obtain ⟨u,a,b,hb,h,_⟩:=hx
  have hs:‖e (algebraMap ZI AA b)‖=1:=le_antisymm (ho b) (not_lt.mp (mt (hp b).mpr hb))
  have ht:=ho a
  rwa [h,map_mul,norm_mul,hs,one_mul] at ht

include ho hp in
private theorem store_preserved (g:GI) (hg:g∈stabilizer GI (RingHom.ker ρ))
    {x:AA} (hx:‖e x‖<1) : ‖e (g x)‖≤1:=by
  by_cases hz:x=0
  · rw [hz,map_zero,map_zero,norm_zero]
    exact zero_le_one
  have hs:x∈store ρ:=by
    rcases Good.valuation (ℓ:=r) ρ x with h|h
    · exact h
    have h':=stored_bound e ho hp h
    rw [map_inv₀,norm_inv] at h'
    have hpos:0<‖e x‖:=norm_pos_iff.mpr ((map_ne_zero_iff e e.injective).mpr hz)
    exact False.elim (not_lt.mpr h' ((one_lt_inv₀ hpos).mpr hx))
  apply stored_bound e ho hp
  obtain ⟨u,a,b,hb,h,_⟩:=hs
  have hgb:ρ (g • b)≠0:=by
    intro he
    have h' : g • b∈g • RingHom.ker ρ:=by
      rw [mem_stabilizer_iff.mp hg]
      exact RingHom.mem_ker.mpr he
    rw [mem_pointwise_smul_iff_inv_smul_mem,inv_smul_smul] at h'
    exact hb (RingHom.mem_ker.mp h')
  refine fraction (a:=g • a) hgb ?_
  change g x*g (algebraMap ZI AA b)=g (algebraMap ZI AA a)
  rw [h,map_mul,mul_comm]

include ho hp in
private theorem fixed_approx (g:GI) (hg:g∈stabilizer GI (RingHom.ker ρ))
    {x:AA} (z:ℚ_[r]) (hz:algebraMap ℚ_[r] (PadicAlgCl r) z=e x) : g x=x:=by
  have hi:‖(r:PadicAlgCl r)‖=‖(r:ℚ_[r])‖:=by
    rw [←PadicAlgCl.norm_extends r (r:ℚ_[r])]
    change ‖(r:PadicAlgCl r)‖=‖algebraMap ℚ_[r] (PadicAlgCl r) r‖
    rw [map_natCast]
  have hpos:0<‖(r:PadicAlgCl r)‖:=norm_pos_iff.mpr
    (Nat.cast_ne_zero.mpr hr.out.ne_zero)
  have hlo:‖(r:PadicAlgCl r)‖<1:=by rw [hi];exact Padic.norm_p_lt_one
  apply e.injective
  by_contra h
  have hd:0<‖e (g x)-e x‖:=norm_pos_iff.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one (half_pos hd) hlo
  obtain ⟨q,hq⟩:=Padic.rat_dense r z (pow_pos hpos n)
  have ht:‖e x-(q:PadicAlgCl r)‖<‖(r:PadicAlgCl r)‖^n:=by
    rw [←hz,←map_ratCast (algebraMap ℚ_[r] (PadicAlgCl r)) q,←map_sub]
    exact (PadicAlgCl.norm_extends r (z-(q:ℚ_[r]))).trans_lt hq
  have hx:‖e ((x-q)/(r:AA)^n)‖<1:=by
    rw [map_div₀,map_sub,map_ratCast,map_pow,map_natCast,norm_div,norm_pow]
    exact (div_lt_one (pow_pos hpos _)).mpr ht
  have ht':=store_preserved e ho hp g hg hx
  rw [map_div₀,map_sub,map_ratCast,map_pow,map_natCast,
      map_div₀,map_sub,map_ratCast,map_pow,map_natCast,norm_div,norm_pow,
      div_le_iff₀ (pow_pos hpos n),one_mul] at ht'
  have bd:=norm_add_le (e (g x)-(q:PadicAlgCl r)) (-(e x-(q:PadicAlgCl r)))
  rw [norm_neg,show e (g x)-(q:PadicAlgCl r)+ -(e x-q)=e (g x)-e x by abel] at bd
  linarith

theorem local_range (a:GI) :
    ∃Q:Ideal ZI,Q.IsPrime ∧ CharP (ZI ⧸ Q) r ∧
      stabilizer GI Q=(atVertex r a).toMonoidHom.range:=by
  obtain ⟨i,hi⟩:=reference (p:=r) a
  obtain ⟨k,hk,hc,ρ,ho,hp⟩:=integral_criterion i
  let R:Subgroup GI:=(atVertex r a).toMonoidHom.range
  have hrange:IsClosed (R:Set GI):=isCompact_range (atVertex r a).continuous |>.isClosed
  refine ⟨RingHom.ker ρ,RingHom.ker_isPrime _,⟨fun n=>?_⟩,le_antisymm ?_ ?_⟩
  · rw [←map_natCast (Ideal.Quotient.mk _),Ideal.Quotient.eq_zero_iff_mem,
      RingHom.mem_ker,map_natCast,CharP.cast_eq_zero_iff k r]
  · intro g hg
    suffices g∈(fixedField R).fixingSubgroup by
      rwa [InfiniteGalois.fixingSubgroup_fixedField ⟨R,hrange⟩] at this
    apply (mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    have hfix (f:Γ ℚ_[r]) : f (i x)=i x:=by
      rw [←hi,(mem_fixedField_iff R x).mp hx (atVertex r a f) ⟨f,rfl⟩]
    obtain ⟨z,hz⟩:=(InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ_[r]) (i x)).mpr hfix
    exact fixed_approx i ho hp g hg z hz
  · rintro _ ⟨g,rfl⟩
    apply mem_stabilizer_iff.mpr
    ext x
    change x∈atVertex r a g • RingHom.ker ρ ↔ x∈RingHom.ker ρ
    rw [mem_pointwise_smul_iff_inv_smul_mem,←map_inv,RingHom.mem_ker,RingHom.mem_ker,hp,hp]
    change ‖i (atVertex r a g⁻¹ (algebraMap ZI AA x))‖<1 ↔ _
    rw [hi]
    exact iff_of_eq (congrArg (fun v:ℝ=>v<1) (spectralNorm_eq_of_equiv g⁻¹ _).symm)

end ReciprocalSums.WeilPairing.Moving
end

/-! A prime may be chosen once, even for a prescribed global arithmetic
Frobenius and a prescribed tame generator.  Move both into that prime,
then remove the tame coordinate without changing the dyadic coordinate.
The same decomposition lemma realizes the dyadic generator locally. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace ReciprocalSums.WeilPairing.Moving
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Tame
open IntermediateField Ideal MulAction Filter
open scoped Classical Topology Pointwise NNReal
variable {r:ℕ} [hr:Fact r.Prime]
open ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.RayClassGroups Clock

private theorem at_ideal (P:Ideal ZI) {g:GI}
    (h:∀x:ZI,g • x∈P ↔ x∈P) : g∈stabilizer GI P:=by
  apply mem_stabilizer_iff.mpr
  ext x
  rw [mem_pointwise_smul_iff_inv_smul_mem,←h (g⁻¹ • x),smul_inv_smul]

private theorem in_ideal (P:Ideal ZI) {g:GI} (h:InQ P g) :
    g∈stabilizer GI P:=by
  apply at_ideal
  intro x
  rw [←Ideal.Quotient.eq_zero_iff_mem,←Ideal.Quotient.eq_zero_iff_mem,h x]

private theorem frob_ideal (P:Ideal ZI) [hp:P.IsPrime] {g:GI}
    (h:∀x:ZI,Ideal.Quotient.mk P (g • x)=Ideal.Quotient.mk P x ^r) :
    g∈stabilizer GI P:=by
  apply at_ideal
  intro x
  rw [←Ideal.Quotient.eq_zero_iff_mem,←Ideal.Quotient.eq_zero_iff_mem,h x]
  exact ⟨fun e=>Classical.byContradiction fun hn=>pow_ne_zero _ hn e,fun e=>by rw [e,zero_pow hr.out.ne_zero]⟩

variable {H:Subgroup GI} {S:Finset ℕ} {θ:H→*ReciprocalSums.OnePlace.Dyadic} {h:ℕ}
    {ψ:H→*ReciprocalSums.OnePlace.Digit h}

private lemma transported {A:Type} [CommGroup A] (ξ:H→*A)
    (hi:∀u:GI,u∉H→∀g f:H,f.val=u*g.val*u⁻¹→ξ f=(ξ g)⁻¹)
    {u:GI} {g f:H} (he:f.val=u*g.val*u⁻¹) : ξ f=ξ g ∨ ξ f=(ξ g)⁻¹:=by
  by_cases hu:u∈H
  · left
    rw [show f=⟨u,hu⟩*g*(⟨u,hu⟩:H)⁻¹ from Subtype.ext he,
      character_conj]
  exact Or.inr (hi u hu g f he)

theorem lifted_pair [hn:H.Normal] (ho:¬r∣2) (a:GI)
    (hθ:Visible H S θ) {g s:H} (hg:AbsoluteFrob r g.val)
    (hv:shave 3 (θ g)=Multiplicative.ofAdd 4)
    (hs:AtInertia r s.val) (hψ:Signed r s ψ) :
    ∃f:Γ ℚ_[r], ∃u:H,atVertex r a f=u.val ∧
       shave 3 (θ u)=Multiplicative.ofAdd 4 ∧ ψ u=1:=by
  obtain ⟨Q,hQ,hq,ha⟩:=local_range (r:=r) a
  obtain ⟨P,hP,hp,hF⟩:=hg
  obtain ⟨v,hv'⟩:=ReciprocalSums.RayClassGroups.conjugate_prime (P:=P) (Q:=Q) (p:=r)
  let g':H:=⟨v*g.val*v⁻¹,hn.conj_mem _ g.property _⟩
  have hg':g'.val∈stabilizer GI Q:=by
    rw [←hv']
    apply mem_stabilizer_iff.mpr
    change (v*g.val*v⁻¹) • (v • P)=_
    rw [mul_smul,inv_smul_smul,mul_smul,mem_stabilizer_iff.mp (frob_ideal (r:=r) _ hF)]
  have hbit:shave 3 (θ g')=Multiplicative.ofAdd 4:=by
    rcases transported θ hθ.2.2.1 (u:=v) (f:=g') (g:=g) rfl with e|e
    · rwa [e]
    rw [e,map_inv,hv]
    change -(4:ZMod (2^3))=4
    decide
  obtain ⟨w,hw⟩:=move_inertia (Q:=Q) hs
  let z:H:=⟨w*s.val*w⁻¹,hn.conj_mem _ s.property _⟩
  obtain ⟨y,hy,hy'⟩:∃y:H,InQ Q y.val ∧ ψ y=Multiplicative.ofAdd 1:=by
    rcases transported ψ hψ.2.2.2 (u:=w) (f:=z) (g:=s) rfl with e|e
    · exact ⟨z,hw,e.trans hψ.2.1⟩
    exact ⟨z⁻¹,InQ.inv hw,by rw [map_inv,e,inv_inv,hψ.2.1]⟩
  have hzero:θ y=1:=hθ.2.2.2.1 y ⟨y.property,r,hr.out,ho,Q,hQ,hq,hy⟩
  let j:=((ψ g')⁻¹).toAdd.val
  have hj:(ψ y)^j=(ψ g')⁻¹:=by
    rw [hy']
    apply Multiplicative.toAdd.injective
    change j • (1:ZMod (2^h))=_
    rw [nsmul_eq_mul,mul_one]
    exact ZMod.natCast_zmod_val _
  let u:=g'*y^j
  have hu:u.val∈(atVertex r a).toMonoidHom.range:=by
    rw [←ha]
    change g'.val*y.val^j∈_
    exact (stabilizer GI Q).mul_mem hg' ((stabilizer GI Q).pow_mem (in_ideal Q hy) j)
  obtain ⟨f,hf⟩:=hu
  refine ⟨f,u,hf,?_,?_⟩
  · rw [show u=g'*y^j from rfl,map_mul,map_pow,hzero,one_pow,mul_one,hbit]
  rw [show u=g'*y^j from rfl,map_mul,map_pow,hj,mul_inv_cancel]

theorem lifted_two (a:GI) (hθ:Visible H S θ) {s:H} {q:ℕ} (ho:¬2∣q)
    (hψ:Signed q s ψ) :
    ∃f:Γ ℚ_[2],∃u:H,atVertex 2 a f=u.val ∧ θ u=Multiplicative.ofAdd 1 ∧ ψ u=1:=by
  obtain ⟨Q,hQ,hq,ha⟩:=local_range (r:=2) a
  obtain ⟨u,hu⟩:=hθ.2.2.2.2.1 Q (Multiplicative.ofAdd 1)
  have hj:InQ Q u.val.val:=u.property
  have hk:u.val.val∈(atVertex 2 a).toMonoidHom.range:=by rw [←ha];exact in_ideal Q hj
  obtain ⟨f,hf⟩:=hk
  refine ⟨f,u.val,hf,hu,hψ.2.2.1 u.val ⟨Q,hQ,?_,hj⟩⟩
  rw [←Ideal.Quotient.eq_zero_iff_mem,map_natCast,CharP.cast_eq_zero_iff _ 2]
  exact ho

end ReciprocalSums.WeilPairing.Moving
end

/-! Precisely the half-turn of the actual address can be attained by
a square with trivial tame coordinate. The witness works for all slots
in the chosen block, not a separate element for each slot. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace ReciprocalSums.WeilPairing.Moving
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Tame
open IntermediateField Ideal MulAction Filter
open scoped Classical Topology Pointwise NNReal
variable {r:ℕ} [hr:Fact r.Prime]
open ReciprocalSums.OnePlace ReciprocalSums.TateModule ReciprocalSums.RayClassGroups Clock

theorem four_digit {z:ReciprocalSums.OnePlace.Dyadic}
    (h:shave 3 z=Multiplicative.ofAdd 4) {d:ℕ} (hd:3≤d) :
    (shave (d+1) ((z^((2:ℕ)^(d-3)))^2)).toAdd=(2:Circle d)^d:=by
  have hz:ReciprocalSums.TateModule.digits 3 z.toAdd=4:=congrArg Multiplicative.toAdd h
  have hv:(((2:ℕ):ℤ_[2])^3)∣z.toAdd-4:=by
    rw [←Ideal.mem_span_singleton,←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_ofNat]
    exact sub_eq_zero.mpr hz
  obtain ⟨v,hv⟩:=hv
  rw [Nat.cast_ofNat] at hv
  have h₁:(2:ℤ_[2])*(2:ℤ_[2])^(d-3)*z.toAdd=2^d+2^(d+1)*v:=by
    have h₀:(2:ℤ_[2])^d=2^(d-3)*2^3:=by
      rw [←pow_add,show d-3+3=d from Nat.sub_add_cancel hd]
    have ht:z.toAdd=2^3*v+4:=sub_eq_iff_eq_add.mp hv
    rw [ht,pow_succ (2:ℤ_[2]) d,h₀]
    ring
  have h₂:=congrArg (ReciprocalSums.TateModule.digits (d+1)) h₁
  have hzero:(2:Circle d)^(d+1)=0:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^(d+1))
  simp only [map_mul,map_add,map_pow,map_ofNat,hzero,zero_mul,add_zero] at h₂
  change ReciprocalSums.TateModule.digits (d+1) ((2:ℕ) • ((2:ℕ)^(d-3) • z.toAdd))=_
  simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,←mul_assoc,map_mul,map_pow,map_ofNat]
  exact h₂

variable {H:Subgroup GI} {S:Finset ℕ} {θ:H→*ReciprocalSums.OnePlace.Dyadic} {h:ℕ}
    {ψ:H→*ReciprocalSums.OnePlace.Digit h}

private lemma phase_val (θ:H→*ReciprocalSums.OnePlace.Dyadic) (d:ℕ) (x:H) :
    phase θ d x.val=(shave (d+1) (θ x)).toAdd:=by
  obtain ⟨x,hx⟩:=x
  exact phase_on θ d hx

private lemma at_double (θ:H→*ReciprocalSums.OnePlace.Dyadic) (d k:ℕ)
    {a:GI} {w:Γ ℚ_[r]} {z:H} (hw:atVertex r a w=z.val) :
    phase θ d (atVertex r a (w^k*w^k))=
      (shave (d+1) (((θ z)^k)^2)).toAdd:=by
  have he:atVertex r a (w^k*w^k)=((z^k)^2).val:=by
    rw [map_mul,map_pow,hw,pow_two,Subgroup.coe_mul,Subgroup.coe_pow]
  rw [he,phase_val θ d ((z^k)^2),map_pow θ,map_pow θ]

theorem half_odd [H.Normal] (ho:¬r∣2) (a:GI)
    (hθ:Visible H S θ) {g s:H} (hg:AbsoluteFrob r g.val)
    (hv:shave 3 (θ g)=Multiplicative.ofAdd 4)
    (hs:AtInertia r s.val) (hψ:Signed r s ψ) {d:ℕ} (hd:3≤d) :
    ∃f:Γ ℚ_[r],∃u:H,atVertex r a f=u.val ∧
      phase θ d (atVertex r a (f*f))=2^d ∧ ψ u=1:=by
  obtain ⟨w,z,hw,hz,hn⟩:=lifted_pair ho a hθ hg hv hs hψ
  let k:ℕ:=2^(d-3)
  refine ⟨w^k,z^k,by rw [map_pow,hw,Subgroup.coe_pow],?_,by rw [map_pow,hn,one_pow]⟩
  rw [at_double θ d k (z:=z) hw]
  exact four_digit hz hd

theorem half_two (a:GI) (hθ:Visible H S θ) {s:H} {q:ℕ} (ho:¬2∣q)
    (hψ:Signed q s ψ) {d:ℕ} (hd:1≤d) :
    ∃f:Γ ℚ_[2],∃u:H,atVertex 2 a f=u.val ∧
      phase θ d (atVertex 2 a (f*f))=2^d ∧ ψ u=1:=by
  obtain ⟨w,z,hw,hz,hn⟩:=lifted_two a hθ ho hψ
  let k:ℕ:=2^(d-1)
  refine ⟨w^k,z^k,by rw [map_pow,hw,Subgroup.coe_pow],?_,by rw [map_pow,hn,one_pow]⟩
  rw [at_double θ d k (z:=z) hw,hz,map_pow (shave (d+1)),map_pow (shave (d+1)),shave_one]
  change (2:ℕ) • ((2:ℕ)^(d-1) • (1:Circle d))=_
  simp only [nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_pow,mul_one]
  rw [←pow_succ',Nat.sub_add_cancel hd]

end ReciprocalSums.WeilPairing.Moving
end
