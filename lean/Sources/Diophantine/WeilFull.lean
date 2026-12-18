import DotsWeilRotate
import AstraFrobAtPrime
import Mathlib.Analysis.Normed.Field.Approximation

/- Red 203 / DotsWeilBranch: static source joined before first elaboration. -/
/-! Simultaneous local lift, residue, and chosen arithmetic Frobenius at
one label of the same rational odd prime. The decomposition argument of
Red169 is retained here with the actual completion map in the output. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace DotsWeil.FixedOdd
open AstraSelmer G5.AstraFrob DotsCurve DotsCurve.Good DotsCurve.Tower DotsCT.Tame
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

structure Branch (r:ℕ) [Fact r.Prime] (a:GI) (Q:Ideal ZI)
    (i:AA→+*PadicAlgCl r) : Prop where
  lift:∀(g:Γ ℚ_[r]) (x:AA),i (atVertex r a g x)=g (i x)
  max:∀x:ZI,‖i (algebraMap ZI AA x)‖≤1
  near:∀x:ZI,x∈Q ↔ ‖i (algebraMap ZI AA x)‖<1
  full:stabilizer GI Q=(atVertex r a).toMonoidHom.range

theorem branch (a:GI) :
    ∃Q:Ideal ZI,Q.IsPrime ∧ CharP (ZI ⧸ Q) r ∧
      ∃i:AA→+*PadicAlgCl r,Branch r a Q i:=by
  obtain ⟨i,hi⟩:=reference (p:=r) a
  obtain ⟨k,hk,hc,ρ,ho,hp⟩:=integral_criterion i
  let R:Subgroup GI:=(atVertex r a).toMonoidHom.range
  have hrange:IsClosed (R:Set GI):=isCompact_range (atVertex r a).continuous |>.isClosed
  refine ⟨RingHom.ker ρ,RingHom.ker_isPrime _,⟨fun n=>?_⟩,i,hi,ho,fun x=>RingHom.mem_ker.trans (hp x),le_antisymm ?_ ?_⟩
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

variable {a:GI} {Q:Ideal ZI} {i:AA→+*PadicAlgCl r}

theorem Branch.stable (h:Branch r a Q i) (g:Γ ℚ_[r]) :
    atVertex r a g∈stabilizer GI Q:=by rw [h.full];exact ⟨g,rfl⟩

theorem Branch.source [Q.IsPrime] [CharP (ZI ⧸ Q) r] (h:Branch r a Q i) :
    ∃f:Γ ℚ_[r],∀x:ZI,Ideal.Quotient.mk Q (atVertex r a f • x)=Ideal.Quotient.mk Q x ^r:=by
  obtain ⟨g,hg⟩:=abs_frob_at (p:=r) Q
  have hm:g∈stabilizer GI Q:=by
    apply mem_stabilizer_iff.mpr
    ext x
    rw [mem_pointwise_smul_iff_inv_smul_mem,←Ideal.Quotient.eq_zero_iff_mem,
      ←Ideal.Quotient.eq_zero_iff_mem]
    have hx:=hg (g⁻¹ • x)
    rw [smul_inv_smul] at hx
    rw [hx,pow_eq_zero_iff hr.out.ne_zero]
  rw [h.full] at hm
  obtain ⟨f,rfl⟩:=hm
  exact ⟨f,hg⟩

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.branch
#print axioms DotsWeil.FixedOdd.Branch.stable
#print axioms DotsWeil.FixedOdd.Branch.source
end

/- Red 204 / DotsWeilApprox: static source joined before first elaboration. -/
/-! Approximation in the valuation ring of the full algebraic closure:
the chosen global embedding alone suffices, without adjoining a new
prime or choosing a second extension of the local valuation. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace DotsWeil.FixedOdd
open AstraSelmer G5.AstraFrob DotsCurve DotsCurve.Good DotsCurve.Tower DotsCT.Tame
open AstraRay MulAction Filter IsUltrametricDist
open scoped Classical Topology Pointwise
variable {r:ℕ} [hr:Fact r.Prime] {a:GI} {Q:Ideal ZI} {i:AA→+*PadicAlgCl r}

open Polynomial

theorem residue_approx (e:AA→+*PadicAlgCl r)
    {x:PadicAlgCl r} (hx:‖x‖≤1) : ∃y:AA,‖x-e y‖<1:=by
  let f:=minpoly ℚ_[r] x
  have hx' : IsIntegral ℚ_[r] x:=Algebra.IsIntegral.isIntegral x
  have hm : f.Monic:=minpoly.monic hx'
  have hf : f.aeval x=0:=minpoly.aeval _ _
  have hd : 0<f.natDegree:=minpoly.natDegree_pos hx'
  have he : (1:ℝ)/2/(f.natDegree+1)>0:=by positivity
  have hD : DenseRange (algebraMap ℚ ℚ_[r]):=by
    rw [show algebraMap ℚ ℚ_[r]=Rat.castHom ℚ_[r] from Subsingleton.elim _ _]
    exact Padic.denseRange_ratCast r
  obtain ⟨g,hg,hdg,hcg⟩:=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hD hm he
  obtain ⟨b,hb,hxb⟩:=exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt he hf hm (hg.map _)
    (hdg ▸ (g.natDegree_map _)) hcg (IsAlgClosed.splits _)
  have hb' : ‖x-b‖<1:=by
    rw [max_eq_right hx,mul_one,← mul_div_assoc, mul_comm ((f.natDegree:ℝ)+1),
        mul_div_cancel_right₀ _ (by positivity : (f.natDegree:ℝ)+1≠0)] at hxb
    exact hxb.trans (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  have heq : (g.map (algebraMap ℚ ℚ_[r])).map (algebraMap ℚ_[r] (PadicAlgCl r))=
      (g.map (algebraMap ℚ AA)).map e:=by
    rw [Polynomial.map_map,Polynomial.map_map]
    exact congrArg (Polynomial.map · g) (Subsingleton.elim _ _)
  rw [Polynomial.aroots_def,heq,(IsAlgClosed.splits _).roots_map e,Multiset.mem_map] at hb
  obtain ⟨y,_,rfl⟩:=hb
  exact ⟨y,hb'⟩

theorem Branch.unit_fraction [Q.IsPrime] [CharP (ZI ⧸ Q) r] (h:Branch r a Q i)
    {x:AA} (hx:‖i x‖≤1) :
    ∃u v:ZI,‖i (algebraMap ZI AA v)‖=1 ∧ x*algebraMap ZI AA v=algebraMap ZI AA u:=by
  let _ : Q.IsMaximal:=maximal_above (p:=r) Q
  let _ := Ideal.Quotient.field Q
  let ρ:=Ideal.Quotient.mk Q
  have hv {b:ZI} (hb:ρ b≠0) : ‖i (algebraMap ZI AA b)‖=1:=
    le_antisymm (h.max _) (not_lt.mp (fun h₀=>hb (Ideal.Quotient.eq_zero_iff_mem.mpr ((h.near b).mpr h₀))))
  by_cases hz:x=0
  · exact ⟨0,1,by simp,by simp [hz]⟩
  rcases Good.valuation (ℓ:=r) ρ x with hs|hs
  · obtain ⟨_,u,v,hv',hs,_⟩:=hs
    exact ⟨u,v,hv hv',(mul_comm _ _).trans hs.symm⟩
  obtain ⟨_,u,v,hv',hs,_⟩:=hs
  have hx' : x*algebraMap ZI AA u=algebraMap ZI AA v:=by
    rw [hs,mul_left_comm,mul_inv_cancel₀ hz,mul_one]
  have hu : ‖i (algebraMap ZI AA u)‖=1:=by
    apply le_antisymm (h.max _)
    have hl:=congrArg (fun z=>‖i z‖) hx'
    simp only [map_mul,norm_mul,hv hv'] at hl
    exact hl.symm.trans_le (mul_le_of_le_one_left (norm_nonneg _) hx)
  exact ⟨v,u,hu,hx'⟩

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.residue_approx
#print axioms DotsWeil.FixedOdd.Branch.unit_fraction
end

/- Red 205 / DotsWeilFull: static source joined before first elaboration. -/
/-! The inertia and arithmetic-Frobenius tests on algebraic integers
control every integral point in the local algebraic closure. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace DotsWeil.FixedOdd
open AstraSelmer G5.AstraFrob DotsCurve DotsCurve.Good DotsCurve.Tower DotsCT.Tame
open AstraRay MulAction Filter IsUltrametricDist
open scoped Classical Topology Pointwise
variable {r:ℕ} [hr:Fact r.Prime] {a:GI} {Q:Ideal ZI} {i:AA→+*PadicAlgCl r}


section
variable {L:Type} [NormedField L] [IsUltrametricDist L] {u v w:L}

theorem join_lt (hu:‖u‖<1) (hv:‖v‖<1) : ‖u+v‖<1:=
  (norm_add_le_max u v).trans_lt (max_lt hu hv)

theorem bridge_lt (h:‖u-v‖<1) (g:‖v-w‖<1) : ‖u-w‖<1:=by
  simpa only [sub_add_sub_cancel] using join_lt h g

theorem bridge_le (h:‖u-v‖<1) (g:‖u‖≤1) : ‖v‖≤1:=by
  have hb:=norm_add_le_max (v-u) u
  rw [sub_add_cancel,norm_sub_rev] at hb
  exact hb.trans (max_le h.le g)

theorem raise_lt (h:‖u-v‖<1) (g:‖u‖≤1) (j:ℕ) : ‖u^j-v^j‖<1:=by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₁:‖u^j*(u-v)‖<1:=by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) g)).trans_lt h
    have h₂:‖(u^j-v^j)*v‖<1:=by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (bridge_le h g)).trans_lt ih
    rw [show u^(j+1)-v^(j+1)=u^j*(u-v)+(u^j-v^j)*v by ring]
    exact join_lt h₁ h₂
end

theorem local_isometry (g:Γ ℚ_[r]) (x:PadicAlgCl r) : ‖g x‖=‖x‖:=
  (spectralNorm_eq_of_equiv g x).symm

variable [Q.IsPrime] [CharP (ZI ⧸ Q) r]

theorem Branch.read (h:Branch r a Q i) {g:Γ ℚ_[r]} {d:ℕ}
    (hg:∀x:ZI,Ideal.Quotient.mk Q (atVertex r a g • x)=Ideal.Quotient.mk Q x ^d)
    {x:PadicAlgCl r} (hx:‖x‖≤1) : ‖g x-x^d‖<1:=by
  obtain ⟨y,hy⟩:=residue_approx i hx
  have hy':=bridge_le hy hx
  obtain ⟨u,v,hv,hu⟩:=h.unit_fraction hy'
  let j:=i.comp (algebraMap ZI AA)
  have hj (z:ZI) : ‖g (j z)-(j z)^d‖<1:=by
    have hm:atVertex r a g • z-z^d∈Q:=by
      rw [←Ideal.Quotient.eq_zero_iff_mem,map_sub,hg,map_pow,sub_self]
    have hp:=(h.near _).mp hm
    rw [map_sub,map_pow,map_sub,map_pow] at hp
    change ‖i (atVertex r a g (algebraMap ZI AA z))-(j z)^d‖<1 at hp
    rw [h.lift] at hp
    exact hp
  have he:i y*j v=j u:=(map_mul i _ _).symm.trans (congrArg i hu)
  have ha:‖g (i y)-(i y)^d‖<1:=by
    have h₀:‖g (i y)*((j v)^d-g (j v))‖<1:=by
      rw [norm_mul,local_isometry,norm_sub_rev]
      exact (mul_le_of_le_one_left (norm_nonneg _) hy').trans_lt (hj v)
    have hz:=join_lt h₀ (hj u)
    rw [←he,map_mul,mul_pow,
      show g (i y)*((j v)^d-g (j v))+(g (i y)*g (j v)-(i y)^d*(j v)^d)=
      (g (i y)-(i y)^d)*(j v)^d by ring,norm_mul,norm_pow,
      show ‖j v‖=1 from hv,one_pow,mul_one] at hz
    exact hz
  refine bridge_lt (v:=g (i y)) ?_ (bridge_lt ha ?_)
  · rw [←map_sub,local_isometry];exact hy
  rw [norm_sub_rev]
  exact raise_lt hy hx d

theorem Branch.inertia (h:Branch r a Q i) {g:Γ ℚ_[r]}
    (hg:InQ Q (atVertex r a g))
    {x:PadicAlgCl r} (hx:‖x‖≤1) : ‖g x-x‖<1:=by
  simpa only [pow_one] using h.read (g:=g) (d:=1) (fun z=>by rw [pow_one,hg z]) hx

end DotsWeil.FixedOdd
#print axioms DotsWeil.FixedOdd.local_isometry
#print axioms DotsWeil.FixedOdd.Branch.read
#print axioms DotsWeil.FixedOdd.Branch.inertia
end
