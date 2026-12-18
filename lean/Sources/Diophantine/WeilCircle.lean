import DotsWeilAway

/- Red 161 / DotsWeilJoint: static source joined before first elaboration. -/
/-! Two genuine clocks: the cyclotomic horizontal register has period 2^(d+1)
and changes sign halfway around.  The vertical register is the *same* finite
binomial clock as in the centre.  The full horizontal product keeps both
copies; there is no unproved extraction of a square root. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DotsWeil.Clock
open AstraSelmer DotsCurve DotsCurve.Tower DotsCT.Bank Finset Filter Descent
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m:K}
variable {H:Subgroup (Γ K)} {t s:Γ K→ℕ} {d n e:ℕ}

abbrev Circle (d:ℕ):=ZMod (2^(d+1))

structure Sweep (H:Subgroup (Γ K)) (b:Γ K→Circle d) : Prop where
  loc : Loc b
  comp : ∀g∈H,∀f∈H,b (g*f)=b g+b f

structure Active (H:Subgroup (Γ K)) (b:Γ K→Circle d) (t:Γ K→ℕ)
    (n e:ℕ) (C:Circle d→Row m) : Prop where
  support : ∀j,∀g∈H,Fit n e (C j g)
  loc : ∀j i,Loc fun g=>C j g i
  law : ∀j,∀g∈H,∀f∈H,C j (g*f)=skew m t n g (C (j+b g) f)+C j g
  anti : ∀j,∀g∈H,C (j+2^d) g= -C j g

variable {b:Γ K→Circle d} {C D:Circle d→Row m}

lemma Sweep.one (hb:Sweep H b) : b 1=0:=by
  have h:=hb.comp 1 H.one_mem 1 H.one_mem
  rw [one_mul] at h
  exact add_left_cancel ((add_zero _).trans h).symm

lemma Sweep.pow (hb:Sweep H b) (g:Γ K) (hg:g∈H) (i:ℕ) : b (g^i)=i • b g:=by
  induction i with
  | zero=>rw [pow_zero,hb.one,zero_smul]
  | succ i ih=>rw [pow_succ,hb.comp _ (H.pow_mem hg i) g hg,ih,add_smul,one_smul]

lemma Active.scale (hc:Active H b t n e C) (a:ℕ) : Active H b t n e (a • C):=by
  refine ⟨fun j g hg=>⟨fun i hi=>?_,fun i=>?_⟩,?_,?_,?_⟩
  · change a • C j g i=0
    rw [(hc.support j g hg).tail i hi,smul_zero]
  · change ((2:ℕ)^e) • (a • C j g i)=0
    rw [smul_comm,(hc.support j g hg).kill,smul_zero]
  · intro j i g
    exact (hc.loc j i g).mono fun f h=>congrArg (fun P:Geom m=>a • P) h
  · intro j g hg f hf
    simp only [Pi.smul_apply,hc.law j g hg f hf,smul_add,map_nsmul]
  intro j g hg
  simp only [Pi.smul_apply,hc.anti j g hg,smul_neg]

lemma loc_register {X A:Type} [TopologicalSpace X] [AddCommMonoid A]
    {I:Type} [Fintype I] {u:I→X→A} (h:∀i,Loc (u i)) :
    Loc (fun x=>∑i,u i x):=by
  intro x
  filter_upwards [eventually_all.mpr (fun i=>h i x)] with y hy
  exact sum_congr rfl fun i _=>hy i

lemma loc_entry {X:Type} [TopologicalSpace X] {f:X→Γ K} (hf:Continuous f)
    {j:X→Circle d} (hj:Loc j) (hc:Active H b t n e C) (i:ℕ) :
    Loc (fun x=>C (j x) (f x) i):=by
  intro x
  filter_upwards [hj x,((hc.loc (j x) i).pre hf) x] with y a z
  rw [a]
  exact z

variable (hm:m≠0) (hl:m≠1)

def joint (b:Γ K→Circle d) (s:Γ K→ℕ) (n e:ℕ) (C D:Circle d→Row m) (g f:Γ K) :=
  ∏ j:Circle d,mix hm hl s n e (C j) (D (j+b g)) g f

theorem joint_sum (b:Γ K→Circle d) (s:Γ K→ℕ) (n e:ℕ) (C D:Circle d→Row m) (g f:Γ K) :
    joint hm hl b s n e C D g f=
      (∑j:Circle d,form hm hl n e (C j g) (skew m s n g (D (j+b g) f))).toMul:=by
  rw [toMul_sum]
  rfl

private lemma square_cell (hb:Sweep H b) (hs:Dual H t s n e)
    (hc:Active H b t n e C) (hd:Active H b s n e D)
    {g f k:Γ K} (hg:g∈H) (hf:f∈H) (hk:k∈H) (j:Circle d) :
    form hm hl n e (C j g) (skew m s n g (D (j+b g) f))+
      form hm hl n e (C j (g*f)) (skew m s n (g*f) (D (j+b (g*f)) k))=
    push g (form hm hl n e (C (j+b g) f) (skew m s n f (D ((j+b g)+b f) k)))+
      form hm hl n e (C j g) (skew m s n g (D (j+b g) (f*k))):=by
  let X:=skew m s n f (D ((j+b g)+b f) k)
  have hX:Fit n e X:=(hd.support _ k hk).skewed _ _
  rw [hc.law j g hg f hf,hd.law _ f hf k hk,map_add,hb.comp g hg f hf,
    ←add_assoc j (b g) (b f),hs.multiply hg hf (hd.support _ k hk)]
  rw [form_left hm hl ((hc.support _ f hf).skewed _ _) (hc.support _ g hg) (hX.skewed _ _),
    form_right hm hl (hc.support _ g hg) (hX.skewed _ _) ((hd.support _ f hf).skewed _ _),
    covariant hm hl hs hg (hc.support _ f hf) hX]
  change _=push g (form hm hl n e (C (j+b g) f) X)+_
  abel

theorem joint_cycle (hb:Sweep H b) (hs:Dual H t s n e)
    (hc:Active H b t n e C) (hd:Active H b s n e D) :
    Cycle H (2^e) (joint hm hl b s n e C D):=by
  refine ⟨?_,fun g hg f hf=>⟨?_,fun k hk=>?_⟩⟩
  · let U (j:Circle d) (p:Γ K×Γ K):=form hm hl n e (C j p.1)
      (skew m s n p.1 (D (j+b p.1) p.2))
    have hU (j:Circle d) : Loc (U j):=by
      have hj:Loc (fun p:Γ K×Γ K=>j+b p.1):=fun p=>
        ((hb.loc.pre continuous_fst) p).mono fun q r=>congrArg (j+·) r
      exact loc_form hm hl (x:=fun p:Γ K×Γ K=>C j p.1)
        (y:=fun p=>skew m s n p.1 (D (j+b p.1) p.2))
        (fun i=>(hc.loc j i).pre continuous_fst)
        (loc_skew (f:=fun p=>D (j+b p.1) p.2) continuous_fst hs.loc
          (loc_entry continuous_snd hj hd) n) n e
    intro p
    filter_upwards [loc_register hU p] with q hq
    rw [joint_sum,joint_sum]
    exact congrArg Additive.toMul hq
  · rw [joint,←Finset.prod_pow]
    refine prod_eq_one fun j _=>?_
    rw [mix,←times_nat,form_root hm hl (hc.support j g hg) ((hd.support (j+b g) f hf).skewed s g)]
    rfl
  rw [joint_sum,joint_sum,joint_sum,joint_sum]
  let A (j:Circle d):=form hm hl n e (C j f) (skew m s n f (D (j+b f) k))
  have hr:= Equiv.sum_comp (Equiv.addRight (b g)) A
  change ((∑j,form hm hl n e (C j g) (skew m s n g (D (j+b g) f)))+
    (∑j,form hm hl n e (C j (g*f)) (skew m s n (g*f) (D (j+b (g*f)) k)))).toMul=
    (push g (∑j,A j)+(∑j,form hm hl n e (C j g) (skew m s n g (D (j+b g) (f*k))))).toMul
  apply congrArg Additive.toMul
  rw [←hr,map_sum,←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl fun j _=>square_cell hm hl hb hs hc hd hg hf hk j

end DotsWeil.Clock

#print axioms DotsWeil.Clock.Sweep.pow
#print axioms DotsWeil.Clock.Active.scale
#print axioms DotsWeil.Clock.joint_sum
#print axioms DotsWeil.Clock.joint_cycle
end

/- Red 162 / DotsWeilKernel: static source joined before first elaboration. -/
/-! The core in the binary local-global criterion is constructed, rather
than postulated. First kill the actual horizontal displacement, then the
rows from their last column to the first, all addresses at once. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DotsWeil.Clock
open AstraSelmer DotsCurve DotsCurve.Tower DotsCT.Bank Finset Filter Descent
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m:K}
variable {H:Subgroup (Γ K)} {t s:Γ K→ℕ} {d n e:ℕ}
variable {b:Γ K→Circle d} {C D:Circle d→Row m}

def Sweep.kernel (hb:Sweep H b) : Subgroup H where
  carrier:={g|b g.val=0}
  one_mem':=hb.one
  mul_mem':=by
    intro g f hg hf
    change b (g.val*f.val)=0
    rw [hb.comp _ g.property _ f.property,show b g.val=0 from hg,show b f.val=0 from hf,add_zero]
  inv_mem':=by
    intro g hg
    have h:=hb.comp _ (H.inv_mem g.property) _ g.property
    rw [inv_mul_cancel,hb.one,show b g.val=0 from hg,add_zero] at h
    exact h.symm

theorem Sweep.small (hb:Sweep H b) (hH:IsClosed (H:Set (Γ K))) :
    ∃U:Subgroup H, IsOpen (U:Set H) ∧ U.Normal ∧ (∃k:ℕ,U.index=2^k) ∧
      ∀g∈U,b g.val=0:=by
  letI : CompactSpace H:=isCompact_iff_compactSpace.mp hH.isCompact
  let W:=hb.kernel
  have ho:IsOpen (W:Set H):=by
    apply W.isOpen_of_mem_nhds (g:=1)
    have w:Loc (fun g:H=>b g.val):=hb.loc.pre continuous_subtype_val
    filter_upwards [w 1] with g hg
    exact hg.trans hb.one
  letI : Finite (H ⧸ W):=W.quotient_finite_of_isOpen ho
  letI : W.FiniteIndex:=W.finiteIndex_of_finite_quotient
  refine ⟨W.normalCore,W.normalCore.isOpen_of_isClosed_of_finiteIndex
    (W.normalCore_isClosed (W.isClosed_of_isOpen ho)),inferInstance,?_,
      fun g hg=>W.normalCore_le hg⟩
  rw [Subgroup.index_eq_card,←IsPGroup.iff_card]
  intro y
  refine QuotientGroup.induction_on y (fun x=>⟨d+1,?_⟩)
  rw [←QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
  intro g
  rw [←conj_pow]
  change b ((g*x*g⁻¹).val^(2^(d+1)))=0
  rw [hb.pow _ (g*x*g⁻¹).property,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h : (2:Circle d)^(d+1)=0:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^(d+1))
  rw [h,zero_mul]

private def SignedZero (H:Subgroup (Γ K)) (b:Γ K→Circle d) (C:Circle d→Row m) (i:ℕ) : Prop:=
  ∃U:Subgroup H,IsOpen (U:Set H) ∧ U.Normal ∧ (∃k:ℕ,U.index=2^k) ∧
    ∀g∈U,b g.val=0 ∧ ∀j,(∀ r,(2:ℕ) • C j g.val r=0) ∧ (∀r,i ≤ r → C j g.val r=0)

variable (hm:m≠0) (hl:m≠1)
include hm hl in
private theorem lower_zero (hH:IsClosed (H:Set (Γ K))) (hc:Active H b t n e C)
    {i:ℕ} (hi:i<n) (h:SignedZero H b C (i+1)) : SignedZero H b C i:=by
  letI : CompactSpace H:=isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨U,ho,hn,hu,hz⟩:=h
  have mul (j:Circle d) (g f:H) (hg:g∈U) (hf:f∈U) :
      C j (g*f).val i=C j f.val i+C j g.val i:=by
    change C j (g.val*f.val) i=_
    rw [hc.law j g.val g.property f.val f.property,(hz g hg).1,add_zero,
      Pi.add_apply,skew_apply,sum_eq_single (0:ℕ)]
    · rw [Nat.choose_zero_right,one_smul,add_zero,geom_fixed_of_two hm hl _
        ((two_smul ℕ _).symm.trans (((hz _ hf).2 j).1 i))]
    · intro l _ hl
      rw [((hz _ hf).2 j).2 (i+l) (by omega),act_zero,smul_zero]
    intro he
    exact False.elim (he (mem_range.mpr (by omega)))
  have h₁ (j:Circle d):C j (1:H).val i=0:=by
    have z:=mul j 1 1 U.one_mem U.one_mem
    rw [one_mul,←two_smul ℕ,((hz _ U.one_mem).2 j).1] at z
    exact z
  let W:Subgroup H:={
    carrier:={g|g∈U ∧ ∀j,C j g.val i=0}
    one_mem':=⟨U.one_mem,h₁⟩
    mul_mem':=by
      rintro g f ⟨hg,eg⟩ ⟨hf,ef⟩
      exact ⟨U.mul_mem hg hf,fun j=>by rw [mul j g f hg hf,ef,eg,zero_add]⟩
    inv_mem':=by
      rintro g ⟨hg,eg⟩
      refine ⟨U.inv_mem hg,fun j=>?_⟩
      have z:=mul j g⁻¹ g (U.inv_mem hg) hg
      rw [inv_mul_cancel,h₁,eg,zero_add] at z
      exact z.symm }
  have wo:IsOpen (W:Set H):=by
    apply W.isOpen_of_mem_nhds (g:=1)
    have w (j:Circle d):Loc (fun g:H=>C j g.val i):=(hc.loc j i).pre continuous_subtype_val
    have w₁:∀ᶠ g:H in 𝓝 1,∀j,C j g.val i=C j (1:H).val i:=
      eventually_all.mpr fun j=>w j 1
    filter_upwards [ho.mem_nhds U.one_mem,w₁] with g hg eg
    exact ⟨hg,fun j=>(eg j).trans (h₁ j)⟩
  have wp (g:H) (hg:g∈U) : g^2∈W:=by
    rw [pow_two]
    exact ⟨U.mul_mem hg hg,fun j=>(mul j g g hg hg).trans
      ((two_smul ℕ _).symm.trans (((hz _ hg).2 j).1 i))⟩
  obtain ⟨ow,iw⟩:=dyadic_core U W hn hu wo wp
  refine ⟨W.normalCore,ow,inferInstance,iw,fun g hg=>?_⟩
  have hw:=W.normalCore_le hg
  refine ⟨(hz _ hw.1).1,fun j=>⟨((hz _ hw.1).2 j).1,fun r hr=>?_⟩⟩
  rcases hr.eq_or_lt with rfl|h
  · exact hw.2 j
  exact ((hz _ hw.1).2 j).2 _ h

include hm hl in
theorem zero_register (hH:IsClosed (H:Set (Γ K))) (hb:Sweep H b) (hc:Active H b t n e C) :
    ∃U:Subgroup H,IsOpen (U:Set H) ∧ U.Normal ∧ (∃k:ℕ,U.index=2^k) ∧
      ∀g∈U,b g.val=0 ∧ ∀j,C j g.val=0:=by
  induction e generalizing C with
  | zero=>
    obtain ⟨U,ho,hn,hi,hz⟩:=hb.small hH
    refine ⟨U,ho,hn,hi,fun g hg=>⟨hz g hg,fun j=>funext fun i=>?_⟩⟩
    simpa only [pow_zero,one_smul,Pi.zero_apply] using (hc.support j _ g.property).kill i
  | succ e ih=>
    have hc':Active H b t n e ((2:ℕ) • C):=by
      have w:=hc.scale 2
      refine ⟨fun j g hg=>⟨(w.support j g hg).tail,fun i=>?_⟩,w.loc,w.law,w.anti⟩
      change ((2:ℕ)^e) • ((2:ℕ) • C j g i)=0
      rw [←mul_smul,←pow_succ]
      exact (hc.support j g hg).kill i
    obtain ⟨U,ho,hn,hi,hz⟩:=ih hc'
    have hd (r:ℕ) : SignedZero H b C (n-r):=by
      induction r with
      | zero=>
        rw [tsub_zero]
        exact ⟨U,ho,hn,hi,fun g hg=>⟨(hz _ hg).1,fun j=>
          ⟨fun i=>congrFun ((hz g hg).2 j) i,(hc.support j _ g.property).tail⟩⟩⟩
      | succ r ih=>
        by_cases h:r<n
        · exact lower_zero hm hl hH hc (by omega) (by rwa [show n-(r+1)+1=n-r by omega])
        rwa [show n-(r+1)=n-r by omega]
    have h:=hd n
    rw [tsub_self] at h
    obtain ⟨V,vo,vn,vi,vz⟩:=h
    exact ⟨V,vo,vn,vi,fun g hg=>⟨(vz _ hg).1,fun j=>
      funext fun i=>((vz _ hg).2 j).2 i (Nat.zero_le _)⟩⟩

theorem joint_core (hH:IsClosed (H:Set (Γ K))) (hb:Sweep H b)
    (hd:Active H b s n e D) (C:Circle d→Row m) : Core H (joint hm hl b s n e C D):=by
  obtain ⟨U,ho,hn,hi,hz⟩:=zero_register hm hl hH hb hd
  refine ⟨U,ho,hn,hi,fun g _ f hf=>?_⟩
  unfold joint
  refine prod_eq_one fun j _=>?_
  rw [mix_prod,(hz f hf).2,map_zero]
  refine prod_eq_one fun i _=>?_
  change pairing hm hl e (C j g.val i) 0=1
  rw [pairing,Symbols.at_null]
  rfl

end DotsWeil.Clock

#print axioms DotsWeil.Clock.Sweep.small
#print axioms DotsWeil.Clock.zero_register
#print axioms DotsWeil.Clock.joint_core
end

/- Red 163 / DotsWeilCircle: static source joined before first elaboration. -/
/-! The same full tilted product at every conjugate site. No second
choice of the phase and no independent specialization of the rows. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DotsWeil.Clock
open AstraSelmer DotsCurve DotsCurve.Tower DotsCT.Bank Finset Filter Descent
open scoped Classical Topology
variable {m:ℚ} (hm:m≠0) (hl:m≠1)
variable {H:Subgroup (Γ ℚ)} {t s:Γ ℚ→ℕ} {d n e:ℕ}
variable {b:Γ ℚ→Circle d} {C D:Circle d→Row m}

theorem Sweep.at_place (hb:Sweep H b) (v:Site) (a:Γ ℚ) :
    Sweep (H.comap (twistedRes v a).toMonoidHom) (b ∘ twistedRes v a):=by
  refine ⟨hb.loc.pre (twistedRes v a).continuous,fun g hg f hf=>?_⟩
  simp only [Function.comp_apply,map_mul]
  exact hb.comp (twistedRes v a g) hg (twistedRes v a f) hf

theorem Active.at_place (hc:Active H b t n e C) (v:Site) (a:Γ ℚ) :
    Active (H.comap (twistedRes v a).toMonoidHom) (b ∘ twistedRes v a)
      (t ∘ twistedRes v a) n e (fun j=>pass v a (C j)):=by
  refine ⟨fun j g hg=>?_,fun j i g=>?_,fun j g hg f hf=>?_,fun j g hg=>?_⟩
  · have h:=hc.support j (twistedRes v a g) hg
    exact ⟨fun i hi=>by rw [pass,h.tail i hi,map_zero],
      fun i=>by rw [pass,←map_nsmul,h.kill i,map_zero]⟩
  · exact (((hc.loc j i).pre (twistedRes v a).continuous) g).mono
      fun f h=>congrArg (twistedPoint v a m) h
  · funext i
    rw [pass,map_mul,hc.law j (twistedRes v a g) hg (twistedRes v a f) hf,
      Pi.add_apply,map_add,transport]
    rfl
  · funext i
    rw [pass,hc.anti j (twistedRes v a g) hg,Pi.neg_apply,map_neg]
    rfl

theorem joint_twisted (v:Site) (a:Γ ℚ) (ht:placeMap v m≠0) (hu:placeMap v m≠1)
    (b:Γ ℚ→Circle d) (s:Γ ℚ→ℕ) (n e:ℕ) (C D:Circle d→Row m) (g f:Γ (atSite v)) :
    Units.map (twistedMap v a).toMonoidHom
      (joint hm hl b s n e C D (twistedRes v a g) (twistedRes v a f))=
      joint ht hu (b ∘ twistedRes v a) (s ∘ twistedRes v a) n e
        (fun j=>pass v a (C j)) (fun j=>pass v a (D j)) g f:=by
  rw [joint,map_prod,joint]
  exact prod_congr rfl fun j _=>mix_twisted hm hl v a ht hu s n e (C j)
    (D (j+b (twistedRes v a g))) g f

theorem joint_reciprocity {B:Site→Γ ℚ→Prop}
    (hH:IsClosed (H:Set (Γ ℚ))) (ht:Binary B H)
    (hb:Sweep H b) (hs:Dual H t s n e) (hc:Active H b t n e C) (hd:Active H b s n e D)
    (away_case:∀(v:Site) (a:Γ ℚ), ¬B v a →
      Split (H.comap (twistedRes v a).toMonoidHom) (2^e)
        (joint (show placeMap v m≠0 from fun h=>hm ((placeMap v).injective (h.trans (map_zero _).symm)))
          (show placeMap v m≠1 from fun h=>hl ((placeMap v).injective (h.trans (map_one _).symm)))
          (b ∘ twistedRes v a) (s ∘ twistedRes v a) n e
          (fun j=>pass v a (C j)) (fun j=>pass v a (D j)))) :
    Split H (2^e) (joint hm hl b s n e C D):=by
  apply binary_powers hH ht e _ (joint_cycle hm hl hb hs hc hd) (joint_core hm hl hH hb hd C)
  intro v a hv
  have hx:placeMap v m≠0:=fun h=>hm ((placeMap v).injective (h.trans (map_zero _).symm))
  have hy:placeMap v m≠1:=fun h=>hl ((placeMap v).injective (h.trans (map_one _).symm))
  simp only [joint_twisted hm hl v a hx hy]
  exact away_case v a hv

end DotsWeil.Clock
#print axioms DotsWeil.Clock.Sweep.at_place
#print axioms DotsWeil.Clock.Active.at_place
#print axioms DotsWeil.Clock.joint_twisted
#print axioms DotsWeil.Clock.joint_reciprocity
end
