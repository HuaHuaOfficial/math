import DotsWeilTwist

/- Red 136 / DotsWeilTrim: static source joined before first elaboration. -/
/-! Descent for one missing local component of H²(μ_{2^n}).
Concrete cochains on the WHOLE absolute group, locally constant there;
the equations only concern elements of the indicated closed subgroup.
The first lemma supplies the correction needed to take roots of
one-cochains without changing a local splitting. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace DotsWeil.Descent
open AstraSelmer DotsCurve DotsCurve.Tower Filter IntermediateField
open scoped Classical Topology

variable {F:Type} [Field F] [CharZero F]
abbrev actU (g:Γ F) := Units.map g.toRingHom.toMonoidHom
def boundary (b:Γ F→(Ω F)ˣ) (g h:Γ F) : (Ω F)ˣ :=
  b g * actU g (b h) / b (g*h)

def Cycle (H:Subgroup (Γ F)) (N:ℕ) (c:Γ F→Γ F→(Ω F)ˣ) : Prop :=
  Loc (fun p:Γ F×Γ F=>c p.1 p.2) ∧ ∀ g∈H,∀ h∈H,(c g h)^N=1 ∧
    ∀ t∈H,c g h * c (g*h) t=actU g (c h t) * c g (h*t)

def Split (H:Subgroup (Γ F)) (N:ℕ) (c:Γ F→Γ F→(Ω F)ˣ) : Prop :=
  ∃ b:Γ F→(Ω F)ˣ,Loc b ∧ ∀ g∈H,(b g)^N=1 ∧ ∀ h∈H,c g h=boundary b g h

def Core (H:Subgroup (Γ F)) (c:Γ F→Γ F→(Ω F)ˣ) : Prop :=
  ∃ U:Subgroup H, IsOpen (U:Set H) ∧ U.Normal ∧ (∃ k:ℕ,U.index=2^k) ∧
    ∀ g∈U,∀ h∈U,c g.val h.val=1

def away (D:Site→Γ ℚ→Prop) (H:Subgroup (Γ ℚ)) (N:ℕ) (c:Γ ℚ→Γ ℚ→(Ω ℚ)ˣ) : Prop :=
  ∀ (v:Site) (a:Γ ℚ),¬D v a → Split (H.comap (twistedRes v a).toMonoidHom) N
    (fun g h=>Units.map (twistedMap v a).toMonoidHom (c (twistedRes v a g) (twistedRes v a h)))

def Test (D:Site→Γ ℚ→Prop) (H:Subgroup (Γ ℚ)) (N:ℕ) : Prop :=
  ∀ c:Γ ℚ→Γ ℚ→(Ω ℚ)ˣ,Cycle H N c → Core H c → away D H N c → Split H N c

variable {H:Subgroup (Γ F)} {N:ℕ} {c:Γ F→Γ F→(Ω F)ˣ}

theorem actU_product (g h:Γ F) (x:(Ω F)ˣ) :
    actU (g*h) x=actU g (actU h x):=rfl

theorem constant_scalar (x:(Ω F)ˣ) : Loc (fun g:Γ F=>actU g x):=by
  intro g
  have hc:Tendsto (fun h:Γ F=>g⁻¹*h) (𝓝 g) (𝓝 1):=by
    have h:Continuous (fun t:Γ F=>g⁻¹*t):=by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=g)
  have stab:∀ᶠ h:Γ F in 𝓝 1,h x.val=x.val:=
    (stabilizer_isOpen_of_isIntegral (K:=F) x.val).mem_nhds
      (MulAction.stabilizer (Γ F) x.val).one_mem
  filter_upwards [hc.eventually stab] with h hh
  exact Units.ext ((show h x.val=(g*(g⁻¹*h)) x.val by rw [mul_inv_cancel_left]).trans
    (congrArg g hh))

theorem divided (hN:0<N) (x:(Ω F)ˣ) : ∃y:(Ω F)ˣ,y^N=x:=by
  obtain ⟨y,hy⟩:=IsAlgClosed.exists_pow_nat_eq x.val hN
  have h:y≠0:=by
    intro he
    rw [he,zero_pow hN.ne'] at hy
    exact x.ne_zero hy.symm
  exact ⟨Units.mk0 y h,Units.ext (by rw [Units.val_pow_eq_pow_val];exact hy)⟩

theorem fixed_two {x:(Ω F)ˣ} (hx:x^2=1) (g:Γ F) : actU g x=x:=by
  have h:x.val^2=1:=by rw [←Units.val_pow_eq_pow_val,hx];rfl
  apply Units.ext
  change g x.val=x.val
  rcases sq_eq_one_iff.mp h with e|e <;> simp [e]

theorem eigen (hH:IsClosed (H:Set (Γ F))) (b:Γ F→(Ω F)ˣ)
    (hb:Loc b) (h₂:∀g∈H,b g ^2=1)
    (hm:∀g∈H,∀h∈H,b (g*h)=b g*b h) :
    ∃x:(Ω F)ˣ,∀g∈H,actU g x=b g*x:=by
  by_cases h:∀g∈H,b g=1
  · exact ⟨1,fun g hg=>by rw [h g hg,map_one,one_mul]⟩
  push Not at h
  obtain ⟨u,hu,hne⟩:=h
  have h₁:b 1=1:=by
    apply mul_left_cancel (a:=b 1)
    rw [←hm 1 H.one_mem 1 H.one_mem,one_mul,mul_one]
  let S : Subgroup (Γ F) := {
    carrier := {g|g∈H ∧ b g=1}
    one_mem' := ⟨H.one_mem,h₁⟩
    mul_mem' := by
      rintro g h ⟨hg,eg⟩ ⟨hh,eh⟩
      exact ⟨H.mul_mem hg hh,by rw [hm g hg h hh,eg,eh,one_mul]⟩
    inv_mem' := by
      rintro g ⟨hg,eg⟩
      have e:=hm g⁻¹ (H.inv_mem hg) g hg
      rw [inv_mul_cancel,h₁,eg,mul_one] at e
      exact ⟨H.inv_mem hg,e.symm⟩ }
  have hs:IsClosed (S:Set (Γ F)):=by
    refine hH.inter (show IsClosed {g|b g=1} from ?_)
    rw [←isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro g hg
    filter_upwards [hb g] with t ht
    change b t≠1
    rwa [ht]
  let K : ClosedSubgroup (Γ F):=⟨S,hs⟩
  have hn : u ∉ (fixedField K.toSubgroup).fixingSubgroup:=by
    rw [InfiniteGalois.fixingSubgroup_fixedField K]
    exact fun h=>hne h.2
  rw [IntermediateField.mem_fixingSubgroup_iff] at hn
  push Not at hn
  obtain ⟨z,hz,he⟩:=hn
  have hf (g:Γ F) (hg:g∈H) (eg:b g=1):g z=z:=
    (IntermediateField.mem_fixedField_iff K.toSubgroup z).mp hz g ⟨hg,eg⟩
  have same (g t:Γ F) (hg:g∈H) (ht:t∈H) (e:b g=b t):g z=t z:=by
    have h:b (t⁻¹*g)=1:=by
      rw [hm _ (H.inv_mem ht) _ hg,e,←hm _ (H.inv_mem ht) _ ht,inv_mul_cancel,h₁]
    have d:=hf _ (H.mul_mem (H.inv_mem ht) hg) h
    simpa only [←AlgEquiv.mul_apply,mul_inv_cancel_left] using congrArg t d
  refine ⟨Units.mk0 (u z-z) (sub_ne_zero.mpr he),fun g hg=>Units.ext ?_⟩
  change g (u z-z)=(b g).val*(u z-z)
  rw [map_sub,←AlgEquiv.mul_apply]
  have alt (t:Γ F) (ht:t∈H) (e:b t≠1):(b t).val= -1:=by
    have d:(b t).val^2=1:=by rw [←Units.val_pow_eq_pow_val,h₂ t ht];rfl
    exact (sq_eq_one_iff.mp d).resolve_left (fun a=>e (Units.ext a))
  by_cases hg₁:b g=1
  · rw [same (g*u) u (H.mul_mem hg hu) hu (by rw [hm g hg u hu,hg₁,one_mul]),
        hf g hg hg₁,hg₁,Units.val_one,one_mul]
  have e:b g=b u:=Units.ext ((alt g hg hg₁).trans (alt u hu hne).symm)
  have hu':b (g*u)=1:=by rw [hm g hg u hu,e,←pow_two,h₂ u hu]
  rw [hf _ (H.mul_mem hg hu) hu',same g u hg hu e,alt g hg hg₁]
  ring

/-- A split μ_(2N)-cochain whose boundary lands in μ_N splits in μ_N.
Correct the primitive by a 1-coboundary, not by taking arbitrary roots. -/
theorem trim (hH:IsClosed (H:Set (Γ F))) (hN:0<N)
    (hc:∀g∈H,∀h∈H,c g h^N=1) (hs:Split H (N*2) c) :
    Split H N c:=by
  obtain ⟨b,hb,hd⟩:=hs
  have h₂ (g:Γ F) (hg:g∈H):(b g^N)^2=1:=by rw [←pow_mul];exact (hd g hg).1
  obtain ⟨x,hx⟩:=eigen hH (fun g=>b g^N)
    (fun g=>(hb g).mono fun t ht=>congrArg (fun y:(Ω F)ˣ=>y^N) ht)
    h₂ (by
      intro g hg h hh
      have e:=hc g hg h hh
      rw [(hd g hg).2 h hh,boundary,div_pow,mul_pow,←map_pow,fixed_two (h₂ h hh)] at e
      exact (div_eq_one.mp e).symm)
  obtain ⟨y,hy⟩:=divided hN x
  refine ⟨fun g=>b g * y / actU g y,?_,fun g hg=>⟨?_,fun h hh=>?_⟩⟩
  · intro g
    filter_upwards [hb g,constant_scalar y g] with h he hf
    rw [he,hf]
  · rw [div_pow,mul_pow,←map_pow,hy,hx g hg,div_eq_one]
  · rw [(hd g hg).2 h hh,boundary,boundary,map_div,map_mul,actU_product]
    rw [div_mul_div_comm,div_div_eq_mul_div,div_mul_eq_mul_div,div_div,
        div_eq_div_iff_mul_eq_mul]
    ac_rfl

#print axioms DotsWeil.Descent.eigen
#print axioms DotsWeil.Descent.trim
end DotsWeil.Descent
end

/- Red 137 / DotsWeilCore: static source joined before first elaboration. -/
/-! A normalized root of a 1-cochain splitting the top quadratic
power leaves a smaller cycle. On an open normal pro-2-level subgroup
where the original cycle was 1, that primitive is a quadratic character.
Its kernel need not be normal in H. The normal core still has 2-power
index, by a direct exponent bound valid for every conjugate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsWeil.Descent
open AstraSelmer DotsCurve.Tower Filter
open scoped Classical Topology

variable {F:Type} [Field F] [CharZero F] {H:Subgroup (Γ F)}
variable {N:ℕ} {c:Γ F→Γ F→(Ω F)ˣ} {t b:Γ F→(Ω F)ˣ}

theorem dyadic_core {G:Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (U W:Subgroup G) (hn:U.Normal) (hi:∃ k:ℕ,U.index=2^k)
    (ho:IsOpen (W:Set G)) (hm:∀ g∈U,g^2∈W) :
    IsOpen (W.normalCore:Set G) ∧ ∃ k:ℕ,W.normalCore.index=2^k:=by
  letI : Finite (G ⧸ W):=W.quotient_finite_of_isOpen ho
  letI : W.FiniteIndex:=W.finiteIndex_of_finite_quotient
  refine ⟨W.normalCore.isOpen_of_isClosed_of_finiteIndex
    (W.normalCore_isClosed (W.isClosed_of_isOpen ho)),?_⟩
  obtain ⟨k,hk⟩:=hi
  rw [Subgroup.index_eq_card,←IsPGroup.iff_card]
  intro y
  refine QuotientGroup.induction_on y (fun x=>⟨k+1,?_⟩)
  rw [←QuotientGroup.mk_pow,QuotientGroup.eq_one_iff,pow_succ,pow_mul,←hk]
  intro g
  have h:=hm _ (hn.conj_mem (x^U.index) (U.pow_index_mem x) g)
  rwa [conj_pow] at h

theorem rooted (hN:0<N) (ht:Loc t) :
    ∃b:Γ F→(Ω F)ˣ,Loc b ∧ (∀g,b g^N=t g) ∧ (∀g,t g=1→b g=1):=by
  have root (x:(Ω F)ˣ) : ∃y:(Ω F)ˣ,y^N=x ∧ (x=1→y=1):=by
    by_cases h:x=1
    · exact ⟨1,by rw [one_pow,h],fun _=>rfl⟩
    obtain ⟨y,hy⟩:=divided hN x
    exact ⟨y,hy,fun e=>False.elim (h e)⟩
  choose f hf hg using root
  exact ⟨fun g=>f (t g),fun g=>(ht g).mono fun _ e=>congrArg f e,
    fun g=>hf _,fun g=>hg _⟩

theorem core_step (hH:IsClosed (H:Set (Γ F))) (hc:Core H c)
    (ht:Loc t) (hs:∀g∈H,t g^2=1 ∧ ∀h∈H,c g h^N=boundary t g h)
    (hb:∀g,t g=1→b g=1) : Core H (fun g h=>c g h/boundary b g h):=by
  letI : CompactSpace H:=isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨U,hu,hn,hi,h⟩:=hc
  have mul (g j:H) (hg:g∈U) (hj:j∈U) :
      t (g*j).val=t g.val*t j.val:=by
    have he:=(hs g.val g.property).2 j.val j.property
    rw [h g hg j hj,one_pow,boundary,fixed_two (hs j.val j.property).1] at he
    exact (div_eq_one.mp he.symm).symm
  have h₁:t (1:H).val=1:=by
    have e:=mul 1 1 U.one_mem U.one_mem
    rw [one_mul] at e
    exact (mul_left_cancel (show t (1:H).val*t (1:H).val=t (1:H).val*1 by
      rw [mul_one];exact e.symm))
  let W:Subgroup H:={
    carrier:={g|g∈U ∧ t g.val=1}
    one_mem':=⟨U.one_mem,h₁⟩
    mul_mem':=by
      rintro g j ⟨hg,eg⟩ ⟨hj,ej⟩
      exact ⟨U.mul_mem hg hj,by rw [mul g j hg hj,eg,ej,one_mul]⟩
    inv_mem':=by
      rintro g ⟨hg,eg⟩
      have e:=mul g⁻¹ g (U.inv_mem hg) hg
      rw [inv_mul_cancel,h₁,eg,mul_one] at e
      exact ⟨U.inv_mem hg,e.symm⟩ }
  have wo:IsOpen (W:Set H):=by
    apply W.isOpen_of_mem_nhds (g:=1)
    have e : Loc (fun g:H=>t g.val):=ht.pre continuous_subtype_val
    filter_upwards [hu.mem_nhds U.one_mem,e 1] with g hg eg
    exact ⟨hg,eg.trans h₁⟩
  have wp (g:H) (hg:g∈U) : g^2∈W:=by
    rw [pow_two]
    exact ⟨U.mul_mem hg hg,by rw [mul g g hg hg,←pow_two,(hs g.val g.property).1]⟩
  obtain ⟨ho,hk⟩:=dyadic_core U W hn hi wo wp
  refine ⟨W.normalCore,ho,inferInstance,hk,fun g hg j hj=>?_⟩
  have e (x:H) (hx:x∈W) : b x.val=1:=hb x.val hx.2
  have h₁:=W.normalCore_le hg
  have h₂:=W.normalCore_le hj
  change c g.val j.val/boundary b g.val j.val=1
  rw [h g h₁.1 j h₂.1,boundary,e g h₁,e j h₂,map_one]
  change 1/(1*1/b (g*j).val)=1
  rw [e _ (W.mul_mem h₁ h₂),one_mul,div_one,div_one]

#print axioms DotsWeil.Descent.dyadic_core
#print axioms DotsWeil.Descent.rooted
#print axioms DotsWeil.Descent.core_step
end DotsWeil.Descent
end

/- Red 138 / DotsWeilRaise: static source joined before first elaboration. -/
/-! Quadratic descent of the explicit cocycle, not just its values.
All local twists use the same chosen lift b of the global primitive t. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace DotsWeil.Descent
open AstraSelmer DotsCurve DotsCurve.Tower Filter
open scoped Classical Topology

section
variable {F:Type} [Field F] [CharZero F] {H:Subgroup (Γ F)}
variable {N:ℕ} {c:Γ F→Γ F→(Ω F)ˣ} {t b:Γ F→(Ω F)ˣ}

theorem d_pow (b:Γ F→(Ω F)ˣ) (N:ℕ) (g h:Γ F) :
    boundary b g h ^ N=boundary (fun a=>b a^N) g h:=by
  rw [boundary,boundary,div_pow,mul_pow,map_pow]

theorem d_div (b t:Γ F→(Ω F)ˣ) (g h:Γ F) :
    boundary (fun a=>b a/t a) g h=boundary b g h/boundary t g h:=by
  rw [boundary,boundary,boundary,map_div,div_mul_div_comm,div_div_div_comm]

theorem d_mul (b t:Γ F→(Ω F)ˣ) (g h:Γ F) :
    boundary (fun a=>b a*t a) g h=boundary b g h*boundary t g h:=by
  rw [boundary,boundary,boundary,map_mul,div_mul_div_comm]
  congr 1
  ac_rfl

theorem d_cycle (b:Γ F→(Ω F)ˣ) (g h u:Γ F) :
    boundary b g h * boundary b (g*h) u = actU g (boundary b h u)*boundary b g (h*u):=by
  unfold boundary
  rw [actU_product,map_div,map_mul,mul_assoc g h u,div_mul_div_comm,
    div_mul_div_comm,div_eq_div_iff_mul_eq_mul]
  ac_rfl

theorem d_loc (hb:Loc b) : Loc (fun p:Γ F×Γ F=>boundary b p.1 p.2):=by
  rintro ⟨g,h⟩
  have h₁:Tendsto (Prod.fst:Γ F×Γ F→Γ F) (𝓝 (g,h)) (𝓝 g):=continuous_fst.tendsto _
  have h₂:Tendsto (Prod.snd:Γ F×Γ F→Γ F) (𝓝 (g,h)) (𝓝 h):=continuous_snd.tendsto _
  have h₃:Tendsto (fun p:Γ F×Γ F=>p.1*p.2) (𝓝 (g,h)) (𝓝 (g*h)):=
    continuous_mul.tendsto _
  filter_upwards [h₁.eventually (hb g),h₂.eventually (hb h),h₃.eventually (hb (g*h)),
    h₁.eventually (constant_scalar (b h) g)] with p e₁ e₂ e₃ e₄
  change boundary b p.1 p.2=boundary b g h
  rw [boundary,boundary,e₁,e₂,e₃,e₄]

theorem top_cycle (hc:Cycle H (N*2) c) : Cycle H 2 (fun g h=>c g h ^ N):=by
  refine ⟨fun p=>(hc.1 p).mono fun q e=>congrArg (fun x:(Ω F)ˣ=>x^N) e,
    fun g hg h hh=>⟨by rw [←pow_mul];exact (hc.2 g hg h hh).1,fun u hu=>?_⟩⟩
  rw [←mul_pow,(hc.2 g hg h hh).2 u hu,mul_pow,map_pow]

theorem top_split (hs:Split H (N*2) c) : Split H 2 (fun g h=>c g h ^ N):=by
  obtain ⟨b,hb,he⟩:=hs
  exact ⟨fun g=>b g^N,fun g=>(hb g).mono fun j e=>congrArg (fun x:(Ω F)ˣ=>x^N) e,
    fun g hg=>⟨by rw [←pow_mul];exact (he g hg).1, fun h hh=>by
        change c g h^N=_
        rw [(he g hg).2 h hh,d_pow]⟩⟩

theorem top_core (N:ℕ) (h:Core H c) : Core H (fun g j=>c g j ^ N):=by
  obtain ⟨U,ho,hn,hi,he⟩:=h
  exact ⟨U,ho,hn,hi,fun g hg j hj=>by change c g.val j.val^N=1; rw [he g hg j hj,one_pow]⟩

theorem reduced (hc:Cycle H (N*2) c) (hb:Loc b)
    (ht:∀g,b g^N=t g)
    (hs:∀g∈H,t g^2=1 ∧ ∀h∈H,c g h^N=boundary t g h) :
    Cycle H N (fun g h=>c g h/boundary b g h):=by
  refine ⟨?_,fun g hg h hh=>⟨?_,fun u hu=>?_⟩⟩
  · intro p
    filter_upwards [hc.1 p,d_loc hb p] with q f e
    rw [f,e]
  · rw [div_pow,d_pow,show (fun a=>b a^N)=t from funext ht,
      (hs g hg).2 h hh,div_eq_one]
  · rw [map_div,div_mul_div_comm,div_mul_div_comm,(hc.2 g hg h hh).2 u hu,d_cycle]

theorem split_difference (hc:Split H (N*2) c) (hb:Loc b) (ht:∀g∈H,b g^(N*2)=1) :
    Split H (N*2) (fun g h=>c g h/boundary b g h):=by
  obtain ⟨s,hs,he⟩:=hc
  refine ⟨fun g=>s g/b g,?_,fun g hg=>⟨?_,fun h hh=>?_⟩⟩
  · intro g
    filter_upwards [hs g,hb g] with j ej hj
    rw [ej,hj]
  · rw [div_pow,(he g hg).1,ht g hg,div_one]
  · change c g h/boundary b g h=_
    rw [d_div,(he g hg).2 h hh]

theorem restore (hc:Split H N (fun g h=>c g h/boundary b g h))
    (hb:Loc b) (ht:∀g∈H,b g^(N*2)=1) : Split H (N*2) c:=by
  obtain ⟨s,hs,he⟩:=hc
  refine ⟨fun g=>s g*b g,?_,fun g hg=>⟨?_,fun h hh=>?_⟩⟩
  · intro g
    filter_upwards [hs g,hb g] with j ej hj
    rw [ej,hj]
  · rw [mul_pow,ht g hg,pow_mul,(he g hg).1,one_pow,one_mul]
  · rw [d_mul,←(he g hg).2 h hh,div_mul_cancel]
end

variable {D:Site→Γ ℚ→Prop} {H:Subgroup (Γ ℚ)} {N:ℕ}
variable {c:Γ ℚ→Γ ℚ→(Ω ℚ)ˣ} {b:Γ ℚ→(Ω ℚ)ˣ}

theorem top_away (h:away D H (N*2) c) : away D H 2 (fun g j=>c g j^N):=by
  intro v a hv
  simp only [map_pow]
  exact top_split (h v a hv)

theorem reduce_away (hH:IsClosed (H:Set (Γ ℚ))) (hN:0<N)
    (hc:Cycle H N (fun g h=>c g h/boundary b g h))
    (ha:away D H (N*2) c) (hb:Loc b)
    (ht:∀g∈H,b g^(N*2)=1) : away D H N (fun g h=>c g h/boundary b g h):=by
  intro v a hv
  let f:=twistedRes v a
  let e:=Units.map (twistedMap v a).toMonoidHom
  let L:=H.comap f.toMonoidHom
  let u (g:Γ (atSite v)):=e (b (f g))
  have hu:Loc u:=fun g=>((hb.pre f.continuous) g).mono fun j h=>congrArg e h
  have eu (g:Γ (atSite v)) (hg:g∈L):u g^(N*2)=1:=by
    rw [show u g=e (b (f g)) from rfl,←map_pow,ht (f g) hg,map_one]
  have mf (g:Γ (atSite v)) (x:(Ω ℚ)ˣ) :
      e (actU (f g) x)=actU g (e x):=Units.ext (twisted_scalar v a g x.val)
  apply trim (H:=L) (hH.preimage f.continuous) hN
  · intro g hg j hj
    change e (c (f g) (f j)/boundary b (f g) (f j))^N=1
    rw [←map_pow,(hc.2 (f g) hg (f j) hj).1,map_one]
  have equal : (fun g j=>e (c (f g) (f j)/boundary b (f g) (f j)))=
      (fun g j=>e (c (f g) (f j))/boundary u g j):=by
    funext g j
    rw [map_div,boundary,boundary,map_div,map_mul,mf,←map_mul f]
  change Split L (N*2) (fun g j=>e (c (f g) (f j)/boundary b (f g) (f j)))
  rw [equal]
  exact split_difference (ha v a hv) hu eu

theorem raise_levels (hH:IsClosed (H:Set (Γ ℚ))) (h:Test D H 2) (n:ℕ) :
    Test D H (2^n):=by
  induction n with
  | zero=>
    intro c hc _ _
    refine ⟨fun _=>1,fun _=>Eventually.of_forall fun _=>rfl,fun g hg=>⟨one_pow _,fun j hj=>?_⟩⟩
    simpa [boundary] using (hc.2 g hg j hj).1
  | succ n ih=>
    rw [pow_succ]
    intro c hc hp ha
    have hn:0<(2:ℕ)^n:=by positivity
    obtain ⟨t,ht,hs⟩:=h _ (top_cycle hc) (top_core _ hp) (top_away ha)
    obtain ⟨b,hb,he,hu⟩:=rooted hn ht
    have hh (g:Γ ℚ) (hg:g∈H) : b g ^ (2^n*2:ℕ)=1:=by
      rw [pow_mul,he,(hs g hg).1]
    have hr:=reduced hc hb he hs
    exact restore (ih _ hr (core_step hH hp ht hs hu) (reduce_away hH hn hr ha hb hh)) hb hh

#print axioms DotsWeil.Descent.d_cycle
#print axioms DotsWeil.Descent.reduced
#print axioms DotsWeil.Descent.reduce_away
#print axioms DotsWeil.Descent.raise_levels
end DotsWeil.Descent
end
