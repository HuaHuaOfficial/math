import ReciprocalSums.DescentCohomology.CTWild

/-! Two finite 2-power characters of the SAME absolute odd inertia group
obey a primitive relation. No tame generator, valuation extension or
presentation of the local Galois group is required. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.TameLine
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower
open IntermediateField InfiniteGalois Ideal Filter ReciprocalSums.TameRamification
open scoped Classical Pointwise Topology

theorem balanced {A k:Type*} [CommRing A] [IsDedekindDomain A] [Field k]
    (ρ:A→+*k) {x y:A} (hx:x≠0) (hy:y≠0) :
    ∃ u v:ℕ, u.Coprime v ∧ ∃ r s:A, ρ r≠0 ∧ ρ s≠0 ∧ r*y^v=s*x^u := by
  by_cases hρ : RingHom.ker ρ=⊥
  · have hn (a:A) (ha:a≠0) : ρ a≠0 := by
      intro he
      have hm : a∈RingHom.ker ρ := he
      rw [hρ] at hm
      exact ha hm
    exact ⟨1,1,Nat.coprime_one_left _,x,y,hn _ hx,hn _ hy,by rw [pow_one,pow_one,mul_comm]⟩
  let P:=RingHom.ker ρ
  have hP : Prime P := Ideal.prime_of_isPrime hρ (RingHom.ker_isPrime ρ)
  have fac (z:A) (hz:z≠0) :
      ∃ a:ℕ, ∃ I:Ideal A, span {z}=P^a*I ∧ ¬P∣I := by
    have hne : span {z}≠(0:Ideal A) := Ideal.span_singleton_eq_bot.not.mpr hz
    obtain ⟨I,he,hi⟩ := (hP.finiteMultiplicity_iff_ne_zero.mpr hne).exists_eq_pow_mul_and_not_dvd
    exact ⟨_,I,he,hi⟩
  obtain ⟨a,I,ha,hI⟩:=fac x hx
  obtain ⟨b,J,hb,hJ⟩:=fac y hy
  obtain ⟨u,v,hc,hbu,hav⟩:=Nat.exists_coprime b a
  have h : a*u=b*v := calc
    _=(v*Nat.gcd b a)*u := congrArg (·*u) hav
    _=(u*Nat.gcd b a)*v := by ring
    _=_ := congrArg (·*v) hbu.symm
  have hxu : span {x^u}=P^(a*u)*(I : Ideal A) ^ u := by
    rw [←Ideal.span_singleton_pow,ha,mul_pow,pow_mul]
  have hyv : span {y^v}=P^(a*u)*J^v := by
    rw [←Ideal.span_singleton_pow,hb,mul_pow,h,pow_mul]
  have hzd {z:A} {W:Ideal A} (he:span {z}=P^(a*u)*W) : z∈P^(a*u) :=
    (Ideal.dvd_iff_le.mp (show P^(a*u)∣span {z} from ⟨W,he⟩)) (mem_span_singleton_self z)
  obtain ⟨r,s,hr,he⟩:=local_div_of_factor (ρ:=ρ) hxu (hzd hyv)
    (fun hd=>hI (hP.dvd_of_dvd_pow (Ideal.dvd_iff_le.mpr hd)))
  obtain ⟨t,w,ht,he'⟩:=local_div_of_factor (ρ:=ρ) hyv (hzd hxu)
    (fun hd=>hJ (hP.dvd_of_dvd_pow (Ideal.dvd_iff_le.mpr hd)))
  refine ⟨u,v,hc,r,s,hr,?_,he⟩
  intro hs
  have hh : t*r=w*s := mul_right_cancel₀ (pow_ne_zero u hx)
    (by linear_combination r*he'+w*he)
  have eq:=congrArg ρ hh
  rw [map_mul,map_mul,hs,mul_zero] at eq
  exact mul_ne_zero ht hr eq

theorem balanced_abs {k:Type} [Field k] (ρ:ZI→+*k) {x y:ZI} (hx:x≠0) (hy:y≠0) :
    ∃ u v:ℕ, u.Coprime v ∧ ∃ r s:ZI, ρ r≠0 ∧ ρ s≠0 ∧ r*y^v=s*x^u := by
  let H:=MulAction.stabilizer GI (x:AA) ⊓ MulAction.stabilizer GI (y:AA)
  have ho : IsOpen (H:Set GI) :=
    (stabilizer_isOpen_of_isIntegral (K:=ℚ) (x:AA)).inter
      (stabilizer_isOpen_of_isIntegral (K:=ℚ) (y:AA))
  obtain ⟨L,hL,hN,hg⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ AA (H:Set GI)).mp
    (ho.mem_nhds H.one_mem)
  let : NumberField L := NumberField.of_module_finite ℚ L
  let e := algebraMap (𝓞 L) ZI
  have lift (w:ZI) (hw:∀τ∈H,τ (w:AA)=w) : ∃ W:𝓞 L,e W=w := by
    have hm : (w:AA)∈L := by
      rw [←InfiniteGalois.fixedField_fixingSubgroup L]
      exact (mem_fixedField_iff _ _).mpr fun τ hτ => hw τ (hg hτ)
    let z:L:=⟨w,hm⟩
    have hz : IsIntegral ℤ z :=
      (isIntegral_algebraMap_iff (A:=L) (B:=AA)).mp w.isIntegral_coe
    exact ⟨⟨z,hz⟩,rfl⟩
  obtain ⟨X,hX⟩:=lift x (fun _ h=>h.1)
  obtain ⟨Y,hY⟩:=lift y (fun _ h=>h.2)
  obtain ⟨u,v,hc,r,s,hr,hs,he⟩:=balanced (ρ.comp e) (x:=X) (y:=Y)
    (fun h=>hx (by rw [←hX,h,map_zero])) (fun h=>hy (by rw [←hY,h,map_zero]))
  refine ⟨u,v,hc,e r,e s,hr,hs,?_⟩
  simpa only [map_mul,map_pow,hX,hY] using congrArg e he

variable {p e:ℕ} [hp:Fact p.Prime] {Q:Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) p]

def island (Q:Ideal ZI) : Subgroup GI where
  carrier:={g|InQ Q g}
  one_mem':=by intro x;rw [one_smul]
  mul_mem':=fun hx hy=>InQ.mul hx hy
  inv_mem':=fun hx=>InQ.inv hx

theorem closed_island (Q:Ideal ZI) : IsClosed (island Q:Set GI) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  change ¬∀ x, Ideal.Quotient.mk Q (g • x)=Ideal.Quotient.mk Q x at hg
  push Not at hg
  obtain ⟨x,hx⟩:=hg
  filter_upwards [integer_stable x g] with h hh
  intro hy
  rw [←hh] at hx
  exact hx (hy x)

abbrev UnitsA := (Ω ℚ)ˣ

structure Bit (Q:Ideal ZI) (e:ℕ) (A:GI→UnitsA) : Prop where
  near : Loc A
  law : ∀g h,InQ Q g→InQ Q h→A (g*h)=A g*A h
  cap : ∀g,InQ Q g→(A g)^((2:ℕ)^e)=1

omit hp in
theorem int_line {A:GI→UnitsA} (ho:¬p∣2) (ha:Bit Q e A)
    {ζ:ZI} (hζ:IsPrimitiveRoot ζ ((2:ℕ)^e)) :
    ∃ x:ZI,x≠0 ∧ ∀g,InQ Q g→∃i:ℕ,(A g).val=(ζ:AA)^i ∧ g • x=ζ^i*x := by
  let n:ℕ:=2^e
  have hn:0<n:=by unfold n;positivity
  let : NeZero n:=⟨hn.ne'⟩
  have hξ:=hζ.map_of_injective (FaithfulSMul.algebraMap_injective ZI AA)
  have hξ' : IsPrimitiveRoot (ζ:AA) n:=hξ
  choose a _ha ha' using fun g:island Q=>hξ'.eq_pow_of_pow_eq_one
    (ξ:=(A g.val).val) (by rw [←Units.val_pow_eq_pow_val];exact congrArg Units.val (ha.cap g.val g.property))
  let q (g:island Q) : ZMod n := a g
  have hm (u v:ℕ) : (u:ZMod n)=(v:ZMod n) ↔ (ζ:AA)^u=(ζ:AA)^v := by
    rw [ZMod.natCast_eq_natCast_iff]
    have h:=(hξ'.isOfFinOrder hn.ne').pow_eq_pow_iff_modEq (n:=u) (m:=v)
    rw [←hξ'.eq_orderOf] at h
    exact h.symm
  have hc : Continuous q := by
    apply continuous_iff_continuousAt.mpr
    intro g
    exact (tendsto_congr' (show (fun _ : island Q=>q g) =ᶠ[𝓝 g] q from
      (continuous_subtype_val.continuousAt.eventually (ha.near g.val)).mono fun h hh=>
      (hm _ _).mpr (by rw [ha',ha',hh]))).mp tendsto_const_nhds
  have hq (g h:island Q) : q (g*h)=q g+q h := by
    unfold q
    rw [←Nat.cast_add,hm,pow_add,ha',ha',ha',Subgroup.coe_mul,ha.law _ _ g.property h.property]
    rfl
  have hf (g:island Q) : g.val (ζ:AA)=ζ := by
    have hv : AtInertia p g.val:=⟨Q,inferInstance,inferInstance,g.property⟩
    exact congrArg (fun z:ZI=>(z:AA)) (hv.cyclotomic ho e hζ.pow_eq_one)
  obtain ⟨w,hw,hw'⟩:=TameLift.eigen (K:=ℚ) (closed_island Q) hc hq hξ'.pow_eq_one hf
  have hw'' : IsAlgebraic ℤ w :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ AA).mpr (Algebra.IsAlgebraic.isAlgebraic w)
  obtain ⟨c,hc',hc''⟩:=hw''.exists_integral_multiple
  rw [zsmul_eq_mul] at hc''
  let x:ZI:=⟨(c:AA)*w,hc''⟩
  refine ⟨x,fun h=>mul_ne_zero (Int.cast_ne_zero.mpr hc') hw
    (congrArg (fun z:ZI=>(z:AA)) h),fun g hg=>?_⟩
  let u:island Q:=⟨g,hg⟩
  refine ⟨(q u).val,?_,?_⟩
  · exact (ha' u).symm.trans ((hm _ _).mp (ZMod.natCast_zmod_val (q u)).symm)
  apply RingOfIntegers.ext
  change u.val ((c:AA)*w)=(ζ:AA)^(q u).val*((c:AA)*w)
  rw [map_mul,map_intCast,hw']
  ring

theorem together {A B:GI→UnitsA} (ho:¬p∣2) (ha:Bit Q e A) (hb:Bit Q e B) :
    ∃u v:ℕ,u.Coprime v ∧ ∀g,InQ Q g→A g^u=B g^v := by
  obtain ⟨ζ,hζ⟩:=integral_unity (show 0<(2:ℕ)^e by positivity)
  obtain ⟨x,hx,hX⟩:=int_line ho ha hζ
  obtain ⟨y,hy,hY⟩:=int_line ho hb hζ
  let k:=FractionRing (ZI ⧸ Q)
  let : CharP k p:=IsFractionRing.charP (ZI ⧸ Q) p
  let κ:=algebraMap (ZI ⧸ Q) k
  let ρ:=κ.comp (Ideal.Quotient.mk Q)
  obtain ⟨u,v,hc,r,s,hr,hs,he⟩:=balanced_abs ρ hx hy
  refine ⟨u,v,hc,fun g hg=>?_⟩
  obtain ⟨i,hi,hxi⟩:=hX g hg
  obtain ⟨j,hj,hyj⟩:=hY g hg
  have hρ (z:ZI) : ρ (g • z)=ρ z:=congrArg κ (hg z)
  have he' := congrArg (fun z:ZI=>g • z) he
  simp only [i_mul,i_pow,hxi,hyj,mul_pow,←pow_mul] at he'
  have he'' : (g • s)*ζ^(i*u)*r=(g • r)*ζ^(j*v)*s := by
    apply mul_right_cancel₀ (pow_ne_zero u hx)
    linear_combination (g • r)*ζ^(j*v)*he-r*he'
  have heq:=congrArg ρ he''
  simp only [map_mul,map_pow,hρ] at heq
  have eρ : ρ ζ^(i*u)=ρ ζ^(j*v):=
    mul_right_cancel₀ (mul_ne_zero hr hs) (by linear_combination heq)
  have hd : ¬p∣(2:ℕ)^e := fun h=>ho (hp.out.dvd_of_dvd_pow h)
  have hu:=reduce_primitive ρ (mt (CharP.cast_eq_zero_iff k p _).mp hd) hζ
  have h:=(hu.isOfFinOrder (by positivity)).pow_eq_pow_iff_modEq.mp eρ
  rw [←hu.eq_orderOf] at h
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,hi,hj,←pow_mul,←pow_mul]
  exact pow_eq_pow_of_modEq h (congrArg (fun z:ZI=>(z:AA)) hζ.pow_eq_one)

/-- The alternating part of every continuous bi-character on one actual
inertia group vanishes. There is no common denominator loss here. -/
theorem symmetric (ho:¬p∣2) {c:GI→GI→UnitsA}
    (h1:∀g,InQ Q g→Bit Q e (c g))
    (h2:∀g,InQ Q g→Bit Q e (fun x=>c x g))
    {g h:GI} (hg:InQ Q g) (hh:InQ Q h) : c g h=c h g := by
  let D (t x:GI):=c t x/c x t
  have hd (t:GI) (ht:InQ Q t) : Bit Q e (D t) := by
    have h₁:=h1 t ht
    have h₂:=h2 t ht
    refine ⟨fun x=>?_,fun x y hx hy=>?_,fun x hx=>?_⟩
    · filter_upwards [h₁.near x,h₂.near x] with y hy hy'
      exact congrArg₂ (·/·) hy hy'
    · unfold D
      rw [h₁.law x y hx hy,show c (x*y) t=c x t*c y t from h₂.law x y hx hy,mul_div_mul_comm]
    · unfold D
      rw [div_pow,h₁.cap x hx,show (c x t)^((2:ℕ)^e)=1 from h₂.cap x hx,div_one]
  obtain ⟨u,v,hc,he⟩:=together ho (hd g hg) (hd h hh)
  have hu : D g h^u=1:=by rw [he h hh];simp only [D,div_self',one_pow]
  have hv : D g h^v=1:=by
    have ht : D h g^v=1:=by rw [←he g hg];simp only [D,div_self',one_pow]
    rw [show D g h=(D h g)⁻¹ from (inv_div _ _).symm,inv_pow,ht,inv_one]
  have hn : orderOf (D g h)∣1:=by
    rw [←hc.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu) (orderOf_dvd_of_pow_eq_one hv)
  exact div_eq_one.mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hn))

end ReciprocalSums.DescentCohomology.TameLine
end
