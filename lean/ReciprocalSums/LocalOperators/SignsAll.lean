import ReciprocalSums.LocalOperators.Placed
import ReciprocalSums.CMForms.CMExclude
import ReciprocalSums.DescentCohomology.CTScalar
import ReciprocalSums.RayClassGroups.Inertia
import ReciprocalSums.RayClassGroups.Move

/-! Single roots for all outside inertias, even when the
ambient splitting function is not itself an additive character. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IsDedekindDomain Ideal IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Arithmetic.Scalar ReciprocalSums.TameSymbols Filter ReciprocalSums.DescentCohomology.Support
open ReciprocalSums.ResidualRepresentations ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.First
open Multiplicative
open scoped Pointwise Classical Topology

variable {L:Type} [Field L] {K : IntermediateField ℚ AA} [NumberField K]
  {i:AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup} {r:ℕ} {F : K →+* ℚ_[2]} {S : Finset ℕ}


structure Braked (ρ:Γ K→*K.fixingSubgroup) (r:ℕ) (S:Finset ℕ)
    (f:Γ K→ZMod 2) :Prop where
  near : Loc f
  one : f 1=0
  both : ∀ x∈outside ρ r S,∀ y,f (x*y)=f x+f y ∧ f (y*x)=f y+f x

variable {b b':Γ K→ZMod 2}
omit [NumberField K] in
theorem Braked.sub (h:Braked ρ r S b) (h':Braked ρ r S b') :
    Braked ρ r S (b-b') := by
  refine ⟨?_,by simp [h.one,h'.one],?_⟩
  · intro g
    filter_upwards [h.near g,h'.near g] with x he he'
    exact congrArg₂ (·-·) he he'
  intro x hx y
  simp only [Pi.sub_apply,(h.both _ hx y).1,(h.both _ hx y).2,
    (h'.both _ hx y).1,(h'.both _ hx y).2]
  constructor <;> abel

omit [NumberField K] in
theorem braked {c:Γ K→Γ K→ZMod 2} (hc:Two (placed (outside ρ r S) F) (binary K) c)
    (hb:Loc b) (he:delta (binary K) b=c) : Braked ρ r S b:=by
  subst c
  refine ⟨hb,?_,?_⟩
  · have h:b 1 + b 1 - b (1*1)=0:=hc.strict 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    simpa using h
  intro x hx y
  have h:=hc.inert x (Or.inl hx) y
  exact ⟨(sub_eq_zero.mp h.1).symm,(sub_eq_zero.mp h.2).symm⟩

def Singing (ρ:Γ K→*K.fixingSubgroup) (r:ℕ) (S:Finset ℕ)
    (b:Γ K→ZMod 2) (z:AA) : Prop :=
  z≠0 ∧ ∀ σ∈outside ρ r S,(ρ σ).val z=sgnB ℚ (b σ)*z

omit [NumberField K] in
theorem Braked.sings (h:Braked ρ r S b) (he:Intertwines i ρ) : ∃z:AA,Singing ρ r S b z:=by
  let V:Subgroup (Γ K):={
    carrier:={s|∀t,b (s*t)=b s+b t}
    one_mem':=by intro t;rw [one_mul,h.one,zero_add]
    mul_mem':=by intro s t hs ht j;rw [mul_assoc,hs,ht,hs,add_assoc]
    inv_mem':=by
      intro s hs t
      apply add_left_cancel (a:=b s)
      rw [←hs,mul_inv_cancel_left,←add_assoc,←hs,mul_inv_cancel,h.one,zero_add] }
  have op:IsOpen {p:Γ K×Γ K | b (p.1*p.2)=b p.1+b p.2}:=by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    change b (p.1*p.2)=b p.1+b p.2 at hp
    filter_upwards [h.near.pre continuous_fst p,
      h.near.pre continuous_snd p,h.near.pre continuous_mul p]
      with q h₁ h₂ h₃
    change b q.1=b p.1 at h₁
    change b q.2=b p.2 at h₂
    change b (q.1*q.2)=b (p.1*p.2) at h₃
    exact h₃.trans (hp.trans (congrArg₂ (·+·) h₁ h₂).symm)
  obtain ⟨B,L,hb,_,hB,hL,hBL⟩:=generalized_tube_lemma
    (isCompact_singleton (x:=(1:Γ K))) (isCompact_univ (X:=Γ K)) op
    (by rintro ⟨x,y⟩ ⟨hx,_⟩;change x=1 at hx;subst x;change b (1*y)=b 1+b y;rw [one_mul,h.one,zero_add])
  have ho:IsOpen (V:Set (Γ K)):=V.isOpen_of_mem_nhds (g:=1)
    (Filter.mem_of_superset (hb.mem_nhds (hB rfl)) fun x hx y=>
      hBL (show (x,y)∈B ×ˢ L from ⟨hx,hL trivial⟩))
  obtain ⟨x,hx,heig⟩:=char_eigen ho (q:=b) ⟨h.near,fun _ hg y _=>hg y⟩
  refine ⟨i.symm x,(map_ne_zero_iff _ i.symm.injective).mpr hx,?_⟩
  intro σ hσ
  have hv:σ∈V:=fun y=>(h.both _ hσ y).1
  apply i.injective
  rw [he,map_mul,i.apply_symm_apply,heig σ hv]
  unfold sgnB
  split <;> simp

omit [NumberField K] in
theorem Braked.conj (h:Braked ρ r S b) {σ:Γ K} (hσ:σ∈outside ρ r S) (τ:Γ K) :
    τ*σ*τ⁻¹∈outside ρ r S ∧ b (τ*σ*τ⁻¹)=b σ := by
  have hq:τ*σ*τ⁻¹∈outside ρ r S:=by
    refine ⟨away_conj (N:=r) hσ.1 τ,?_⟩
    intro p hp he
    apply hσ.2 _ hp
    have ht:=at_conj he (ρ τ).val⁻¹
    simpa only [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv,
      inv_inv,mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using ht
  refine ⟨hq,?_⟩
  have g:=(h.both _ hq τ).1
  rw [inv_mul_cancel_right,(h.both _ hσ τ).2,add_comm (b τ)] at g
  exact add_right_cancel g.symm

omit [NumberField K] in
theorem Singing.zero {z:AA} (hz:Singing ρ r S b z) {σ:Γ K} (hσ:σ∈outside ρ r S)
    (hg:(ρ σ).val z=z) : b σ=0:=by
  apply sgnB_inj (k:=ℚ)
  apply mul_right_cancel₀ hz.1
  rw [←hz.2 _ hσ,hg]
  simp [sgnB]

omit [NumberField K] in
theorem outside_grow (ρ:Γ K→*K.fixingSubgroup) (r d:ℕ) (S:Finset ℕ) :
    outside ρ (r*d) S ⊆ outside ρ r S := by
  rintro σ ⟨⟨Q,hQ,hp,hg⟩,hx⟩
  refine ⟨⟨Q,hQ,?_,hg⟩,hx⟩
  rw [Nat.cast_mul,←mul_assoc] at hp
  exact fun h=>hp (Q.mul_mem_right _ h)

theorem Braked.finite_noise (h:Braked ρ r S b) (he:Intertwines i ρ) :
    ∃d:ℕ,d≠0 ∧ ∀σ∈outside ρ (r*d) S,b σ=0 := by
  obtain ⟨z,hz⟩:=h.sings he
  obtain ⟨B,hB⟩:=ReciprocalSums.EllipticCurves.CM.finite_inertia_at z
  refine ⟨Nat.factorial B,(Nat.factorial_pos _).ne',?_⟩
  intro σ hσ
  apply hz.zero (outside_grow _ _ _ _ hσ)
  obtain ⟨⟨Q,hQ,hp,hg⟩,_⟩:=hσ
  by_cases hc:Q=⊥
  · subst Q
    rw [Wires.zero_prime hg]
    rfl
  obtain ⟨p,hpr,hpq⟩:=Wires.downstairs hc
  have hh:B<p:=by
    by_contra! hle
    obtain ⟨d,hd⟩:=Nat.dvd_factorial hpr.pos hle
    apply hp
    rw [hd,Nat.cast_mul,Nat.cast_mul]
    exact Q.mul_mem_left _ (Q.mul_mem_left _ (Q.mul_mem_right _ hpq))
  have :CharP (ZI ⧸ Q) p:=prime_char hpr hpq
  let k:=FractionRing (ZI ⧸ Q)
  have :CharP k p:=charP_of_injective_ringHom (IsFractionRing.injective (ZI ⧸ Q) k) p
  exact hB p hh k ((algebraMap (ZI ⧸ Q) k).comp (Ideal.Quotient.mk Q)) _
    (fun a=>congrArg (algebraMap (ZI ⧸ Q) k) (hg a))

end ReciprocalSums.DescentCohomology.Repair
end

/-! For one place above an odd prime the inertia
restriction of a braked function has at most one bit. A common finite
field containing the two squares suffices; the inertia groups need not
first be identified with those of a new tower. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IsDedekindDomain Ideal IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Arithmetic.Scalar ReciprocalSums.TameSymbols Filter ReciprocalSums.DescentCohomology.Support
open ReciprocalSums.ResidualRepresentations ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.First
open Multiplicative
open scoped Pointwise Classical Topology

variable {L:Type} [Field L] {K : IntermediateField ℚ AA} [NumberField K]
  {i:AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup} {r:ℕ} {F : K →+* ℚ_[2]} {S : Finset ℕ}


variable {x y:AA} {b b':Γ K→ZMod 2} {Q:Ideal ZI} [Q.IsPrime]

omit [NumberField K] in
theorem Singing.fixed (hx:Singing ρ r S b x) (hy:Singing ρ r S b' y)
    {g:Γ K} (hg:g∈outside ρ r S) :
    (ρ g).val∈(IntermediateField.adjoin ℚ ({x^2,y^2}:Set AA)).fixingSubgroup:=by
  apply (mem_fixingSubgroup_iff _ _).mpr
  intro z hz
  induction hz using IntermediateField.adjoin_induction with
  | mem z h =>
    rcases h with h|h
    · change z=x^2 at h
      rw [h,map_pow,hx.2 _ hg,mul_pow,sgnB_sq,one_mul]
    change z=y^2 at h
    rw [h,map_pow,hy.2 _ hg,mul_pow,sgnB_sq,one_mul]
  | algebraMap z => exact (ρ g).val.commutes z
  | add u v _ _ hu hv =>rw [map_add,hu,hv]
  | inv u _ hu =>rw [map_inv₀,hu]
  | mul u v _ _ hu hv =>rw [map_mul,hu,hv]

omit [NumberField K] in
theorem Singing.mul (hx:Singing ρ r S b x) (hy:Singing ρ r S b' y) :
    Singing ρ r S (b+b') (x*y):=by
  refine ⟨mul_ne_zero hx.1 hy.1,fun g hg=>?_⟩
  rw [map_mul,hx.2 _ hg,hy.2 _ hg,Pi.add_apply,sgnB_add]
  ring

theorem Singing.one_slot (hx:Singing ρ r S b x) (hy:Singing ρ r S b' y)
    (h₂:(2:ZI)∉Q) (hc:Q≠⊥) {g t:Γ K} (hg:g∈outside ρ r S) (ht:t∈outside ρ r S)
    (ha:InQ Q (ρ g).val) (hb:InQ Q (ρ t).val)
    (hn:b g≠0) (hn':b' t≠0) : b' g≠0 := by
  let L:=IntermediateField.adjoin ℚ ({x^2,y^2}:Set AA)
  have :FiniteDimensional ℚ L:=finiteDimensional_adjoin
    (fun z hz=>Algebra.IsIntegral.isIntegral z)
  have :NumberField L:=NumberField.of_module_finite ℚ L
  have ex:x^2∈L:=IntermediateField.subset_adjoin _ _ (by simp)
  have ey:y^2∈L:=IntermediateField.subset_adjoin _ _ (by simp)
  have hu:(⟨x^2,ex⟩:L)≠0:=fun e=>pow_ne_zero 2 hx.1 (congrArg (fun z:L=>(z:AA)) e)
  have hv:(⟨y^2,ey⟩:L)≠0:=fun e=>pow_ne_zero 2 hy.1 (congrArg (fun z:L=>(z:AA)) e)
  let u:=Units.mk0 _ hu
  let v:=Units.mk0 _ hv
  have hu':x^2=((u:L):AA):=rfl
  have hv':y^2=((v:L):AA):=rfl
  obtain ⟨p,hpr,hpq⟩:=Wires.downstairs hc
  have hp' : (p:𝓞 L)∈Q.under (𝓞 L) := by
    rw [mem_under,map_natCast]
    exact hpq
  let w:Place L:=⟨Q.under (𝓞 L),inferInstance,by
    intro he
    rw [he,Ideal.mem_bot] at hp'
    exact (Nat.cast_ne_zero.mpr hpr.ne_zero : (p:𝓞 L)≠0) hp'⟩
  have h₁:((w.valuationOfNeZero u).toAdd:ZMod 2)≠0:=fun e=>
    hn (hx.zero hg (fixed_even h₂ ha (hx.fixed hy hg) (w:=w) rfl
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp e) hu'))
  have h₂':((w.valuationOfNeZero v).toAdd:ZMod 2)≠0:=fun e=>
    hn' (hy.zero ht (fixed_even h₂ hb (hx.fixed hy ht) (w:=w) rfl
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp e) hv'))
  have hh:(2:ℤ)∣(w.valuationOfNeZero (u*v)).toAdd:=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    rw [map_mul,toAdd_mul,Int.cast_add]
    exact (by decide : ∀ a b:ZMod 2,a≠0→b≠0→a+b=0) _ _ h₁ h₂'
  have h:=(hx.mul hy).zero hg (fixed_even h₂ ha (hx.fixed hy hg) (w:=w) rfl hh
    (by rw [mul_pow,hu',hv'];rfl))
  intro e
  exact hn (by simpa [e] using h)

open MulAction in
theorem common_prime {P:Ideal ZI} [P.IsPrime] {w:Place K} (he:Intertwines i ρ)
    (hp:P.under (𝓞 K)=w.asIdeal) (hq:Q.under (𝓞 K)=w.asIdeal) :
    ∃u:Γ K,(ρ u).val • P=Q := by
  let : TopologicalSpace ZI := ⊥
  let : DiscreteTopology ZI := ⟨rfl⟩
  let : ContinuousSMul GI ZI := integer_continuous
  let H:=K.fixingSubgroup
  let A:=FixedPoints.subalgebra ℤ ZI H
  have hh:Q.under A=P.under A:=by
    ext x
    rw [mem_under,mem_under]
    change x.val∈Q ↔ x.val∈P
    obtain ⟨v,hv⟩:=fixed_integer (L:=K) x.val x.property
    rw [←hv,←mem_under,←mem_under,hp,hq]
  have :CompactSpace H:=isCompact_iff_compactSpace.mp
    ((InfiniteGalois.fixingSubgroup_isClosed K).isCompact)
  obtain ⟨g,hg⟩:=Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G:=H) P Q hh.symm
  obtain ⟨u,rfl⟩:=he.bijective.2 g
  exact ⟨u,hg.symm⟩

def Audible (ρ:Γ K→*K.fixingSubgroup) (r:ℕ) (S:Finset ℕ)
    (w:Place K) (σ:Γ K):Prop:=
  σ∈outside ρ r S ∧ ∃P:Ideal ZI,P.IsPrime ∧ P≠⊥ ∧ (2:ZI)∉P ∧
    P.under (𝓞 K)=w.asIdeal ∧ InQ P (ρ σ).val

theorem one_weight (he:Intertwines i ρ) {w:Place K} {g t:Γ K}
    (hg:Audible ρ r S w g) (ht:Audible ρ r S w t)
    (h:Braked ρ r S b) (h':Braked ρ r S b')
    (hn:b g≠0) (hn':b' t≠0) : b' g≠0 := by
  obtain ⟨x,hx⟩:=h.sings he
  obtain ⟨y,hy⟩:=h'.sings he
  obtain ⟨hg,Q,hQ,hc,h₂,hq,hg'⟩:=hg
  obtain ⟨ht,P,hP,_,_,hp,ht'⟩:=ht
  obtain ⟨u,hu⟩:=common_prime he hp hq
  obtain ⟨ht'',hv⟩:=h'.conj ht u
  apply hx.one_slot hy h₂ hc hg ht'' hg' _ hn (hv.trans_ne hn')
  rw [map_mul,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,←hu]
  exact ht'.conj _

end ReciprocalSums.DescentCohomology.Repair
end
