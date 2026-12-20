import ReciprocalSums.Descent.LocalSpin
import ReciprocalSums.Frobenius.FrobLocal
import ReciprocalSums.DescentCohomology.CTWild
import ReciprocalSums.TateRepresentations.TateAuxiliary
import ReciprocalSums.WeilPairing.QuadraticVertex

/-! Mixed local test at the same actual inertia subgroup used by a new derivative.
We do not choose generators of tame inertia. A splitting cochain is additive on
inertia; the tame relation with arithmetic Frobenius applies to that cochain. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open Filter IntermediateField NumberField Ideal ReciprocalSums.EllipticCurves.Tower
open scoped Classical Topology Pointwise

variable {p ℓ e : ℕ} [hp:Fact ℓ.Prime] {χ:Quad ℚ}
    {Q:Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) ℓ] {γ τ:GI}

theorem actual_inert (hχ : Cuts (-(p:ℚ)) χ) (hn : ¬IsSquare (-(p:ZMod ℓ))) :
    ∃s:Γ (atSite (site ℓ)), χ (twistedRes (site ℓ) 1 s) ≠ 1 := by
  let ψ := ReciprocalSums.Selmer.restrict (Rat.castHom ℚ_[ℓ]) χ
  by_contra h
  push Not at h
  have he : ψ = 1 := by
    apply ContinuousMonoidHom.ext
    intro s
    have hv := h s
    change χ (1*resGal (placeMap (site ℓ)) s*1⁻¹)=1 at hv
    rw [one_mul,inv_one,mul_one] at hv
    exact hv
  have hs := ((hχ.restrict (Rat.castHom ℚ_[ℓ])).eq_iff cuts_one).mp he
  rw [div_one,map_neg,map_natCast] at hs
  let z:ℤ_[ℓ]:= -(p:ℤ_[ℓ])
  have hs' : IsSquare (z:ℚ_[ℓ]) := by
    unfold z
    erw [PadicInt.coe_neg,PadicInt.coe_natCast]
    exact hs
  apply hn
  simpa only [z,map_neg,map_natCast] using ReciprocalSums.Arithmetic.Twisted.residue_of_local_square (x:=z) hs'

theorem inside_cut (hχ : Cuts (-(p:ℚ)) χ) (ho : ¬ℓ∣2) (hu : ¬ℓ∣p)
    (h : AtInertia ℓ τ) : τ ∈ cutGroup χ :=
  ReciprocalSums.WeilPairing.FixedOdd.cut_inertia hχ ho hu h

theorem frob_root (ho : ¬ℓ∣2) (hf : AbsoluteFrob ℓ γ)
    {z:(Ω ℚ)ˣ} (hz:z^((2:ℕ)^e)=1) : actU γ z=z^ℓ := by
  have hn : 0 < (2:ℕ)^e := by positivity
  have hd : ¬ℓ∣(2:ℕ)^e := fun h=>ho (hp.out.dvd_of_dvd_pow h)
  obtain ⟨x,hx⟩ := integral_unity hn
  obtain ⟨k,hk,hc,ρ,hρ⟩ := hf.field
  have hρx := reduce_primitive ρ (mt (CharP.cast_eq_zero_iff k ℓ _).mp hd) hx
  obtain ⟨i,_,hi⟩ := hx.eq_pow_of_pow_eq_one (ξ:=γ • x)
    (by rw [←i_pow,hx.pow_eq_one,smul_one])
  have he : ρ x ^ i = ρ x ^ ℓ := by rw [←map_pow,hi,hρ]
  have ht := (hρx.isOfFinOrder hn.ne').pow_eq_pow_iff_modEq.mp he
  rw [←hρx.eq_orderOf] at ht
  have hpw : γ • x=x^ℓ := hi.symm.trans (pow_eq_pow_of_modEq ht hx.pow_eq_one)
  have hx' := hx.map_of_injective (FaithfulSMul.algebraMap_injective ZI AA)
  have hz' : z.val^((2:ℕ)^e)=1 := by rw [←Units.val_pow_eq_pow_val,hz,Units.val_one]
  obtain ⟨j,_,hj⟩ := hx'.eq_pow_of_pow_eq_one hz'
  have hγ : γ (algebraMap ZI AA x)=(algebraMap ZI AA x)^ℓ := by
    rw [←map_pow,←hpw]
    rfl
  apply Units.ext
  change γ z.val=(z^ℓ).val
  rw [Units.val_pow_eq_pow_val,←hj,map_pow,hγ,←pow_mul,←pow_mul,mul_comm]

omit hp in
theorem inertia_root (ho : ¬ℓ∣2) (hτ : AtInertia ℓ τ)
    {z:(Ω ℚ)ˣ} (hz:z^((2:ℕ)^e)=1) : actU τ z=z := by
  have hz' : z.val^((2:ℕ)^e)=1 := by rw [←Units.val_pow_eq_pow_val,hz,Units.val_one]
  have hi : IsIntegral ℤ z.val := IsIntegral.of_pow (by positivity : 0<(2:ℕ)^e)
    (by rw [hz']; exact isIntegral_one)
  let x:ZI := ⟨z.val,hi⟩
  have hx : x^((2:ℕ)^e)=1 := by
    apply RingOfIntegers.ext
    change (algebraMap ZI AA) (x^((2:ℕ)^e))=algebraMap ZI AA 1
    rw [map_pow,map_one]
    exact hz'
  exact Units.ext (congrArg (fun t:ZI=>(t:AA)) (hτ.cyclotomic ho e hx))

/-- Pull back only through the rational closure, so γ itself need not
belong to the quadratic cut. -/
theorem absolute_tame {M:Type} [AddCommGroup M] {f:GI→M} (ho : ¬ℓ∣2)
    (hf : ∀ x : ZI, Ideal.Quotient.mk Q (γ • x)=(Ideal.Quotient.mk Q x)^ℓ)
    (hτ : InQ Q τ) (hl : Loc f)
    (ha : ∀ x y, InQ Q x → InQ Q y → f (x*y)=f x+f y)
    (hk : ∀ x, (2:ℕ)^e • f x=0) :
    f τ=ℓ • f (γ⁻¹*τ*γ) := by
  let K:IntermediateField ℚ AA := ⊥
  obtain ⟨i,ρ,he,hρ,_,hs⟩ := ReciprocalSums.RayClassGroups.pull_absolute K
  have hh (g:GI) : g∈K.fixingSubgroup := by rw [show K=⊥ from rfl,fixingSubgroup_bot];trivial
  obtain ⟨u,hu⟩:=hs ⟨γ,hh γ⟩
  obtain ⟨v,hv⟩:=hs ⟨τ,hh τ⟩
  let F (x:Γ K) := f (ρ x).val
  have hl' : Loc F := hl.pre (continuous_subtype_val.comp hρ)
  have ht := TameLift.inertia_integral (σ:=u) (τ:=v) (Q:=Q) (f:=F) (a:=e) he hρ ho
    (by rw [hu];exact hf) (by rw [hv];exact hτ) hl'
    (fun x y hx hy=>by unfold F;rw [map_mul,Subgroup.coe_mul];exact ha _ _ hx hy)
    (fun x=>hk _)
  simpa only [F,map_mul,map_inv,hu,hv,Subgroup.coe_mul,Subgroup.coe_inv] using ht

omit [CharP (ZI ⧸ Q) ℓ] in
theorem push_inertia
    (hf : ∀ x : ZI, Ideal.Quotient.mk Q (γ • x)=(Ideal.Quotient.mk Q x)^ℓ)
    (hτ : InQ Q τ) : InQ Q (γ*τ*γ⁻¹) := by
  have hs : γ⁻¹ • Q=Q := by
    apply SetLike.ext
    intro v
    rw [mem_pointwise_smul_iff_inv_smul_mem,inv_inv,←Ideal.Quotient.eq_zero_iff_mem,
      ←Ideal.Quotient.eq_zero_iff_mem,hf,pow_eq_zero_iff hp.out.ne_zero]
  have hs' : γ • Q=Q := (congrArg (fun J:Ideal ZI=>γ • J) hs).symm.trans (smul_inv_smul _ _)
  have h:=hτ.conj γ
  rwa [hs'] at h

theorem on_inertia (ho : ¬ℓ∣2)
    (hf : ∀ x : ZI, Ideal.Quotient.mk Q (γ • x)=(Ideal.Quotient.mk Q x)^ℓ)
    {H:Subgroup GI} (hH : IsOpen (H:Set GI)) (hi : ∀ x, InQ Q x → x∈H)
    {b:GI→(Ω ℚ)ˣ} (hb:Loc b) (hb₀:∀ g∈H,b g^((2:ℕ)^e)=1)
    (hadd:∀ x y, InQ Q x → InQ Q y → b (x*y)=b x*b y)
    (hτ:InQ Q τ) : b (γ*τ*γ⁻¹)=actU γ (b τ) := by
  let f : GI→Additive ((Ω ℚ)ˣ) := fun g=>Additive.ofMul (if g∈H then b g else 1)
  have hfe (x:GI) (hx:InQ Q x) : f x=Additive.ofMul (b x) := by simp only [f,ite_eq_left (hi _ hx)]
  have hl : Loc f := by
    intro x
    by_cases hx:x∈H
    · filter_upwards [hH.mem_nhds hx,hb x] with y hy he
      simp only [f,ite_eq_left hx,ite_eq_left (show y∈H from hy),he]
    filter_upwards [(H.isClosed_of_isOpen hH).isOpen_compl.mem_nhds hx] with y hy
    simp only [f,ite_eq_right hx,ite_eq_right (show y∉H from hy)]
  have hk (x:GI) : (2:ℕ)^e • f x=0 := by
    change (if x∈H then b x else 1)^((2:ℕ)^e)=1
    split_ifs with hx
    · exact hb₀ x hx
    exact one_pow _
  have ha (x y:GI) (hx:InQ Q x) (hy:InQ Q y) : f (x*y)=f x+f y := by
    rw [hfe _ (hx.mul hy),hfe _ hx,hfe _ hy,hadd _ _ hx hy]
    rfl
  have hv:=push_inertia hf hτ
  have h:=absolute_tame ho hf hv hl ha hk
  rw [show γ⁻¹*(γ*τ*γ⁻¹)*γ=τ by group,hfe _ hv,hfe _ hτ] at h
  have hf' : AbsoluteFrob ℓ γ := ⟨Q,inferInstance,inferInstance,hf⟩
  rw [frob_root ho hf' (hb₀ τ (hi _ hτ))]
  exact congrArg Additive.toMul h

/-- Alternating the two actual boundary identities extracts the mixed local value.
The first variable is unramified; no condition on the second is imposed here. -/
theorem crossing {c:GI→GI→(Ω ℚ)ˣ} (ho : ¬ℓ∣2)
    (hf : ∀ x : ZI, Ideal.Quotient.mk Q (γ • x)=(Ideal.Quotient.mk Q x)^ℓ)
    (hi : ∀ x, InQ Q x → x∈cutGroup χ) (hτ:InQ Q τ)
    (hs:Split (cutGroup χ) (2^e) c)
    (hz:∀ x y, InQ Q x → y∈cutGroup χ → c x y=1) : c (γ^2) τ=1 := by
  obtain ⟨b,hb,h⟩:=hs
  have hb₀ (g:GI) (hg:g∈cutGroup χ) := (h g hg).1
  have he (x y:GI) (hx:InQ Q x) (hy:y∈cutGroup χ) : b (x*y)=b x*b y := by
    have h₁:=(h x (hi _ hx)).2 y hy
    have hi' : AtInertia ℓ x := ⟨Q,inferInstance,inferInstance,hx⟩
    rw [hz _ _ hx hy,Descent.boundary,inertia_root ho hi' (hb₀ _ hy)] at h₁
    exact (div_eq_one.mp h₁.symm).symm
  have hact (u:GI) (hu:InQ Q u) := on_inertia ho hf (Center.cut_open χ) hi hb hb₀
    (fun x y hx hy=>he x y hx (hi _ hy)) hu
  have hu:=push_inertia hf hτ
  have hw:=push_inertia hf hu
  have hγ:γ^2∈cutGroup χ:=(TateImage.squareAt χ γ).property
  have hv:=he _ _ hw hγ
  rw [show γ*(γ*τ*γ⁻¹)*γ⁻¹*γ^2=γ^2*τ by rw [pow_two];group,hact _ hu,hact _ hτ] at hv
  rw [(h _ hγ).2 _ (hi _ hτ),Descent.boundary,hv,pow_two,actU_product,mul_comm]
  exact div_eq_one.mpr rfl

end ReciprocalSums.DescentCohomology.Weave
end
