import ReciprocalSums.LevelStructures.CrossKBPut
import ReciprocalSums.GaloisActions.CrossGOddLocal
import ReciprocalSums.WeilPairing.Open
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ Ω Quad ι closureMap resGal over_base emb_zero Cuts)
open ReciprocalSums.EllipticCurves (Site atSite placeMap)
open ReciprocalSums.EllipticCurves.Tower Filter Finset
open ReciprocalSums.Frobenius (GI)
open scoped Classical Topology

open G5.CTSk (onPoints pointHom onPoints_some act_some)
open ReciprocalSums.DescentCohomology.Bank (Cap)
open ReciprocalSums.DescentCohomology.Tame (pull_absolute)
open OddBound
section
variable {L : Type} [Field L] [CharZero L] {H : Subgroup (Γ L)}
variable {α β : L} {e a c : ℕ}

def Charge (α β:L) (H:Subgroup (Γ L)) (e a:ℕ) : Prop :=
  ∀z:Γ L→Geom α β, (∀g∈H,∀f∈H,z (g*f)=z g+G5.CTSk.act (stable α β) g (z f)) →
    (∀g∈H,(2:ℕ)^e • z g=0) → Loc z →
      ∃x:Geom α β,(2:ℕ)^e • x=0 ∧ ∀g∈H,G5.CTSk.act (stable α β) g x-x=(2:ℕ)^a • z g

section
variable {K : Type} [Field K] [CharZero K] {a' b' : K}


private def geometric (i:Ω L ≃+* Ω K) (ha:i (ι L α)=ι K a') (hb:i (ι L β)=ι K b') :
    Geom α β ≃+ Geom a' b' where
  toFun:=onPoints i.toRingHom (model_map _ ha hb)
  invFun:=onPoints i.symm.toRingHom (model_map _
    (i.symm_apply_eq.mpr ha.symm) (i.symm_apply_eq.mpr hb.symm))
  left_inv:=by
    intro P
    cases P with
    | zero=>rfl
    | some x y hx=>
      apply (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
      exact ⟨i.symm_apply_apply x,i.symm_apply_apply y⟩
  right_inv:=by
    intro P
    cases P with
    | zero=>rfl
    | some x y hx=>
      apply (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
      exact ⟨i.apply_symm_apply x,i.apply_symm_apply y⟩

  map_add':=(pointHom i.toRingHom (model_map _ ha hb)).map_add

variable {ρ:Γ K→*H} {u:Geom α β≃+Geom a' b'}

lemma fixed_size (hr:Function.Surjective ρ)
    (hu:∀g P,u (G5.CTSk.act (stable α β) (ρ g).val P)=G5.CTSk.act (stable a' b') g (u P)) (e:ℕ) :
    Nat.card (Fixed α β H e)=
      Nat.card {x:Cap (Geom a' b') e // ∀g:Γ K,G5.CTSk.act (stable a' b') g x.val=x.val}:=by
  have fw (x:Fixed α β H e) : (2:ℕ)^e • u x.val.val=0:=by
    rw [←map_nsmul,show (2:ℕ)^e • x.val.val=0 from x.val.property,map_zero]
  have bw (x:Cap (Geom a' b') e) : (2:ℕ)^e • u.symm x.val=0:=by
    rw [←map_nsmul,show (2:ℕ)^e • x.val=0 from x.property,map_zero]
  apply Nat.card_congr
  exact {
    toFun:=fun x=>⟨⟨u x.val.val,fw x⟩,fun g=>(hu g _).symm.trans
      (congrArg u (x.property _ (ρ g).property))⟩
    invFun:=fun x=>⟨⟨u.symm x.val.val,bw _⟩,by
      intro g hg
      change G5.CTSk.act (stable α β) g (u.symm x.val.val)=u.symm x.val.val
      obtain ⟨f,hf⟩:=hr ⟨g,hg⟩
      apply u.injective
      rw [←show (ρ f).val=g from congrArg Subtype.val hf,hu,u.apply_symm_apply]
      exact x.property f⟩
    left_inv:=fun x=>Subtype.ext (Subtype.ext (u.symm_apply_apply x.val.val))
    right_inv:=fun x=>Subtype.ext (Subtype.ext (u.apply_symm_apply x.val.val)) }

lemma charge_back (hρ:Continuous ρ) (hr:Function.Surjective ρ)
    (hu:∀g P,u (G5.CTSk.act (stable α β) (ρ g).val P)=G5.CTSk.act (stable a' b') g (u P))
    (ha:∀z:Γ K→Geom a' b', (∀g h,z (g*h)=z g+G5.CTSk.act (stable a' b') g (z h)) →
      (∀g,(2:ℕ)^e • z g=0) → Loc z →
      ∃x:Geom a' b',(2:ℕ)^e • x=0 ∧ ∀g,G5.CTSk.act (stable a' b') g x-x=(2:ℕ)^a • z g) :
    Charge α β H e a:=by
  intro z hz hk hloc
  let w:Γ K→Geom a' b':=fun g=>u (z (ρ g).val)
  have hw (g h:Γ K):w (g*h)=w g+G5.CTSk.act (stable a' b') g (w h):=by
    change u (z (ρ (g*h)).val)=_
    rw [map_mul,Subgroup.coe_mul,hz _ (ρ g).property _ (ρ h).property,map_add,hu]
  have he (g:Γ K):(2:ℕ)^e • w g=0:=by
    unfold w
    rw [←map_nsmul,hk _ (ρ g).property,map_zero]
  have hl:Loc w:=fun g=>(hloc.pre (continuous_subtype_val.comp hρ) g).mono
    fun _ h=>congrArg u h
  obtain ⟨x,hx,eq⟩:=ha w hw he hl
  refine ⟨u.symm x,by rw [←map_nsmul,hx,map_zero],fun g hg=>?_⟩
  obtain ⟨f,hf⟩:=hr ⟨g,hg⟩
  apply u.injective
  rw [←show (ρ f).val=g from congrArg Subtype.val hf,map_sub,map_nsmul,
    hu,u.apply_symm_apply]
  exact eq f
end

theorem pulled (K:IntermediateField L (Ω L)) (α β:L) :
    ∃ (ρ:Γ K→*K.fixingSubgroup) (u:Geom α β≃+Geom (algebraMap L K α) (algebraMap L K β)),
      Continuous ρ ∧ Function.Bijective ρ ∧
      ∀(g:Γ K) (P:Geom α β),u (G5.CTSk.act (stable α β) (ρ g).val P)=G5.CTSk.act (stable (algebraMap L K α) (algebraMap L K β)) g (u P):=by
  obtain ⟨i,ρ,hi,hρ,hb⟩:=pull_absolute K

  have h (x:L) : i.toRingHom (ι L x)=ι K (algebraMap L K x):=by
    rw [←IsScalarTower.algebraMap_apply]
    exact (i.restrictScalars L).commutes x
  let u:Geom α β ≃+ Geom (algebraMap L K α) (algebraMap L K β):=
    geometric i.toRingEquiv (h α) (h β)
  have hu (g:Γ K) (P:Geom α β) : u (G5.CTSk.act (stable α β) (ρ g).val P)=
      G5.CTSk.act (stable (algebraMap L K α) (algebraMap L K β)) g (u P):=by
    cases P with
    | zero=>rfl
    | some x y hf=>
      change onPoints i.toRingHom (model_map _ (h α) (h β))
          (G5.CTSk.act (stable α β) (ρ g).val (.some x y hf))=
        G5.CTSk.act (stable (algebraMap L K α) (algebraMap L K β)) g
          (onPoints i.toRingHom (model_map _ (h α) (h β)) (.some x y hf))
      erw [act_some,onPoints_some,onPoints_some,act_some,
        WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hi g x,hi g y⟩
  exact ⟨ρ,u,hρ,hb,hu⟩

theorem open_charge (oh:IsOpen (H:Set (Γ L))) (hc:Nat.card (Fixed α β H e)≤c)
    (solve:∀K:IntermediateField L (Ω L),FiniteDimensional L K →
      let t:=algebraMap L K α
      let t':=algebraMap L K β
      Nat.card {x:Cap (Geom t t') e // ∀g:Γ K,G5.CTSk.act (stable t t') g x.val=x.val}≤c →
      ∀z:Γ K→Geom t t', (∀g h,z (g*h)=z g+G5.CTSk.act (stable t t') g (z h)) →
        (∀g,(2:ℕ)^e • z g=0) → Loc z →
        ∃x:Geom t t',(2:ℕ)^e • x=0 ∧ ∀g,G5.CTSk.act (stable t t') g x-x=(2:ℕ)^a • z g) :
    Charge α β H e a:=by
  let K:=IntermediateField.fixedField H
  have hd:K.fixingSubgroup=H:=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H,H.isClosed_of_isOpen oh⟩
  have hK:FiniteDimensional L K:=(InfiniteGalois.isOpen_iff_finite K).mp
    (by rw [hd];exact oh)
  obtain ⟨ρ,u,hρ,hb,hu⟩:=pulled K α β
  rw [←hd] at hc ⊢
  rw [fixed_size hb.2 hu] at hc
  exact charge_back hρ hb.2 hu (solve K hK hc)


end
variable (p:ℕ) [Fact p.Prime] (ho:p≠2)
variable {H:Subgroup (Γ ℚ_[p])} (oh:IsOpen (H:Set (Γ ℚ_[p])))
variable {α β:ℚ_[p]} (hα:α≠0) (hm:β≠0) (hl:α≠β)

include ho oh hα hm hl in
theorem open_price {e c:ℕ} (hc:Nat.card (Fixed α β H e)≤c) :
    Charge α β H e (c^2):=by
  refine open_charge oh hc fun K hK=>?_

  have ht:algebraMap ℚ_[p] K α≠0:=(map_ne_zero_iff _ (algebraMap ℚ_[p] K).injective).mpr hα
  have hu:algebraMap ℚ_[p] K β≠0:=(map_ne_zero_iff _ (algebraMap ℚ_[p] K).injective).mpr hm
  have hv:algebraMap ℚ_[p] K α≠algebraMap ℚ_[p] K β:=(algebraMap ℚ_[p] K).injective.ne hl
  exact fun h=>local_price ht hu hv p ho h

include ho oh hα hm hl in
theorem finite_price : ∃c:ℕ,∀e:ℕ,Nat.card (Fixed α β H e)≤c:=by
  let K:=IntermediateField.fixedField H
  have hd:K.fixingSubgroup=H:=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H,H.isClosed_of_isOpen oh⟩
  have hK:FiniteDimensional ℚ_[p] K:=(InfiniteGalois.isOpen_iff_finite K).mp
    (by rw [hd];exact oh)

  have ht:algebraMap ℚ_[p] K α≠0:=(map_ne_zero_iff _ (algebraMap ℚ_[p] K).injective).mpr hα
  have hu:algebraMap ℚ_[p] K β≠0:=(map_ne_zero_iff _ (algebraMap ℚ_[p] K).injective).mpr hm
  have hv:algebraMap ℚ_[p] K α≠algebraMap ℚ_[p] K β:=(algebraMap ℚ_[p] K).injective.ne hl
  obtain ⟨c,hc⟩:=max_fixed ht hu hv p ho
  obtain ⟨ρ,u,_,hb,he⟩:=pulled K α β
  refine ⟨c,fun e=>?_⟩
  rw [←hd,fixed_size hb.2 he]
  exact hc e


end ReciprocalSums.CrossPrime.Triad.Bank
end
