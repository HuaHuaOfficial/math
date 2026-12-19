import ReciprocalSums.Descent.QuadraticForms.Orders
import ReciprocalSums.Descent.QuadraticForms.Hole
import ReciprocalSums.DescentCohomology.CTCensus
import ReciprocalSums.Diophantine.CutField

/-! The odd primes counted in the exact census label all required
decomposition maps modulo the actual two group actions. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.Selmer Filter IntermediateField NumberField Fibre
open scoped Classical Topology

variable {H:Subgroup G} {a b:G} {N:ℕ}

theorem change_label (ho:IsOpen (H:Set G)) (v:Site)
    (he:spot (localCopy H v b)=spot (localCopy H v a)) :
    ∃t∈H,∃s:Γ (atSite v),b=t*a*resGal (placeMap v) s:=by
  obtain ⟨s,hs⟩:=same.mp he
  let z:=a*resGal (placeMap v) s*b⁻¹
  have hz:z∈H:=by
    have hh:(fixedField H).fixingSubgroup=H:=
      InfiniteGalois.fixingSubgroup_fixedField ⟨H,H.isClosed_of_isOpen ho⟩
    suffices h:z∈(fixedField H).fixingSubgroup from hh ▸ h
    rintro ⟨x,hx⟩
    have ht:=hs ⟨x,hx⟩
    change s (closureMap (placeMap v) (b⁻¹ x))=closureMap (placeMap v) (a⁻¹ x) at ht
    rw [←over_act] at ht
    have he':= (closureMap (placeMap v)).injective ht
    change a (resGal (placeMap v) s (b⁻¹ x))=x
    rw [he',←AlgEquiv.mul_apply,mul_inv_cancel]
    rfl
  exact ⟨z⁻¹,H.inv_mem hz,s,by unfold z; group⟩

theorem odd_labels (ho:IsOpen (H:Set G)) [NumberField (fixedField H)] (N:ℕ) :
    ∃ label:ReciprocalSums.DescentCohomology.First.OddPlaces (fixedField H) N → Site × G,
      (∀i,∃p:ℕ,∃h:Fact p.Prime,(label i).1=@site p h ∧ p≠2 ∧ p∣N) ∧
      ∀p:ℕ,∀ [hp':Fact p.Prime],p≠2→p∣N→∀b:G,∃i,(label i).1=site p ∧
        ∃t∈H,∃s:Γ (atSite (site p)),b=t*(label i).2*resGal (placeMap (site p)) s:=by
  let K:=fixedField H
  let E:=ReciprocalSums.DescentCohomology.First.OddPlaces K N
  have ha (i:E) : ∃p:ℕ,∃h:Fact p.Prime,∃a:G,
      p≠2 ∧ p∣N ∧ prime (spot (localCopy H (@site p h) a))=i.val:=by
    let p:=base i.val
    let _ : Fact p.Prime:=⟨base_prime i.val⟩
    obtain ⟨v,hv⟩:=prime_onto (p:=p) i.val rfl
    obtain ⟨a,hh⟩:=exhaust (site p) (head v)
    refine ⟨p,inferInstance,a,?_,?_,?_⟩
    · intro he
      have h:(p:𝓞 K)∈i.val.asIdeal:=base_mem i.val
      rw [he] at h
      exact i.property.2 (by simpa using h)
    · have hu (w:PrimeAt K) (h:(N:𝓞 K)∈w.asIdeal) : base w∣N:=by
        rw [←Int.cast_natCast,Int.cast_mem_ideal_iff,Int.natCast_dvd_natCast] at h
        exact h
      exact hu i.val i.property.1
    rw [hh]
    change prime (spot (head v)) = i.val
    exact (congrArg (prime (p:=p) (K:=K)) (realized v)).trans hv
  choose p hp a hn hd he using ha
  refine ⟨fun i=>(@site (p i) (hp i),a i),fun i=>⟨p i,hp i,rfl,hn i,hd i⟩,?_⟩
  intro q hq hq2 hqN b
  let v:=spot (localCopy H (site q) b)
  let w:=prime v
  have hm:(N:𝓞 K)∈w.asIdeal:=by
    rw [←Int.cast_natCast,Int.cast_mem_ideal_iff,Int.natCast_dvd_natCast]
    change base w∣N
    rw [show base w=q from prime_base v]
    exact hqN
  have ht:(2:𝓞 K)∉w.asIdeal:=by
    intro e
    exact hq2 ((prime_base v).symm.trans (base_eq w (p:=2) (by simpa using e)))
  let i:E:=⟨w,hm,ht⟩
  have eqp: p i=q:=by
    let _ := hp i
    exact (prime_base (spot (localCopy H (site (p i)) (a i)))).symm.trans
      ((congrArg base (he i)).trans (prime_base v))
  have hh:@site (p i) (hp i)=site q:=congrArg some (Subtype.ext eqp)
  refine ⟨i,hh,change_label ho (site q) ?_⟩
  have e:=he i
  dsimp only
  have heq : prime (spot (localCopy H (site q) (a i)))=w:=by
    have aux (r:ℕ) (h:Fact r.Prime) (hr:r=q)
        (he':prime (spot (localCopy H (@site r h) (a i)))=w) :
        prime (spot (localCopy H (site q) (a i)))=w:=by
      subst r
      exact he'
    exact aux _ _ eqp e
  exact prime_inj heq.symm


open ReciprocalSums.EllipticCurves.Center ReciprocalSums.Frobenius
theorem dyadic_label {χ:Quad ℚ}
    {i : AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ : Γ (cutField χ) →* (cutField χ).fixingSubgroup}
    (he : ReciprocalSums.RayClassGroups.Intertwines i ρ) (F : cutField χ →+* ℚ_[2]) {c:G} (hc:χ c≠1) :
    ∃A:G,∀b:G,¬missing (cutGroup χ) A dyad b→
      ∃t∈cutGroup χ,∀σ:Γ ℚ_[2],twistedRes dyad b σ=t*(ρ (resGal F σ)).val*t⁻¹:=by
  let f:AA→+*Ω ℚ_[2]:=closureMap (placeMap dyad)
  let j:AA→+*Ω ℚ_[2]:=(closureMap F).comp i.toRingEquiv.toRingHom
  letI : Algebra AA (Ω ℚ_[2]):=f.toAlgebra
  letI : IsScalarTower ℚ AA (Ω ℚ_[2]):=IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let u:G:=j.toRatAlgHom.restrictNormal' AA
  have hu (x:AA):f (u x)=j x:=j.toRatAlgHom.restrictNormal_commutes AA x
  have ht (σ:Γ ℚ_[2]):u⁻¹*resGal (placeMap dyad) σ*u=(ρ (resGal F σ)).val:=by
    rw [mul_assoc,inv_mul_eq_iff_eq_mul]
    apply AlgEquiv.ext
    intro x
    apply f.injective
    rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,hu]
    change closureMap (placeMap dyad) (resGal (placeMap dyad) σ (u x))=_
    erw [over_act]
    change σ (f (u x))=j ((ρ (resGal F σ)).val x)
    rw [hu]
    change σ (closureMap F (i x))=closureMap F (i ((ρ (resGal F σ)).val x))
    erw [he,over_act]
  refine ⟨c*u⁻¹,?_⟩
  intro b h
  have hb:b*u∈cutGroup χ:=by
    change χ (b*u)=1
    by_contra hf
    have h1:χ (b*u*c⁻¹)=1:=by
      rw [map_mul,map_inv,(Int.units_eq_one_or (χ (b*u))).resolve_left hf,
        (Int.units_eq_one_or (χ c)).resolve_left hc,mul_inv_cancel]
    exact h ⟨rfl,b*u*c⁻¹,h1,1,by rw [map_one];group⟩
  refine ⟨b*u,hb,?_⟩
  intro σ
  rw [←ht]
  change b*resGal (placeMap dyad) σ*b⁻¹=_
  group

end ReciprocalSums.EllipticCurves.Tower.Binary
