import ReciprocalSums.LocalOperators.SignsAll
import ReciprocalSums.LocalOperators.Voice

/-! A test at exactly one element per new odd place,
selected without restricting the allowed preimage character. -/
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


variable {d:ℕ} {w:Place K} {b:Γ K→ZMod 2}
def PrimeSet (K:IntermediateField ℚ AA) [NumberField K] (r:ℕ) (S:Finset ℕ) :
    Set (Place K):=
  {w | ((r*∏p∈S,p:ℕ):𝓞 K)∈w.asIdeal ∧ (2:𝓞 K)∉w.asIdeal}

theorem prime_finite (K:IntermediateField ℚ AA) [NumberField K] (r:ℕ)
    (hr:r≠0) (hS:∀p∈S,p.Prime ∧ ¬p∣2) :
    (PrimeSet K r S).Finite:=by
  let N:=r*∏p∈S,p
  have hN : N≠0 := mul_ne_zero hr
    (Finset.prod_ne_zero_iff.mpr fun p hp=>(hS p hp).1.ne_zero)
  have h : (span {(N : 𝓞 K)} : Ideal (𝓞 K))≠0 :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hN)
  have hv := Ideal.finite_factors h
  simp_rw [Ideal.dvd_span_singleton] at hv
  exact hv.subset fun w hw => hw.1

theorem prime_grows (K:IntermediateField ℚ AA) [NumberField K] (r d:ℕ) (S:Finset ℕ) :
    PrimeSet K r S ⊆ PrimeSet K (r*d) S := by
  rintro w ⟨hw,h2⟩
  refine ⟨?_,h2⟩
  rw [mul_comm r d,mul_assoc,Nat.cast_mul]
  exact w.asIdeal.mul_mem_left _ hw

abbrev Spare (K:IntermediateField ℚ AA) [NumberField K] (r d:ℕ) (S:Finset ℕ) :=
  PrimeSet K (r*d) S \ PrimeSet K r S

theorem extra_count (K:IntermediateField ℚ AA) [NumberField K]
    (hr:r≠0) (hd:d≠0) (hS:∀p∈S,p.Prime ∧ ¬p∣2) :
    Nat.card (Spare K r d S) + Nat.card (OddPlaces K (r*∏p∈S,p))=
      Nat.card (OddPlaces K ((r*d)*∏p∈S,p)) := by
  let T:=PrimeSet K (r*d) S
  let U:=PrimeSet K r S
  have ht:T.Finite:=prime_finite K _ (mul_ne_zero hr hd) hS
  have hl:U ⊆ T:=prime_grows _ _ _ _
  change Nat.card (↥(T \ U))+Nat.card (↥U)=Nat.card (↥T)
  exact Set.ncard_sdiff_add_ncard_of_subset hl ht

theorem touched {σ:Γ K} (hS:∀p∈S,p.Prime ∧ ¬p∣2) (hd:d≠0)
    (h:σ∈outside ρ r S) (hh:σ∉outside ρ (r*d) S) :
    ∃w:Spare K r d S,Audible ρ r S w.val σ := by
  obtain ⟨⟨P,hP,h₂,hg⟩,hs⟩:=h
  have ha:(2:ZI)∉P:=fun h=>h₂ (P.mul_mem_right _ h)
  have hb:(r:ZI)∉P:=fun h=>h₂ (P.mul_mem_left _ h)
  have hm:(d:ZI)∈P:=by
    by_contra hn
    apply hh
    refine ⟨⟨P,hP,?_,hg⟩,hs⟩
    rw [Nat.cast_mul,←mul_assoc]
    exact fun hf=>hn ((hP.mem_or_mem hf).resolve_left h₂)
  have hbot:P≠⊥:=by
    intro e
    rw [e,Ideal.mem_bot] at hm
    exact Nat.cast_ne_zero.mpr hd hm
  let w:Place K:=⟨P.under (𝓞 K),inferInstance,by
    have ht:(d:𝓞 K)∈P.under (𝓞 K):=by rw [mem_under,map_natCast];exact hm
    intro e
    rw [e,Ideal.mem_bot] at ht
    exact Nat.cast_ne_zero.mpr hd ht⟩
  have hn:w∉PrimeSet K r S:=by
    intro he
    have hp:((r*∏p∈S,p:ℕ):𝓞 K)∈P.under (𝓞 K):=he.1
    rw [mem_under,map_natCast,Nat.cast_mul] at hp
    have hd':=(hP.mem_or_mem hp).resolve_left hb
    rw [Nat.cast_prod,Ideal.IsPrime.prod_mem_iff] at hd'
    obtain ⟨p,hp,hp'⟩:=hd'
    exact hs p hp ⟨P,hP,prime_char (hS p hp).1 hp',hg⟩
  have ho:w∈PrimeSet K (r*d) S:=by
    change (((r*d)*∏p∈S,p:ℕ):𝓞 K)∈P.under (𝓞 K) ∧ (2:𝓞 K)∉P.under (𝓞 K)
    rw [mem_under,map_natCast,mem_under,map_ofNat,Nat.cast_mul,Nat.cast_mul]
    exact ⟨P.mul_mem_right _ (P.mul_mem_left _ hm),ha⟩
  exact ⟨⟨w,ho,hn⟩,⟨⟨P,hP,h₂,hg⟩,hs⟩,P,hP,hbot,ha,rfl,hg⟩

theorem needle (he:Intertwines i ρ) (r:ℕ) (S:Finset ℕ) (w:Place K) :
    ∃g:Γ K,∀b:Γ K→ZMod 2,Braked ρ r S b→b g=0→∀t:Γ K,Audible ρ r S w t→b t=0:=by
  by_cases hn : ∃g:Γ K,Audible ρ r S w g ∧ ∃a:Γ K→ZMod 2,Braked ρ r S a ∧ a g≠0
  · obtain ⟨g,hg,a,ha,hx⟩:=hn
    refine ⟨g,fun b hb hh t ht=>?_⟩
    by_contra e
    exact one_weight he hg ht ha hb hx e hh
  refine ⟨1,fun b hb _ t ht=>?_⟩
  by_contra e
  exact hn ⟨t,ht,b,hb,e⟩

theorem bank (he:Intertwines i ρ) (hS:∀p∈S,p.Prime ∧ ¬p∣2) (r:ℕ) (hd:d≠0) :
    ∃ pick:Spare K r d S→Γ K,
      ∀b:Γ K→ZMod 2,Braked ρ r S b→(∀g∈outside ρ (r*d) S,b g=0)→
        (∀ w,b (pick w)=0)→∀ g∈outside ρ r S,b g=0 := by
  choose u hu using fun w:Spare K r d S=>needle he r S w.val
  refine ⟨u,fun b hb hh h g hg=>?_⟩
  by_cases hn:g∈outside ρ (r*d) S
  · exact hh g hn
  obtain ⟨w,hw⟩:=touched hS hd hg hn
  exact hu w b hb (h w) g hw

omit [NumberField K] in
theorem braked_heard (ρ:Γ K→*K.fixingSubgroup) (r:ℕ) (S:Finset ℕ) (φ:Quad K) :
    Braked ρ r S (heard φ):=
  ⟨heard_near φ,heard_one φ (map_one _),fun _ _ _=>⟨heard_mul φ _ _,heard_mul φ _ _⟩⟩

omit [NumberField K] in
theorem heard_zero_iff (φ:Quad K) (g:Γ K) : heard φ g=0 ↔ φ g=1:=by
  constructor
  · intro h
    have he:Tame.speaker.symm (φ g)=1:=congrArg ofAdd h
    exact Tame.speaker.symm.injective (he.trans (map_one _).symm)
  exact heard_one _

omit [NumberField K] in
theorem heard_quot (φ ψ:Quad K) : heard (φ/ψ)=heard φ-heard ψ:=by
  funext g
  change (Tame.speaker.symm (φ g/ψ g)).toAdd=(Tame.speaker.symm (φ g)).toAdd-
    (Tame.speaker.symm (ψ g)).toAdd
  rw [map_div];rfl

end ReciprocalSums.DescentCohomology.Repair
end

/-! Saturating the newly allowed inertia characters by
the strict cut counts at two multiples of the same conductor. -/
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


def Counts (ρ:Γ K→*K.fixingSubgroup) (F:K→+*ℚ_[2]) (S:Finset ℕ) :=
  ∀ r:ℕ,r≠0→Nat.card (ScalarKer ρ r S F)=2^Nat.card (OddPlaces K (r*∏p∈S,p))

theorem Counts.finite (hc:Counts ρ F S) (hr:r≠0) : Finite (ScalarKer ρ r S F) :=
  Nat.finite_of_card_ne_zero ((hc r hr).trans_ne (pow_ne_zero _ (by decide)))

private theorem read_saturates {A V:Type} [Group A] {P Q:A→Prop}
    [Fintype {x //P x}] [Fintype {x //Q x}] [Fintype V]
    (v₀:{x //Q x}) (code:{x //P x}→V) (sel:V→A)
    (hm:∀x:{x //P x},Q (x.val/sel (code x)))
    (h:Fintype.card {x //P x}=Fintype.card (V×{x //Q x})):Function.Surjective code:=by
  let path:{x //P x}→V×{x //Q x}:=fun x=>(code x,⟨x.val/sel (code x),hm x⟩)
  have hi:Function.Injective path:=by
    intro x y hxy
    have hl:code x=code y:=congrArg Prod.fst hxy
    have hr:x.val/sel (code x)=y.val/sel (code y):=congrArg (fun z:V×{x //Q x}=>z.2.val) hxy
    rw [hl] at hr
    have he:=congrArg (fun z:A=>z*sel (code y)) hr
    exact Subtype.ext (by simpa only [div_mul_cancel] using he)
  have hg:Function.Bijective path:=(Fintype.bijective_iff_injective_and_card path).mpr ⟨hi,h⟩
  intro w
  obtain ⟨x,hx⟩:=hg.2 (w,v₀)
  exact ⟨x,congrArg Prod.fst hx⟩

theorem Counts.loaded (hc:Counts ρ F S) (he:Intertwines i ρ)
    (hS:∀p∈S,p.Prime ∧ ¬p∣2) (hr:r≠0)
    {b:Γ K→ZMod 2} (hb:Braked ρ r S b) :
    ∃χ:Quad K,(∀g∈outside ρ r S,b g=heard χ g) ∧ (∀s:Γ ℚ_[2],χ (resGal F s)=1):=by
  obtain ⟨d,hd,hb'⟩:=hb.finite_noise he
  obtain ⟨u,hu⟩:=bank he hS r hd
  let U:=Spare K r d S
  let V:=U→ZMod 2
  let X:=ScalarKer ρ (r*d) S F
  let Y:=ScalarKer ρ r S F
  have :Finite U:=Set.Finite.to_subtype
    ((prime_finite K _ (mul_ne_zero hr hd) hS).subset Set.sdiff_subset)
  have :Finite X:=hc.finite (mul_ne_zero hr hd)
  have :Finite Y:=hc.finite hr
  let _ : Fintype U:=Fintype.ofFinite U
  let _ : Fintype X:=Fintype.ofFinite X
  let _ : Fintype Y:=Fintype.ofFinite Y
  let code:X→V:=fun χ w=>heard χ.val (u w)
  let sel:V→Quad K:=fun v=>if h:∃χ:X,code χ=v then h.choose.val else 1
  have hs (χ:X): ∃ψ:X,ψ.val=sel (code χ) ∧ code ψ=code χ := by
    have hx:∃φ:X,code φ=code χ:=⟨χ,rfl⟩
    exact ⟨hx.choose,by simp only [sel,dite_eq_left hx],hx.choose_spec⟩
  have hm (χ:X): (∀g∈outside ρ r S,(χ.val/sel (code χ)) g=1) ∧
      ∀s:Γ ℚ_[2],(χ.val/sel (code χ)) (resGal F s)=1:=by
    obtain ⟨ψ,heq,hh⟩:=hs χ
    rw [←heq]
    have hk:∀g∈outside ρ r S,heard (χ.val/ψ.val) g=0:=by
      apply hu _ (braked_heard _ _ _ _)
      · intro g hg
        rw [heard_quot,Pi.sub_apply,heard_one _ (χ.property.1 g hg),
          heard_one _ (ψ.property.1 g hg),sub_self]
      intro w
      rw [heard_quot,Pi.sub_apply,sub_eq_zero]
      exact congrFun hh.symm w
    refine ⟨fun g hg=>(heard_zero_iff _ _).mp (hk g hg),?_⟩
    intro s
    change χ.val (resGal F s)/ψ.val (resGal F s)=1
    rw [χ.property.2,ψ.property.2,div_one]
  have hg:Fintype.card X=Fintype.card (V×Y):=by
    rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,Nat.card_prod]
    have hv:Nat.card V=2^Nat.card U:=by
      change Nat.card (U→ZMod 2)=_
      rw [Nat.card_eq_fintype_card,Fintype.card_fun,Nat.card_eq_fintype_card,ZMod.card]
    rw [hv]
    unfold X Y U
    rw [hc (r*d) (mul_ne_zero hr hd),hc r hr,←pow_add,extra_count K hr hd hS]
  let z:Y:=⟨1,fun _ _=>rfl,fun _=>rfl⟩
  obtain ⟨χ,hh⟩:=read_saturates z code sel hm hg (fun w=>b (u w))
  refine ⟨χ.val,?_,χ.property.2⟩
  have hv:∀g∈outside ρ r S,(b-heard χ.val) g=0:=by
    apply hu _ (hb.sub (braked_heard _ _ _ _))
    · intro g hg
      rw [Pi.sub_apply,hb' _ hg,heard_one _ (χ.property.1 g hg),sub_self]
    intro w
    exact sub_eq_zero.mpr (congrFun hh.symm w)
  exact fun g hg=>sub_eq_zero.mp (hv g hg)

theorem Counts.scrub (hc:Counts ρ F S) (he:Intertwines i ρ)
    (hS:∀p∈S,p.Prime ∧ ¬p∣2) (hr:r≠0) {c:Γ K→Γ K→ZMod 2}
    (h:Two (placed (outside ρ r S) F) (binary K) c) (hs:SplitOn ⊤ c) :
    FreeOn (outside ρ r S) c:=by
  obtain ⟨b,hb,hc'⟩:=hs
  have hb':delta (binary K) b=c:=by
    funext x y
    exact (hc' x (Subgroup.mem_top x) y (Subgroup.mem_top y)).symm
  obtain ⟨χ,hχ,_⟩:=hc.loaded he hS hr (braked h hb hb')
  refine ⟨b-heard χ,((braked h hb hb').sub (braked_heard _ _ _ _)).near,?_,?_⟩
  · exact fun g hg=>sub_eq_zero.mpr (hχ g hg)
  rw [←hb']
  funext x y
  change (b x-heard χ x)+(b y-heard χ y)-(b (x*y)-heard χ (x*y))=b x+b y-b (x*y)
  rw [heard_mul];abel

open ReciprocalSums.QuadraticOrders ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Center
theorem scrub_cut {q:ℕ} {χ:Quad ℚ} (hp:q.Prime) (hm:q%16=7) (hp7:7<q)
    (hχ:Cuts (-(q:ℚ)) χ)
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (he:Intertwines i ρ) (hc:Continuous ρ)
    (hS:∀p∈S,p.Prime ∧ ¬p∣2) (hr:r≠0) (F:cutField χ→+*ℚ_[2])
    {c:Γ (cutField χ)→Γ (cutField χ)→ZMod 2}
    (h:Two (placed (outside ρ r S) F) (binary (cutField χ)) c) (hs:SplitOn ⊤ c) :
    Trivial (placed (outside ρ r S) F) (binary (cutField χ)) c:=by
  let := cut_number_field hχ
  have hco:Counts ρ F S:=fun n hn=>(cut_scalar hp hm hp7 hχ he hc hS hn F).1
  exact erase_local h (cut_scalar hp hm hp7 hχ he hc hS hr F).2 (hco.scrub he hS hr h hs)

end ReciprocalSums.DescentCohomology.Repair
end
