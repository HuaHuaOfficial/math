import ReciprocalSums.PrimeSelection.CrossPHome
import ReciprocalSums.Descent.LocalSwitch
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ Ω Quad Cuts resGal)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary (dyad)
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned Anchor turn turn_mul turn_out through anchor align square_quiet)
open Artin (act act_one act_mul)
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups IntermediateField Filter ReciprocalSums.ResidualRepresentations
open scoped Classical Topology
local notation "k" => ℚ_[2]
variable {χ:Quad ℚ} {α β:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k} {a b z:GI} {n e h r:ℕ}
    {S:Finset ℕ}
    {x:Row (α:cutField χ) (β:cutField χ)} {t u:Γ (cutField χ)→ℕ}
    {s:(cutField χ).fixingSubgroup}
    {ψ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Digit h}

variable (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ)
def face (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (α β:ℚ) (z:GI) :
    Geom (α:cutField χ) (β:cutField χ)→+Geom (α:cutField χ) (β:cutField χ):=
  (here i α β).comp ((G5.CTSk.actHom (stable α β) z).comp (abroad i α β))

def opposite (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (z:GI)
    (x:Row (α:cutField χ) (β:cutField χ)) : Row (α:cutField χ) (β:cutField χ):=
  fun σ j=>face i α β z (x (turn A z σ) j)

lemma act_face (he:Intertwines i ρ) (z:GI) (σ:Γ (cutField χ)) (P:Geom (α:cutField χ) (β:cutField χ)) :
    face i α β z (act (α:cutField χ) (β:cutField χ) (turn A z σ) P)=
      act (α:cutField χ) (β:cutField χ) σ (face i α β z P):=by
  apply abroad_injective i α β
  change abroad i α β (here i α β (act α β z (abroad i α β
    (act (α:cutField χ) (β:cutField χ) (turn A z σ) P))))=
    abroad i α β (act (α:cutField χ) (β:cutField χ) σ (here i α β (act α β z (abroad i α β P))))
  rw [abroad_here,abroad_act he,abroad_act he,abroad_here,through,←act_mul,←act_mul,
    show z*(z⁻¹*(ρ σ).val*z)=(ρ σ).val*z by group]

theorem ready_opposite (he:Intertwines i ρ) (hc:Continuous ρ)
    (hz:∀σ,u (turn A z σ)=t σ) (hx:Ready ⊤ u n e x) :
    Ready ⊤ t n e (opposite A i z x):=by
  refine ⟨fun g _=>?_,fun j g=>?_,fun g _ f _=>?_⟩
  · have h:=hx.support (turn A z g) (Subgroup.mem_top _)
    refine ⟨fun j hj=>?_,fun j=>?_⟩
    · exact (congrArg (face i α β z) (h.tail j hj)).trans (map_zero _)
    exact (map_nsmul (face i α β z) _ _).symm.trans
      ((congrArg (face i α β z) (h.kill j)).trans (map_zero _))
  · have ht:Continuous (turn A z):=
      A.cont.comp ((continuous_const.mul (continuous_subtype_val.comp hc)).mul continuous_const)
    exact (ht.continuousAt.eventually (hx.loc j (turn A z g))).mono fun y h=>
      congrArg (face i α β z) h
  funext j
  unfold opposite
  rw [turn_mul A he,hx.law _ (Subgroup.mem_top _) _ (Subgroup.mem_top _),
    Pi.add_apply,map_add,Pi.add_apply]
  simp only [skew_apply,hz,map_sum,map_nsmul,act_face A he]

theorem tip_opposite (he:Intertwines i ρ) (z:GI)
    (hx:∃P:Geom (α:cutField χ) (β:cutField χ),(2:ℕ)^e • P=0 ∧ ∀σ,x σ n=act (α:cutField χ) (β:cutField χ) σ P-P) :
    ∃P:Geom (α:cutField χ) (β:cutField χ),(2:ℕ)^e • P=0 ∧ ∀σ,opposite A i z x σ n=act (α:cutField χ) (β:cutField χ) σ P-P:=by
  obtain ⟨P,hP,h⟩:=hx
  refine ⟨face i α β z P,by rw [←map_nsmul,hP,map_zero],fun σ=>?_⟩
  unfold opposite
  rw [h,map_sub,act_face A he]

theorem actual_alignment (pk:Packet α β) (he:Intertwines i ρ) (ha:Aligned i F a) (hb:Aligned i F' b) :
    locate pk F' (opposite A i (b⁻¹*a) x)=locate pk F x:=by
  funext σ j
  have ht:turn A (b⁻¹*a) (resGal F' σ)=resGal F σ:=by
    apply he.bijective.1
    apply Subtype.ext
    rw [through,←ha.restrict he,←hb.restrict he]
    group
  change place pk F' (here i α β (act α β (b⁻¹*a)
      (abroad i α β (x (turn A (b⁻¹*a) (resGal F' σ)) j))))=
    place pk F (x (resGal F σ) j)
  rw [ht,aligned_point pk hb]
  change (Disk.overA pk.disk β).symm ((diagram α β).r dyad
    (act α β b (act α β (b⁻¹*a) _)))=_
  rw [←act_mul,mul_inv_cancel_left]
  exact (aligned_point pk ha (abroad i α β (x (resGal F σ) j))).symm.trans
    (congrArg (place pk F) (here_abroad (i:=i) (x (resGal F σ) j)))

theorem flip_wall (pk:Packet α β) (he:Intertwines i ρ) (ha:Aligned i F a) (hb:Aligned i F' b)
    {κ:Γ (cutField χ)} (hκ:(ρ κ).val=(b⁻¹*a)*(b⁻¹*a)) (hs:u κ=0)
    (hx:Ready ⊤ u (n+1) e x) :
    locate pk F (opposite A i (b⁻¹*a) x)-locate pk F' x ∈ ReciprocalSums.DescentCohomology.Bank.Walls ((β/α:ℚ):k) (u ∘ resGal F') (n+1) e:=by
  have hk (σ:Γ k) : κ*turn A (b⁻¹*a) (resGal F σ)=resGal F' σ*κ:=by
    apply he.bijective.1
    apply Subtype.ext
    rw [map_mul,map_mul,Subgroup.coe_mul,Subgroup.coe_mul,through,hκ,
      ←ha.restrict he,←hb.restrict he]
    group
  have hP (P:Geom (α:cutField χ) (β:cutField χ)) : place pk F (face i α β (b⁻¹*a) P)=
      place pk F' (act (α:cutField χ) (β:cutField χ) κ P):=by
    change place pk F (here i α β (act α β (b⁻¹*a) (abroad i α β P)))=_
    rw [aligned_point pk ha,←here_abroad (i:=i) (act (α:cutField χ) (β:cutField χ) κ P),
      aligned_point pk hb,abroad_act he,hκ]
    change (Disk.overA pk.disk β).symm ((diagram α β).r dyad
      (act α β a (act α β (b⁻¹*a) _)))=
      (Disk.overA pk.disk β).symm ((diagram α β).r dyad
      (act α β b (act α β ((b⁻¹*a)*(b⁻¹*a)) _)))
    rw [←act_mul,←act_mul,show b*((b⁻¹*a)*(b⁻¹*a))=a*(b⁻¹*a) by group]
  have hκ' (v:ℕ→Geom (α:cutField χ) (β:cutField χ)) (j:ℕ) :
      skew (α:cutField χ) (β:cutField χ) u (n+1) κ v j=act (α:cutField χ) (β:cutField χ) κ (v j):=by
    rw [skew_apply,Finset.sum_eq_single 0]
    · simp
    · intro l _ hl
      rw [hs,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hl)]
      simp
    simp
  have hw:edge (α:cutField χ) (β:cutField χ) u (n+1) (x κ)∈Walls (α:cutField χ) (β:cutField χ) u (n+1) e:=
    ⟨x κ,(hx.support κ (Subgroup.mem_top _)).tail,(hx.support κ (Subgroup.mem_top _)).kill,rfl⟩
  suffices H:locate pk F (opposite A i (b⁻¹*a) x)-locate pk F' x=
      locate pk F' (edge (α:cutField χ) (β:cutField χ) u (n+1) (x κ)) by rw [H];exact locate_wall pk F' hw
  funext σ j
  have hh:=congrArg (fun y=>y j) (congrArg x (hk σ))
  simp only [hx.law _ (Subgroup.mem_top _) _ (Subgroup.mem_top _),Pi.add_apply,hκ'] at hh
  change place pk F (face i α β (b⁻¹*a) (x (turn A (b⁻¹*a) (resGal F σ)) j))-
    place pk F' (x (resGal F' σ) j)=place pk F' (edge (α:cutField χ) (β:cutField χ) u (n+1) (x κ) (resGal F' σ) j)
  rw [hP,←map_sub,edge_apply,Pi.sub_apply,eq_sub_of_add_eq hh]
  congr 1
  abel

theorem mirror (pk:Packet α β) {d:ℚ} (hd:d<0) (hχ:Cuts d χ) (he:Intertwines i ρ) (hc:Continuous ρ)
    (hf:F≠F') (hs:Signed r s ψ)
    (hx:Ready ⊤ (fun σ=>((ψ (ρ σ))⁻¹).toAdd.val) (n+1) e x)
    (ho:∀σ∈outside ρ r S,x σ=0) :
    ∃y:Row (α:cutField χ) (β:cutField χ),
      Ready ⊤ (fun σ=>(ψ (ρ σ)).toAdd.val) (n+1) e y ∧
      (∀σ∈outside ρ r S,y σ=0) ∧
      locate pk F' y=locate pk F x ∧
      locate pk F y-locate pk F' x∈ReciprocalSums.DescentCohomology.Bank.Walls ((β/α:ℚ):k) (fun σ=>(ψ (ρ (resGal F σ))).toAdd.val) (n+1) e ∧
      ((∃P:Geom (α:cutField χ) (β:cutField χ),(2:ℕ)^e • P=0 ∧ ∀σ,x σ n=act (α:cutField χ) (β:cutField χ) σ P-P)→
        ∃P:Geom (α:cutField χ) (β:cutField χ),(2:ℕ)^e • P=0 ∧ ∀σ,y σ n=act (α:cutField χ) (β:cutField χ) σ P-P):=by
  obtain ⟨A⟩:=ReciprocalSums.EllipticCurves.Tower.Binary.Port.anchor he hc
  obtain ⟨a,ha⟩:=align i F
  obtain ⟨b,hb⟩:=align i F'
  let z:=b⁻¹*a
  have hz:z∉(cutField χ).fixingSubgroup:=by
    rw [cut_fixing]
    change χ (b⁻¹*a)≠1
    rw [map_mul,map_inv,Ne,inv_mul_eq_one]
    exact (ha.sign hb hf).symm
  have hi:z⁻¹∉(cutField χ).fixingSubgroup:=by
    intro hx'
    have hx'':=(cutField χ).fixingSubgroup.inv_mem hx'
    rw [inv_inv] at hx''
    exact hz hx''
  have hu (σ:Γ (cutField χ)) : ((ψ (ρ (turn A z σ)))⁻¹).toAdd.val=(ψ (ρ σ)).toAdd.val:=by
    have hh:=hs.2.2.2 z⁻¹ hi (ρ σ) (ρ (turn A z σ)) (by rw [through,inv_inv])
    rw [hh,inv_inv]
  refine ⟨opposite A i z x,ready_opposite A he hc hu hx,?_,actual_alignment A pk he ha hb,?_,
    tip_opposite A he z⟩
  · intro σ hσ
    funext j
    unfold opposite
    rw [ho _ (turn_out A z hσ),Pi.zero_apply,map_zero]
  let κ:=A.pull (z*z)
  have hκ:(ρ κ).val=z*z:=by
    apply A.on_cut
    change χ (z*z)=1
    rw [map_mul]
    rcases Int.units_eq_one_or (χ z) with h|h <;> simp [h]
  have hκ':((ψ (ρ κ))⁻¹).toAdd.val=0:=by
    rw [square_quiet hd hχ hs hz _ hκ,inv_one]
    change (0:ZMod (2^h)).val=0
    simp
  have hv:(fun σ:Γ k=>(ψ (ρ (resGal F σ))).toAdd.val)=
      (fun σ=>((ψ (ρ σ))⁻¹).toAdd.val) ∘ resGal F':=by
    funext σ
    have hh:=hs.2.2.2 z hz (ρ (resGal F σ)) (ρ (resGal F' σ)) (by
      rw [←ha.restrict he,←hb.restrict he]
      dsimp [z]
      group)
    rw [Function.comp_apply,hh,inv_inv]
  rw [hv]
  exact flip_wall A pk he ha hb hκ hκ' hx


end ReciprocalSums.CrossPrime.Triad.Bank
end
