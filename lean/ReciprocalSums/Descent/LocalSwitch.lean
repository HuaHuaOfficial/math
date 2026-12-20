import ReciprocalSums.Descent.LocalBack
import ReciprocalSums.Descent.LocalSpin
import ReciprocalSums.RayClassGroups.Anti
import ReciprocalSums.RayClassGroups.Move

/-! Conjugating an actual Kummer row at the two specified embeddings.
One localization is literal.  At the other the correction is an honest
boundary in the same E[2^e] and at the same width. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Port
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Center ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing.Clock
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups IntermediateField WeierstrassCurve Filter Finset ReciprocalSums.ResidualRepresentations
open scoped Classical Topology
open ReciprocalSums.WeilPairing
local notation "k" => ℚ_[2]
variable {χ:Quad ℚ} {m:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k} {a b z:G} {n e h r:ℕ}
    {S:Finset ℕ}
    {x:Row (m:cutField χ)} {t u:Γ (cutField χ)→ℕ}
    {s:(cutField χ).fixingSubgroup}
    {ψ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Digit h}

lemma involution {d:ℚ} (hd:d<0) (hχ:Cuts d χ) :
    ∃w:G,w∉(cutField χ).fixingSubgroup ∧ w^2=1:=by
  obtain ⟨y,hy,hu⟩:=(Nat.card_eq_two_iff' 1).mp Compass.real_order
  let f:=twistedRes none (1:G)
  refine ⟨f y,?_,?_⟩
  · intro h
    rw [cut_fixing] at h
    have he:y∈decomp (cutGroup χ) none 1:=h
    rw [Compass.real_bot hd hχ] at he
    exact hy he
  have hy2:y^2=1:=by
    rw [pow_two]
    by_contra hn
    exact hy (mul_left_cancel ((hu _ hn).trans (mul_one _).symm))
  exact (map_pow f y 2).symm.trans ((congrArg f hy2).trans (map_one f))

lemma square_quiet {d:ℚ} (hd:d<0) (hχ:Cuts d χ)
    (hs:Signed r s ψ) (hz:z∉(cutField χ).fixingSubgroup)
    (w:(cutField χ).fixingSubgroup) (hw:w.val=z*z) : ψ w=1:=by
  obtain ⟨c,hc,hc'⟩:=involution hd hχ
  have hi:c⁻¹=c:=inv_eq_of_mul_eq_one_left ((pow_two c).symm.trans hc')
  rw [cut_fixing] at hc hz
  have hzc:z*c⁻¹∈(cutField χ).fixingSubgroup:=by
    rw [cut_fixing]
    change χ z≠1 at hz
    change χ c≠1 at hc
    change χ (z*c⁻¹)=1
    rw [map_mul,map_inv,(Int.units_eq_one_or (χ z)).resolve_left hz,
      (Int.units_eq_one_or (χ c)).resolve_left hc,mul_inv_cancel]
  let x₀:(cutField χ).fixingSubgroup:=⟨_,hzc⟩
  have hh:=hs.2.2.2 c (by rw [cut_fixing];exact hc) x₀ (x₀⁻¹*w) (by
    change (z*c⁻¹)⁻¹*w.val=c*(z*c⁻¹)*c⁻¹
    rw [hw,mul_inv_rev,inv_inv,hi]
    have hcc:c*c=1:=(pow_two c).symm.trans hc'
    calc
      _=c*z:=by group
      _=(c*z)*(c*c):=by rw [hcc,mul_one]
      _=_:=by group)
  rw [map_mul,map_inv] at hh
  exact mul_left_cancel (hh.trans (mul_one _).symm)

variable (A:Anchor χ ρ)

def turn (A:Anchor χ ρ) (z:G) (σ:Γ (cutField χ)) :
    Γ (cutField χ):=A.pull (z⁻¹*(ρ σ).val*z)

lemma through (z:G) (σ:Γ (cutField χ)) :
    (ρ (turn A z σ)).val=z⁻¹*(ρ σ).val*z:=by
  apply A.on_cut
  have h:(ρ σ).val∈cutGroup χ:=by rw [←cut_fixing];exact (ρ σ).property
  change χ (ρ σ).val=1 at h
  change χ (z⁻¹*(ρ σ).val*z)=1
  rw [map_mul,map_mul,map_inv,h,mul_one,inv_mul_cancel]

lemma turn_mul (he:Intertwines i ρ) (z:G) (σ τ:Γ (cutField χ)) :
    turn A z (σ*τ)=turn A z σ*turn A z τ:=by
  apply he.bijective.1
  apply Subtype.ext
  rw [through,map_mul,Subgroup.coe_mul,map_mul,Subgroup.coe_mul,through,through]
  group

lemma turn_out (z:G) {σ:Γ (cutField χ)} (hσ:σ∈outside ρ r S) :
    turn A z σ∈outside ρ r S:=by
  have h:=hσ.1
  rw [show (2:ZI)*(r:ZI)=((2*r:ℕ):ZI) by simp] at h
  constructor
  · rw [through,show (2:ZI)*(r:ZI)=((2*r:ℕ):ZI) by simp]
    simpa only [inv_inv] using (Off.conj_nat h z⁻¹)
  intro p hp hi
  rw [through] at hi
  apply hσ.2 p hp
  simpa only [show z*(z⁻¹*(ρ σ).val*z)*z⁻¹=(ρ σ).val by group] using at_conj hi z

def face (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (m:ℚ) (z:G) :
    Geom (m:cutField χ)→+Geom (m:cutField χ):=
  (here i m).comp ((actHom m z).comp (abroad i m))

def opposite (A:Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (z:G)
    (x:Row (m:cutField χ)) : Row (m:cutField χ):=
  fun σ j=>face i m z (x (turn A z σ) j)

lemma act_face (he:Intertwines i ρ) (z:G) (σ:Γ (cutField χ)) (P:Geom (m:cutField χ)) :
    face i m z (act (m:cutField χ) (turn A z σ) P)=
      act (m:cutField χ) σ (face i m z P):=by
  have inj:Function.Injective (here i m):=onPoints_injective i.toRingHom (by simp)
  have hinv:Function.Injective (abroad i m):=onPoints_injective i.symm.toRingHom (by simp)
  have h (Q:Geom m) : abroad i m (here i m Q)=Q:=by
    exact inj (here_abroad (i:=i) (here i m Q))
  apply hinv
  change abroad i m (here i m (act m z (abroad i m (act _ _ P))))=
    abroad i m (act _ σ (here i m (act m z (abroad i m P))))
  rw [h,abroad_act he,abroad_act he,h,through,←act_mul,←act_mul,
    show z*(z⁻¹*(ρ σ).val*z)=(ρ σ).val*z by group]

theorem ready_opposite (he:Intertwines i ρ) (hc:Continuous ρ)
    (hz:∀σ,u (turn A z σ)=t σ) (hx:Ready ⊤ u n e x) :
    Ready ⊤ t n e (opposite A i z x):=by
  refine ⟨fun g _=>?_,fun j g=>?_,fun g _ f _=>?_⟩
  · have h:=hx.support (turn A z g) (Subgroup.mem_top _)
    refine ⟨fun j hj=>?_,fun j=>?_⟩
    · exact (congrArg (face i m z) (h.tail j hj)).trans (map_zero _)
    exact (map_nsmul (face i m z) _ _).symm.trans
      ((congrArg (face i m z) (h.kill j)).trans (map_zero _))
  · have ht:Continuous (turn A z):=
      A.cont.comp ((continuous_const.mul (continuous_subtype_val.comp hc)).mul continuous_const)
    exact (ht.continuousAt.eventually (hx.loc j (turn A z g))).mono fun y h=>
      congrArg (face i m z) h
  funext j
  unfold opposite
  rw [turn_mul A he,hx.law _ (Subgroup.mem_top _) _ (Subgroup.mem_top _),
    Pi.add_apply,map_add,Pi.add_apply]
  simp only [skew_apply,hz,map_sum,map_nsmul,act_face A he]

theorem tip_opposite (he:Intertwines i ρ) (z:G)
    (hx:∃P:Geom (m:cutField χ),(2:ℕ)^e • P=0 ∧ ∀σ,x σ n=act _ σ P-P) :
    ∃P:Geom (m:cutField χ),(2:ℕ)^e • P=0 ∧ ∀σ,opposite A i z x σ n=act _ σ P-P:=by
  obtain ⟨P,hP,h⟩:=hx
  refine ⟨face i m z P,by rw [←map_nsmul,hP,map_zero],fun σ=>?_⟩
  unfold opposite
  rw [h,map_sub,act_face A he]

theorem actual_alignment (he:Intertwines i ρ) (ha:Aligned i F a) (hb:Aligned i F' b) :
    locate m F' (opposite A i (b⁻¹*a) x)=locate m F x:=by
  funext σ j
  have ht:turn A (b⁻¹*a) (resGal F' σ)=resGal F σ:=by
    apply he.bijective.1
    apply Subtype.ext
    rw [through,←ha.restrict he,←hb.restrict he]
    group
  change place m F' (here i m (act m (b⁻¹*a)
      (abroad i m (x (turn A (b⁻¹*a) (resGal F' σ)) j))))=
    place m F (x (resGal F σ) j)
  rw [ht,←hb.point]
  change mapGeom (Rat.castHom k) m (act m b (act m (b⁻¹*a) _))=_
  rw [←act_mul,mul_inv_cancel_left]
  exact (ha.point _).trans (congrArg (place m F) (here_abroad _))

theorem flip_wall (he:Intertwines i ρ) (ha:Aligned i F a) (hb:Aligned i F' b)
    {κ:Γ (cutField χ)} (hκ:(ρ κ).val=(b⁻¹*a)*(b⁻¹*a)) (hs:u κ=0)
    (hx:Ready ⊤ u (n+1) e x) :
    locate m F (opposite A i (b⁻¹*a) x)-locate m F' x ∈ Walls (m:k) (u ∘ resGal F') (n+1) e:=by
  have hk (σ:Γ k) : κ*turn A (b⁻¹*a) (resGal F σ)=resGal F' σ*κ:=by
    apply he.bijective.1
    apply Subtype.ext
    rw [map_mul,map_mul,Subgroup.coe_mul,Subgroup.coe_mul,through,hκ,
      ←ha.restrict he,←hb.restrict he]
    group
  have hP (P:Geom (m:cutField χ)) : place m F (face i m (b⁻¹*a) P)=
      place m F' (act (m:cutField χ) κ P):=by
    change place m F (here i m (act m (b⁻¹*a) (abroad i m P)))=_
    rw [←ha.point,←here_abroad (i:=i) (act (m:cutField χ) κ P),←hb.point,abroad_act he,hκ]
    change mapGeom (Rat.castHom k) m (act m a (act m (b⁻¹*a) _))=
      mapGeom (Rat.castHom k) m (act m b (act m ((b⁻¹*a)*(b⁻¹*a)) _))
    rw [←act_mul,←act_mul,show b*((b⁻¹*a)*(b⁻¹*a))=a*(b⁻¹*a) by group]
  have hκ' (v:ℕ→Geom (m:cutField χ)) (j:ℕ) :
      skew _ u (n+1) κ v j=act _ κ (v j):=by
    rw [skew_apply,Finset.sum_eq_single 0]
    · simp
    · intro l _ hl
      rw [hs,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hl),zero_smul]
    simp
  have hw:edge (m:cutField χ) u (n+1) (x κ)∈Walls (m:cutField χ) u (n+1) e:=
    ⟨x κ,(hx.support κ (Subgroup.mem_top _)).tail,(hx.support κ (Subgroup.mem_top _)).kill,rfl⟩
  suffices H:locate m F (opposite A i (b⁻¹*a) x)-locate m F' x=
      locate m F' (edge (m:cutField χ) u (n+1) (x κ)) by rw [H];exact locate_wall F' hw
  funext σ j
  have hh:=congrArg (fun y=>y j) (congrArg x (hk σ))
  simp only [hx.law _ (Subgroup.mem_top _) _ (Subgroup.mem_top _),Pi.add_apply,hκ'] at hh
  change place m F (face i m (b⁻¹*a) (x (turn A (b⁻¹*a) (resGal F σ)) j))-
    place m F' (x (resGal F' σ) j)=place m F' (edge _ u (n+1) (x κ) (resGal F' σ) j)
  rw [hP,←map_sub,edge_apply,Pi.sub_apply,eq_sub_of_add_eq hh]
  congr 1
  abel

theorem mirror {d:ℚ} (hd:d<0) (hχ:Cuts d χ) (he:Intertwines i ρ) (hc:Continuous ρ)
    (hf:F≠F') (hs:Signed r s ψ)
    (hx:Ready ⊤ (fun σ=>((ψ (ρ σ))⁻¹).toAdd.val) (n+1) e x)
    (ho:∀σ∈outside ρ r S,x σ=0) :
    ∃y:Row (m:cutField χ),
      Ready ⊤ (fun σ=>(ψ (ρ σ)).toAdd.val) (n+1) e y ∧
      (∀σ∈outside ρ r S,y σ=0) ∧
      locate m F' y=locate m F x ∧
      locate m F y-locate m F' x∈Walls (m:k) (fun σ=>(ψ (ρ (resGal F σ))).toAdd.val) (n+1) e ∧
      ((∃P:Geom (m:cutField χ),(2:ℕ)^e • P=0 ∧ ∀σ,x σ n=act _ σ P-P)→
        ∃P:Geom (m:cutField χ),(2:ℕ)^e • P=0 ∧ ∀σ,y σ n=act _ σ P-P):=by
  obtain ⟨A⟩:=anchor he hc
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
  refine ⟨opposite A i z x,ready_opposite A he hc hu hx,?_,actual_alignment A he ha hb,?_,
    tip_opposite A he z⟩
  · intro σ hσ
    funext j
    unfold opposite
    rw [ho _ (turn_out A z hσ),Pi.zero_apply,map_zero]
    <;> rfl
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
  exact flip_wall A he ha hb hκ hκ' hx

end ReciprocalSums.EllipticCurves.Tower.Binary.Port
