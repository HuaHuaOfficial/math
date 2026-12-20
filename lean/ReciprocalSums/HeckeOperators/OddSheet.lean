import ReciprocalSums.HeckeOperators.OddTrace
/-! One true simultaneous dyadic clock for all addresswise odd averages. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
namespace ReciprocalSums.DescentCohomology.Braid.OddDeck
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.TateModule ReciprocalSums.Frobenius Filter
open scoped Classical Topology
variable {χ:Quad ℚ} {m:ℚ} {e:ℕ}
    {I:Type} [AddCommGroup I] {b:GI→I} {U:Axes (Geom m)} {τ:GI}
    {P Q:I→Geom m} {Z:GI→I→Geom m}


local notation "G₂" => Γ ℚ_[2]
local notation "k₂" => ℚ_[2]
variable [Fintype I]

theorem sheet (d:Base m U χ τ) (hb:Motion (cutGroup χ) b)
    (hz:TwistedDescent χ b e P Q Z) (a:GI)
    (ha:∀g:G₂,twistedRes dyad a⁻¹ g∈cutGroup χ) (L:Set G₂)
    (hfix:∀g∈L,b (twistedRes dyad a⁻¹ g)=0 ∧ ∀j,
      act m (twistedRes dyad a⁻¹ g) (P j)=P j) :
    ∃(B:Type) (_:AddCommGroup B) (_:Finite B) (φ:G₂→B) (D:I→Geom (m:k₂)),
      Hand φ ∧ (∀g∈L,φ g=0) ∧ ∀g,φ g=0→∀j,
       twistedPoint dyad a⁻¹ m (Z (twistedRes dyad a⁻¹ g) j)=
       act (m:k₂) g (D j)-D j:=by
  choose B c fin h r π D hcard hr hπ he using fun j=>average d hb hz j
  let (j:I) : CommGroup (B j) := c j
  let (j:I) : Finite (B j) := fin j
  let ι:G₂→*cutGroup χ:=(twistedRes dyad a⁻¹).toMonoidHom.codRestrict _ ha
  let φ:G₂→(∀j,Additive (B j)):=fun g j=>Additive.ofMul (π j (ι g))
  let ψ:Geom m→+Geom (m:k₂):=twistedPoint dyad a⁻¹ m
  let N (j:I):=Nat.gcdA (r j) (2^e)
  have null (g:G₂) (h0:b (twistedRes dyad a⁻¹ g)=0)
      (hp:∀j,act m (twistedRes dyad a⁻¹ g) (P j)=P j) : φ g=0:=by
    funext j
    change Additive.ofMul (π j (ι g))=0
    have hx:π j (ι g)=1:=hπ j (ι g) h0 ⟨1,odd_one,by rw [pow_one];exact hp j⟩
    rw [hx]
    rfl
  have add (g f:G₂):φ (g*f)=φ g+φ f:=by
    funext j
    change Additive.ofMul (π j (ι (g*f)))=_
    rw [map_mul,map_mul]
    rfl
  refine ⟨_,inferInstance,inferInstance,φ,fun j=>N j • ψ (D j),
    ⟨?_,add,?_⟩,fun g hg=>null g (hfix g hg).1 (hfix g hg).2,?_⟩
  · intro g
    have h₁:Tendsto (fun f:G₂=>twistedRes dyad a⁻¹ (f*g⁻¹)) (𝓝 g) (𝓝 1):=by
      have hc:Continuous (fun f:G₂=>twistedRes dyad a⁻¹ (f*g⁻¹)):=
        (twistedRes dyad a⁻¹).continuous.comp (continuous_id.mul continuous_const)
      have hv:twistedRes dyad a⁻¹ (g*g⁻¹)=1:=by
        rw [mul_inv_cancel]
        exact (twistedRes dyad a⁻¹).toMonoidHom.map_one
      have ht:=hc.tendsto g
      change Tendsto _ _ (𝓝 (twistedRes dyad a⁻¹ (g*g⁻¹))) at ht
      rw [hv] at ht
      exact ht
    have hx (j:I):∀ᶠ f:G₂ in 𝓝 g,act m (twistedRes dyad a⁻¹ (f*g⁻¹)) (P j)=P j:=
      h₁.eventually (act_stabilizer (P j))
    filter_upwards [h₁.eventually (hb.near 1),eventually_all.mpr hx] with f hf hP
    have hn:=null (f*g⁻¹) (hf.trans hb.id) hP
    have hA:=add (f*g⁻¹) g
    rwa [inv_mul_cancel_right,hn,zero_add] at hA
  · refine ⟨∑j,h j,?_⟩
    intro g
    funext j
    rw [Pi.smul_apply]
    have hle:h j ≤ ∑i,h i:=Finset.single_le_sum (f:=h)
      (fun i _=>Nat.zero_le _) (Finset.mem_univ j)
    obtain ⟨l,hl⟩:=Nat.exists_eq_add_of_le hle
    rw [hl,add_comm,pow_add,mul_smul,←hcard j]
    have hj:Nat.card (B j) • (φ g j)=0:=by
      exact card_nsmul_eq_zero'
    rw [hj,smul_zero]
    rfl
  intro g hg j
  have hg':π j (ι g)=1:=congrArg Additive.toMul (congrFun hg j)
  have hD:=congrArg ψ (he j (ι g) hg').2
  change twistedPoint dyad a⁻¹ m (act m (twistedRes dyad a⁻¹ g) (D j)-D j)=
    twistedPoint dyad a⁻¹ m (r j • Z (twistedRes dyad a⁻¹ g) j) at hD
  erw [map_sub,twisted_action dyad a⁻¹ g,map_nsmul] at hD
  have hcap:(2:ℕ)^e • ψ (Z (twistedRes dyad a⁻¹ g) j)=0:=by
    rw [←map_nsmul,hz.thread.apt _ (ha g),map_zero]
  have hw:=odd_back (hr j) _ hcap
  change ψ (Z (twistedRes dyad a⁻¹ g) j)=actHom (m:k₂) g (N j • ψ (D j))-N j • ψ (D j)
  rw [map_zsmul,←smul_sub]
  change actHom (m:k₂) g (ψ (D j))-ψ (D j)=r j • ψ (Z (twistedRes dyad a⁻¹ g) j) at hD
  rw [hD]
  exact hw.symm

end ReciprocalSums.DescentCohomology.Braid.OddDeck
end
