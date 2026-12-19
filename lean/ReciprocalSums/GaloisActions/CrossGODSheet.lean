import ReciprocalSums.LevelStructures.CrossKOrbit
import ReciprocalSums.Descent.QuadraticForms.Hole
import ReciprocalSums.GaloisActions.CrossGODTrace
/-! One true simultaneous dyadic clock for all addresswise odd averages. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
namespace ReciprocalSums.CrossPrime.Triad.Braid.OddDeck
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.DescentCohomology.Braid (Motion)
open ReciprocalSums.EllipticCurves.Tower.Binary (dyad)
open ReciprocalSums.DescentCohomology.Braid.OddDeck (odd_back)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Hand)
open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.Frobenius Filter
open ReciprocalSums.TateModule (Axes)
open scoped Classical Topology
variable {χ:Quad ℚ} {α β:ℚ} {e:ℕ}
    {I:Type} [AddCommGroup I] {b:GI→I} {U:Axes (Geom α β)} {τ:GI}
    {P Q:I→Geom α β} {Z:GI→I→Geom α β}


local notation "G₂" => Γ ℚ_[2]
local notation "k₂" => ℚ_[2]
variable [Fintype I]

theorem sheet (d:Base α β U χ τ) (hb:Motion (cutGroup χ) b)
    (hz:TwistedDescent χ b e P Q Z) (a:GI)
    (ha:∀g:G₂,twistedRes dyad a⁻¹ g∈cutGroup χ) (L:Set G₂)
    (hfix:∀g∈L,b (twistedRes dyad a⁻¹ g)=0 ∧ ∀j,
      G5.CTSk.act (stable α β) (twistedRes dyad a⁻¹ g) (P j)=P j) :
    ∃(B:Type) (_:AddCommGroup B) (_:Finite B) (φ:G₂→B) (D:I→Geom (α:k₂) (β:k₂)),
      Hand φ ∧ (∀g∈L,φ g=0) ∧ ∀g,φ g=0→∀j,
       Triad.place α β dyad a⁻¹ (Z (twistedRes dyad a⁻¹ g) j)=
       G5.CTSk.act (stable (α:k₂) (β:k₂)) g (D j)-D j:=by
  choose B c fin h r π D hcard hr hπ he using fun j=>average d hb hz j
  let (j:I) : CommGroup (B j) := c j
  let (j:I) : Finite (B j) := fin j
  let ι:G₂→*cutGroup χ:=(twistedRes dyad a⁻¹).toMonoidHom.codRestrict _ ha
  let φ:G₂→(∀j,Additive (B j)):=fun g j=>Additive.ofMul (π j (ι g))
  let ψ:Geom α β→+Geom (α:k₂) (β:k₂):=Triad.place α β dyad a⁻¹
  let N (j:I):=Nat.gcdA (r j) (2^e)
  have null (g:G₂) (h0:b (twistedRes dyad a⁻¹ g)=0)
      (hp:∀j,G5.CTSk.act (stable α β) (twistedRes dyad a⁻¹ g) (P j)=P j) : φ g=0:=by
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
    have hx (j:I):∀ᶠ f:G₂ in 𝓝 g,G5.CTSk.act (stable α β) (twistedRes dyad a⁻¹ (f*g⁻¹)) (P j)=P j:=
      h₁.eventually (G5.CTSk.act_stabilizer (stable α β) (P j))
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
  change Triad.place α β dyad a⁻¹ (G5.CTSk.act (stable α β) (twistedRes dyad a⁻¹ g) (D j)-D j)=
    Triad.place α β dyad a⁻¹ (r j • Z (twistedRes dyad a⁻¹ g) j) at hD
  erw [map_sub,Triad.place_act dyad a⁻¹ g,map_nsmul] at hD
  have hcap:(2:ℕ)^e • ψ (Z (twistedRes dyad a⁻¹ g) j)=0:=by
    rw [←map_nsmul,hz.thread.apt _ (ha g),map_zero]
  have hw:=odd_back (hr j) _ hcap
  change ψ (Z (twistedRes dyad a⁻¹ g) j)=G5.CTSk.actHom (stable (α:k₂) (β:k₂)) g (N j • ψ (D j))-N j • ψ (D j)
  rw [map_zsmul]
  change G5.CTSk.actHom (stable (α:k₂) (β:k₂)) g (ψ (D j))-ψ (D j)=r j • ψ (Z (twistedRes dyad a⁻¹ g) j) at hD
  exact hw.symm.trans ((congrArg (fun t : Geom (α:k₂) (β:k₂) => N j • t) hD.symm).trans
    (smul_sub (N j) (G5.CTSk.actHom (stable (α:k₂) (β:k₂)) g (ψ (D j))) (ψ (D j))))

end ReciprocalSums.CrossPrime.Triad.Braid.OddDeck
end
