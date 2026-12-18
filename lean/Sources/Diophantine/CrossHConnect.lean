import DotsCrossHReceipt

/-! Use the other strict place to neutralize the actual local F₁ cup. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DotsLift.CrossPrime.Triad
namespace Braid
open AstraSelmer (Γ Ω ι Quad Cuts resGal)
open G5.AstraFrob (GI AA AbsoluteFrob ZI)
open DotsCurve.Center (cutGroup cutField)
open DotsCurve.Tower DotsCurve.Tower.Binary
open DotsCurve.Tower.Binary.Port (Aligned)
open DotsCurve.Tower.Binary.Duo (Wave Hand Dial point neutral)
open DotsCT.Pass DotsCT.Movement DotsCT.LocalTwo DotsCurve.Horizontal
open DotsCT.LocalTwo.Unram DotsCT.LocalTwo.Unram.Generator
open AstraRay AstraResidual AstraTame G5.AstraPrimary Filter
open DotsCT.Pass.Lens (Address)
open DotsCT.Tame DotsCT.First G5.AstraOnePlace
open DotsCT.Radial (phase pin_count)
open DotsCT.Braid (Motion roll roll_motion roll_actual roll_quiet)
open DotsLift.CrossPrime.Triad.Radial
open DotsLift.CrossPrime.Triad.Duo
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]
local notation "O" => ℤ_[2]

open DotsCurve.Tower.Binary.Port (align)
open DotsCurve.Tower.Binary.Compass (OddZero)
section Opposite
variable {χ:Quad ℚ} {α β d:ℚ} {I:Type} [AddCommGroup I] [Fintype I] {e n:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:DotsCurve.Tower.Binary.Port.Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:Polynomial (Store n)} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {X:Tape (α:cutField χ) (β:cutField χ) p} {a:I→AdjoinRoot p} {b:Γ ℚ→I}
    {P D:I→Geom α β} {u t:G₂→I}
    {J:Type} [Fintype J] (M:DotsCurve.Tower.Binary.Duo.Dial J (AdjoinRoot p))

theorem connect
    (hd:d<0) (hχ:Cuts d χ) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (he:AstraRay.Intertwines i ρ) (ha:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hv:Wave e a) (hx:Strict (α:cutField χ) (β:cutField χ) s v B F₂ p e X)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase p s v (A.pull g))
    (hu:Hand u) (ht:Hand t) (ho:∀g,u g+t g=0) (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+b g))
    (Y:Triad.Duo.Board (α:k₂) (β:k₂) t e) (hY:∀j,Y.val j=branchAt α β b₀ (D (-j)))
    (c:AdjoinRoot p)
    (hod:OddZero χ (2^e)
      (braid hα hm hl b e (strand A i α β a X c) (shiftedPair α β b (orient α β a₀ b₀ D)))):
    neutral e (((Triad.Duo.Dial.pair M) (DotsCurve.place_ne_zero dyad hα) (DotsCurve.place_ne_zero dyad hm) ((DotsCurve.placeMap dyad).injective.ne hl) hv hu ht ho).cup
      (hx.atSite F₁) ((Triad.Duo.Dial.source M) a c Y)):=by
  obtain ⟨z,hz⟩:=align i F₂
  have hn:χ a₀⁻¹≠χ z⁻¹:=by rw [map_inv,map_inv,Ne,inv_inj];exact ha.sign hz hF
  have hi (g:G₂):twistedRes dyad z⁻¹ g∈cutGroup χ:=by
    change z⁻¹*resGal (Rat.castHom k₂) g*(z⁻¹)⁻¹∈cutGroup χ
    rw [inv_inv]
    exact hz.inside he g
  have hr' (g:G₂):b (twistedRes dyad a₀⁻¹ g)+t g=0:=by
    change (b ∘ twistedRes dyad a₀⁻¹) g+_=0
    rw [hr,ho]
  have h:=to_other hα hm hl hd hχ hi hn hb (strand_thread A he hv hx hw c)
    (oriented_thread hb hbb hD hp) hod (strand_zero A he hz hx a c)
  rw [hr,strand_place A he ha hx,pair_place a₀ b₀ D hr',←funext hY] at h
  exact local_receipt M _ _ _ hv hu ht ho _ c Y h
end Opposite
section Degree
variable {χ:Quad ℚ} {α β d:ℚ} {I:Type} [AddCommGroup I] [Fintype I] {e n:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:DotsCurve.Tower.Binary.Port.Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {k:ℕ} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {X:Tape (α:cutField χ) (β:cutField χ) (Q.raised k)} {a:I→(Q.space k)} {b:Γ ℚ→I}
    {P D:I→Geom α β} {u t:G₂→I}
    {J:Type} [Fintype J] (M:DotsCurve.Tower.Binary.Duo.Dial J ((Q.space k)))
theorem connect_charged {C:ℕ}
    (hd:d<0) (hχ:Cuts d χ) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (he:AstraRay.Intertwines i ρ) (ha:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hv:Wave e a) (hx:Strict (α:cutField χ) (β:cutField χ) s v B F₂ (Q.raised k) e X)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (hu:Hand u) (ht:Hand t) (ho:∀g,u g+t g=0) (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+b g))
    (Y:Triad.Duo.Board (α:k₂) (β:k₂) t e) (hY:∀j,Y.val j=branchAt α β b₀ (D (-j)))
    (c:(Q.space k))
    (hod:∀r:ℕ,∀[Fact r.Prime],r≠2→∀z:Γ ℚ,
      Invoice (cutGroup χ) b e C (strand A i α β a X c) (shiftedPair α β b (orient α β a₀ b₀ D)) r z):
    neutral e (((Triad.Duo.Dial.pair M) (show (α:k₂)≠0 from DotsCurve.place_ne_zero dyad hα) (show (β:k₂)≠0 from DotsCurve.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (DotsCurve.placeMap dyad).injective.ne hl) hv hu ht ho).cup
      ((hx.times ((2:ℕ)^C)).atSite F₁) ((Triad.Duo.Dial.source M) a c Y)):=by
  apply connect A M hd hχ hα hm hl he ha hF hbb hv (hx.times ((2:ℕ)^C)) hb hw hu ht ho hr hD hp Y hY c
  rw [strand_smul]
  exact invoices hα hm hl hb (strand_thread A he hv hx hw c) (oriented_thread hb hbb hD hp) hod


theorem at_one
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (he:AstraRay.Intertwines i ρ) (ha:Aligned i F₁ a₀)
    (hv:Wave e a) (hx:Strict (α:cutField χ) (β:cutField χ) s v B F₂ (Q.raised k) e X)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (hu:Hand u) (hr:b ∘ twistedRes dyad a₀⁻¹=u):
    DotsCurve.Tower.Binary.Duo.One
      (rotor (show (α:k₂)≠0 from DotsCurve.place_ne_zero dyad hα) (show (β:k₂)≠0 from DotsCurve.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (DotsCurve.placeMap dyad).injective.ne hl) hv hu) (hx.atSite F₁):=by
  obtain ⟨basis⟩:=Q.register k
  apply hx.atSite_one F₁ basis _ _ _ hv hu
  intro g
  have hi:twistedRes dyad a₀⁻¹ g∈cutGroup χ:=by
    change a₀⁻¹*resGal (Rat.castHom k₂) g*(a₀⁻¹)⁻¹∈cutGroup χ
    rw [inv_inv]
    exact ha.inside he g
  exact (congrArg a (congrFun hr.symm g)).trans ((hw _ hi).trans
    (congrArg (phase (Q.raised k) s v) (ha.at_return A he g)))

omit [Fintype I] in
theorem atSite_scaled {Z:Tape (α:cutField χ) (β:cutField χ) (Q.raised k)}
    (hx:Strict (α:cutField χ) (β:cutField χ) s v B F₂ (Q.raised k) e X)
    (hz:Strict (α:cutField χ) (β:cutField χ) s v B F₂ (Q.raised k) e Z)
    (F₁:cutField χ→+*k₂) (C:ℕ) :
    (((hx.difference hz).times C).atSite F₁)=C • hx.atSite F₁-C • hz.atSite F₁:=by
  funext g
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  simp only [Pi.sub_apply,Pi.smul_apply,AddMonoidHom.sub_apply,AddMonoidHom.nsmul_apply,
    Strict.atSite_apply,map_nsmul,map_sub,smul_sub] <;> rfl

end Degree

end Braid
end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.Braid.connect
#print axioms DotsLift.CrossPrime.Triad.Braid.connect_charged
#print axioms DotsLift.CrossPrime.Triad.Braid.at_one
#print axioms DotsLift.CrossPrime.Triad.Braid.atSite_scaled
end
