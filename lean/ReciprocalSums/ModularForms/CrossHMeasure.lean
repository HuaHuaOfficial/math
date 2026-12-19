import ReciprocalSums.ModularForms.CrossHDeduct
import ReciprocalSums.LevelStructures.CrossKDMeter

/-! Measure the opposite board directly on the two-root coefficient module. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.CrossPrime.Triad
namespace Braid
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.Frobenius (GI AA AbsoluteFrob ZI)
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Wave Hand Dial point neutral)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary Filter
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.Radial (phase pin_count)
open ReciprocalSums.DescentCohomology.Braid (Motion roll roll_motion roll_actual roll_quiet)
open ReciprocalSums.CrossPrime.Triad.Radial
open ReciprocalSums.CrossPrime.Triad.Duo
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {α β d:ℚ} {h e n k C C₀:ℕ} {S:Finset ℕ} {r l:ℕ} {ε:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {a:Address n h→Q.space k} {b:Γ ℚ→Address n h}
    {P D:Address n h→Geom α β} {u t:G₂→Address n h}
    (M:Dial (Q.Index k) (Q.space k))
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:Unram.L}
    {Z:Points (α:C₂) (β:C₂)→+C₂} {z:Q.space k}

theorem opposite_board (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (ha:Aligned i F₁ a₀) (hbb:χ b₀=χ a₀)
    (hb:Motion (cutGroup χ) b)
    (ho:∀g,u g+t g=0) (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+b g)):
    ∃Y:Triad.Duo.Board (α:k₂) (β:k₂) t e,(∀j,Y.val j=branchAt α β b₀ (D (-j))) ∧
      ∀j,(2:ℕ)^e • Y.val j=branchAt α β b₀ (P (-j)):=by
  have heq (g:G₂):b (twistedRes dyad a₀⁻¹ g)+t g=0:=by
    change (b ∘ twistedRes dyad a₀⁻¹) g+t g=0
    rw [hr,ho]
  refine ⟨⟨_,actual_board he ha hbb hb hD hp heq⟩,fun j=>rfl,fun j=>?_⟩
  change (2:ℕ)^e • branchAt α β b₀ (D (-j))=_
  rw [←map_nsmul,hD]

theorem meter_family {ι U:Type}
    (hd:d<0) (hχ:Cuts d χ) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (ha:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (ho:∀g,u g+t g=0) (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+b g))
    (hM:Triad.Duo.Physical.Marks Q (show (α:k₂)≠0 from ReciprocalSums.EllipticCurves.place_ne_zero dyad hα) (show (β:k₂)≠0 from ReciprocalSums.EllipticCurves.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (ReciprocalSums.EllipticCurves.placeMap dyad).injective.ne hl) M a
      (fun j=>branchAt α β b₀ (P (-j))) t e C₀ γ ζ f x Z z)
    {R:ι→Tape (α:cutField χ) (β:cutField χ) (Q.raised k)}
    (hx:∀j,Strict (α:cutField χ) (β:cutField χ) s v B F₂ (Q.raised k) e (R j))
    (q:ι→U)
    (hfee:∀j l,q j=q l→∀c:Q.space k,∀r:ℕ,∀[Fact r.Prime],r≠2→∀z':Γ ℚ,
      Invoice (cutGroup χ) b e C (strand A i α β a (R j-R l) c)
        (shiftedPair α β b (orient α β a₀ b₀ D)) r z') :
    ∃(hv:Wave e a) (hu:Hand u) (D₀:Triad.Duo.Board (α:k₂) (β:k₂) u e),
      UnitRow α β γ ζ Z f x h u (halfAddress n h) a e D₀ ∧
      ∃φ:ι→Fin (2^(e*(Fintype.card (Q.Index k)-imageRank z)+C₀)),
        ∀j l,q j=q l→φ j=φ l→∃v₀ w,
        (2:ℕ)^C • (hx j).atSite F₁-(2:ℕ)^C • (hx l).atSite F₁=
        (Triad.Duo.Dial.source M) a v₀ D₀+point (rotor (show (α:k₂)≠0 from ReciprocalSums.EllipticCurves.place_ne_zero dyad hα) (show (β:k₂)≠0 from ReciprocalSums.EllipticCurves.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (ReciprocalSums.EllipticCurves.placeMap dyad).injective.ne hl) hv hu) w:=by
  obtain ⟨hv,ht,h⟩:=hM
  have hu:=hb.as_hand he ha hr
  obtain ⟨⟨D₀,h₀⟩,bound⟩:=h u hu ho
  obtain ⟨Y,hY,hY'⟩:=opposite_board he ha hbb hb ho hr hD hp
  refine ⟨hv,hu,D₀,h₀,?_⟩
  exact deduct A M hd hχ hα hm hl he ha hF hbb hv hb hw hu ht ho hr hD hp
    Y hY D₀ (fun W=>bound D₀ h₀ Y hY' W) hx q hfee
end Braid
end ReciprocalSums.CrossPrime.Triad

end
