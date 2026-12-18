import DotsCrossHMeasure

/-! Meter the rim of the simultaneous family. -/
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
variable {χ:Quad ℚ} {α β d:ℚ} {h e n k C C₀:ℕ} {S:Finset ℕ} {r l:ℕ} {ε:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:DotsCurve.Tower.Binary.Port.Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {a:Address n h→Q.space k} {b:Γ ℚ→Address n h}
    {P D:Address n h→Geom α β} {u t:G₂→Address n h}
    (M:Dial (Q.Index k) (Q.space k))
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:Unram.L}
    {Z:Points (α:C₂) (β:C₂)→+C₂} {z:Q.space k}

theorem meter_rim {ι U:Type}
    (hd:d<0) (hχ:Cuts d χ) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (he:AstraRay.Intertwines i ρ) (hρ:Function.Surjective ρ)
    (ha:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hp':r.Prime) (sm:RadicalFrame α β) (hB:divisors (Geometry.bad α β) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (hz:∀g∈cutGroup χ,A.pull g∈outside ρ r S→b g=0)
    (ho:∀g,u g+t g=0) (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+b g))
    (hM:Triad.Duo.Physical.Marks Q (show (α:k₂)≠0 from DotsCurve.place_ne_zero dyad hα) (show (β:k₂)≠0 from DotsCurve.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (DotsCurve.placeMap dyad).injective.ne hl) M a
      (fun j=>branchAt α β b₀ (P (-j))) t e C₀ γ ζ f x Z z)
    {R:ι→Tape (α:cutField χ) (β:cutField χ) (Q.raised k)}
    (hx:∀j,Strict (α:cutField χ) (β:cutField χ) s v (outside ρ r S) F₂ (Q.raised k) e (R j))
    (q:ι→U)
    (hfee:∀j l,q j=q l→∀c:Q.space k,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':Γ ℚ,
      p'∈S ∨ p'=r→Invoice (cutGroup χ) b e C (strand A i α β a (R j-R l) c)
        (shiftedPair α β b (orient α β a₀ b₀ D)) p' z') :
    ∃(hv:Wave e a) (hu:Hand u) (D₀:Triad.Duo.Board (α:k₂) (β:k₂) u e),
      UnitRow α β γ ζ Z f x h u (halfAddress n h) a e D₀ ∧
      ∃φ:ι→Fin (2^(e*(Fintype.card (Q.Index k)-imageRank z)+C₀)),
        ∀j l,q j=q l→φ j=φ l→
        let X:=(2:ℕ)^C • (hx j).atSite F₁-(2:ℕ)^C • (hx l).atSite F₁
        (∃v₀ w,X=(Triad.Duo.Dial.source M) a v₀ D₀+
          point (rotor (show (α:k₂)≠0 from DotsCurve.place_ne_zero dyad hα) (show (β:k₂)≠0 from DotsCurve.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (DotsCurve.placeMap dyad).injective.ne hl) hv hu) w) ∧
        ∀(ht:Hand t) (c:Q.space k) (E:Triad.Duo.Board (α:k₂) (β:k₂) t e),neutral e
          (((Triad.Duo.Dial.pair M) (show (α:k₂)≠0 from DotsCurve.place_ne_zero dyad hα) (show (β:k₂)≠0 from DotsCurve.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (DotsCurve.placeMap dyad).injective.ne hl) hv hu ht ho).cup
            X ((Triad.Duo.Dial.source M) a c E)):=by
  have hwave:Wave e a:=by obtain ⟨hw,_⟩:=hM;exact hw
  obtain ⟨hv,hu,D₀,h₀,φ,hφ⟩:=meter_family A M hd hχ hα hm hl he ha hF hbb hb hw ho hr
    hD hp hM hx q (C:=C) (fun j l hq c p' _ hn g=>
      rim_invoice A he hρ hbb hp' sm hB hS hwave hb hw hz hD hp
        ((hx j).difference (hx l)) c p' hn g (hfee j l hq c p' hn g))
  refine ⟨hv,hu,D₀,h₀,φ,?_⟩
  intro j l hq heq
  obtain ⟨v₀,w,h⟩:=hφ j l hq heq
  exact ⟨⟨v₀,w,h⟩,fun ht c E=>(Triad.Duo.Dial.ordinary_neutral M) _ _ _ hv hu ht ho h c E⟩
end Braid
end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.Braid.meter_rim
end
