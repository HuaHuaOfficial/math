import DotsCrossHConnect

/-! One measured receipt pays simultaneously for all differences of one tag. -/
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
variable {χ:Quad ℚ} {α β d:ℚ} {I:Type} [AddCommGroup I] [Fintype I] {e n:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:DotsCurve.Tower.Binary.Port.Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {k:ℕ} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {X:Tape (α:cutField χ) (β:cutField χ) (Q.raised k)} {a:I→(Q.space k)} {b:Γ ℚ→I}
    {P D:I→Geom α β} {u t:G₂→I}
    {J:Type} [Fintype J] (M:DotsCurve.Tower.Binary.Duo.Dial J ((Q.space k)))
theorem deduct {C N:ℕ} {ι U:Type}
    (hd:d<0) (hχ:Cuts d χ) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (he:AstraRay.Intertwines i ρ) (ha:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hv:Wave e a)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (hu:Hand u) (ht:Hand t) (ho:∀g,u g+t g=0) (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+b g))
    (Y:Triad.Duo.Board (α:k₂) (β:k₂) t e) (hY:∀j,Y.val j=branchAt α β b₀ (D (-j)))
    (D₀:Triad.Duo.Board (α:k₂) (β:k₂) u e)
    (hcount:∀W:ι→G₂→Tangent (Q.space k) (α:k₂) (β:k₂) e,
      (∀x,DotsCurve.Tower.Binary.Duo.One
        (rotor (show (α:k₂)≠0 from DotsCurve.place_ne_zero dyad hα) (show (β:k₂)≠0 from DotsCurve.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (DotsCurve.placeMap dyad).injective.ne hl) hv hu) (W x))→
      (∀x c,neutral e (((Triad.Duo.Dial.pair M) (show (α:k₂)≠0 from DotsCurve.place_ne_zero dyad hα) (show (β:k₂)≠0 from DotsCurve.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (DotsCurve.placeMap dyad).injective.ne hl) hv hu ht ho).cup
        (W x) ((Triad.Duo.Dial.source M) a c Y)))→
      ∃f:ι→Fin N,∀x y,f x=f y→∃v₀ w,W x-W y=(Triad.Duo.Dial.source M) a v₀ D₀+
        point (rotor (show (α:k₂)≠0 from DotsCurve.place_ne_zero dyad hα) (show (β:k₂)≠0 from DotsCurve.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (DotsCurve.placeMap dyad).injective.ne hl) hv hu) w)
    {R:ι→Tape (α:cutField χ) (β:cutField χ) (Q.raised k)}
    (hx:∀x,Strict (α:cutField χ) (β:cutField χ) s v B F₂ (Q.raised k) e (R x))
    (q:ι→U)
    (hfee:∀x y,q x=q y→∀c:Q.space k,∀r:ℕ,∀[Fact r.Prime],r≠2→∀z:Γ ℚ,
      Invoice (cutGroup χ) b e C (strand A i α β a (R x-R y) c)
        (shiftedPair α β b (orient α β a₀ b₀ D)) r z):
    ∃f:ι→Fin N,∀x y,q x=q y→f x=f y→∃v₀ w,
      ((2:ℕ)^C • (hx x).atSite F₁-(2:ℕ)^C • (hx y).atSite F₁)=
        (Triad.Duo.Dial.source M) a v₀ D₀+point (rotor (show (α:k₂)≠0 from DotsCurve.place_ne_zero dyad hα) (show (β:k₂)≠0 from DotsCurve.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (DotsCurve.placeMap dyad).injective.ne hl) hv hu) w:=by
  choose f hf using fun z:Set.range q=>z.property
  let base:ι→ι:=fun x=>f ⟨q x,x,rfl⟩
  have hb' (x:ι):q x=q (base x):=(hf ⟨q x,x,rfl⟩).symm
  let W (x:ι):=((((hx x).difference (hx (base x))).times ((2:ℕ)^C)).atSite F₁)
  have hW (x:ι):DotsCurve.Tower.Binary.Duo.One
      (rotor (show (α:k₂)≠0 from DotsCurve.place_ne_zero dyad hα) (show (β:k₂)≠0 from DotsCurve.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (DotsCurve.placeMap dyad).injective.ne hl) hv hu) (W x):=
    at_one A hα hm hl he ha hv (((hx x).difference (hx (base x))).times ((2:ℕ)^C)) hw hu hr
  have hN (x:ι) (c:Q.space k):neutral e
      (((Triad.Duo.Dial.pair M) (show (α:k₂)≠0 from DotsCurve.place_ne_zero dyad hα) (show (β:k₂)≠0 from DotsCurve.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (DotsCurve.placeMap dyad).injective.ne hl) hv hu ht ho).cup
        (W x) ((Triad.Duo.Dial.source M) a c Y)):=
    connect_charged A M hd hχ hα hm hl he ha hF hbb hv ((hx x).difference (hx (base x)))
      hb hw hu ht ho hr hD hp Y hY c (hfee x (base x) (hb' x) c)
  obtain ⟨φ,hφ⟩:=hcount W hW hN
  refine ⟨φ,fun x y hxy heq=>?_⟩
  have hbase:base x=base y:=congrArg f (Subtype.ext hxy)
  obtain ⟨v₀,w,hh⟩:=hφ x y heq
  refine ⟨v₀,w,?_⟩
  rw [←hh]
  dsimp only [W]
  have he':(hx (base x)).atSite F₁=(hx (base y)).atSite F₁:=
    congrArg (fun j=>(hx j).atSite F₁) hbase
  rw [atSite_scaled (hx x) (hx (base x)) F₁ ((2:ℕ)^C),
    atSite_scaled (hx y) (hx (base y)) F₁ ((2:ℕ)^C),he']
  abel


end Braid
end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.Braid.deduct
end
