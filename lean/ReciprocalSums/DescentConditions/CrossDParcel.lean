import ReciprocalSums.DescentConditions.CrossDJoint
import ReciprocalSums.DescentCohomology.CTParcel

/-! A row in the three-root model and its integral Fourier invoice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Dyadic CM.Return.Landing
open CM.AxisPair.Angle (address Pair layer inertia_quiet)
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.CrossDyad.Node
open ReciprocalSums.Frobenius
open ReciprocalSums.OnePlace (Digit)
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
variable {α β:ℚ}

namespace Pulse
structure Parcel (α β δ:ℚ) (g:G) (v:ℕ→Unram.L) (Z:Points (α:C) (β:C)→+C)
    (h:ℕ) (t:G→*Multiplicative (ReciprocalSums.DescentCohomology.Ink.I h)) (Y:ReciprocalSums.DescentCohomology.Ink.I h→Geom (α:k₂) (β:k₂))
    (c:ReciprocalSums.DescentCohomology.Ink.I h→O) (W:Sheet O) : Prop where
  constant : IsLocallyConstant t
  tame : ∀σ∈inertia,t σ=1
  shift : ∀σ i,G5.CTSk.act (stable (α:k₂) (β:k₂)) σ (Y i)=Y (i+(t σ).toAdd)
  bound : ∀i,‖c i‖≤1/2
  bill : Billed (α:=α) (β:=β) g (v h) h t Z Y (fun i=>(c i:k₂))
  paired : ∃A B wave:ReciprocalSums.DescentCohomology.Ink.I h→O, PowerSeries.constantCoeff W=stamp wave ∧
      FinitePair (δ.den:O) (countNum (β/α) δ (Disk.root α)) A B c wave
end Pulse

namespace Angle
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N:ℕ} {f:Form p N} {o:Oriented A f} {π π₀:A→+*ZMod N} {χ:Quad ℚ}
    {M:Model} {ιc:AA→+*ℂ} {w:ℤ} {z:ClassGroup A→O}
    {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
variable {r h:ℕ} [Fact r.Prime] {P:Split A r} {R:Reps A N r}
    {lg₀:(ZMod r)ˣ→*Digit h} {a:ClassGroup A→ZMod (2^h)} {ρ:cutGroup χ→*Digit h}
    {t:cutGroup χ} {ha:α≠0} {hm:β≠0} {hl:α≠β} {e:A→+*O}
    {δ:ℚ} {logG:Geom α β→+C}

theorem Table.parcel (s:Packet α β)
    (T:Table o π π₀ ιc e R P ha hm hl M w z b lg₀ a ρ)
    (hr:Odd r) (hs:ReciprocalSums.RayClassGroups.Signed r t ρ) (hχ:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (b₀:Γ ℚ) {g:G} (hg:cyclo 2 g)
    {v:ℕ→Unram.L} {u:ℕ→ℕ→ℚ_[2]} (hv:Compatible g v) (he:ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.Corrects g v u)
    {Z:Points (α:C) (β:C)→+C} (hZ:Triad.NormalLog (α:=α) (β:=β) Z)
    (hd:δ≠0) (hG:Triad.Ray.Calibrated (emb b₀) δ logG)
    {k q:ℕ} {Y:∀n,AxisPair.Pulse.Test n→AxisPair.Pulse.Test h→C}
    (raw:AxisPair.Pulse.FiniteSheet k q h (AxisPair.Pulse.centralProduct (Triad.Pulse.bare0 o π₀ ιc M R P lg₀ a logG)) Y)
    (πu:Oˣ) :
    let V:=AxisPair.Integral.pile (address lg₀ a) (pay ιc M α β 1 o π₀ R P)
    ∃(W:Sheet O) (c:ReciprocalSums.DescentCohomology.Ink.I h→O),
      SheetAt k q h (AxisPair.Pulse.centralProduct (Triad.Pulse.bare0 o π₀ ιc M R P lg₀ a logG))
        (fun n θ η=>Y n (inverseTest πu θ) η) W ∧
      Pulse.Parcel α β δ g v Z h (branchMap hχ b₀ ρ) (branchAt α β b₀ ∘ V) c W := by
  intro V
  obtain ⟨W,hW,c,wave,hn,hb,hx,hf⟩:=Table.joint s T hr hs hχ b₀ hg hv he hZ hd hG
    (rotated_sheet πu raw)
  have hc:∀σ:cutGroup χ,∀i,G5.CTSk.act (stable α β) σ.val (V i)=V (i+(ρ σ).toAdd) :=
    AxisPair.Integral.pile_equivariant (diagram α β) ρ (address lg₀ a) (pay ιc M α β 1 o π₀ R P) T.bare_translated
  refine ⟨W,c,hW,branch_lc hχ b₀ ρ hs.1,?_,?_,hn,hb,_,_,wave,hx,hf⟩
  · intro σ hσ
    exact inertia_quiet hr hs ⟨_,cut_send hχ b₀ σ⟩ (local_inertia b₀ hσ)
  · intro σ i
    exact (branch_action α β b₀ σ (V i)).symm.trans
      (congrArg (branchAt α β b₀) (hc ⟨_,cut_send hχ b₀ σ⟩ i))

end Angle
end ReciprocalSums.CrossPrime.Triad
end
