import ReciprocalSums.GaloisActions.CrossGODStripe
import ReciprocalSums.GaloisActions.CrossGODLine
import ReciprocalSums.GaloisActions.CrossGRootCost

/-! One actual fibre, with one choice of phase, quotient and prices for
the complete initial-plus-CM generating set. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace ReciprocalSums.CrossPrime.Triad.Braid.OddDeck
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.DescentCohomology.Braid (Motion roll Reflects)
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.Pass.Lens Triad.Geometry
open ReciprocalSums.DescentCohomology.Shore ReciprocalSums.TateModule ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
local notation "AA₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]
variable {χ:Quad ℚ} {α β:ℚ} {K e C n r ℓ p cost len:ℕ} {ε:ℚ}
    {S:Finset ℕ} {J J' R W:Type} [Fintype J] [Fintype J']
    [CommRing R] [Algebra O R] [CommRing W] [Algebra O W]
    {U:Axes (Geom α β)} {τ:GI} {ζ:AA₂}
    {ξx:ZMod (2^(n+1))→Tate.U (n+1)}
    {g:ZMod (2^(n+1))→G₂} {f:G₂} {x:ℕ→Unram.L} {Z:Points (α:C₂) (β:C₂)→+C₂}

theorem stripe_and_eligible [hr:Fact r.Prime] [Fact ℓ.Prime] (old:Finset ℕ)
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {t:cutGroup χ} {ψ:cutGroup χ→*Digit (ReciprocalSums.RayClassGroups.height r)} (u:Oˣ)
    (hθ:Visible (cutGroup χ) S θ) (hψ:Signed r t ψ)
    {a:Address n (ReciprocalSums.RayClassGroups.height r)→R} {b:GI→Address n (ReciprocalSums.RayClassGroups.height r)}
    {P Q:Address n (ReciprocalSums.RayClassGroups.height r)→Geom α β} {z:GI→Address n (ReciprocalSums.RayClassGroups.height r)→Geom α β}
    {M:Dial J R} (N:Dial J' W)
    (T:R→+*W) (ht:Function.Surjective T) (ha:Wave e a) (ha':Wave e (T ∘ a))
    (sm:RadicalFrame α β) (hS:∀p∈S,p.Prime ∧ ¬p∣2)
    (hC:OddDeck.table_floor sm hS ≤ C) (d:Base α β U χ τ) (hb:Motion (cutGroup χ) b)
    (heb:b=roll θ r ψ u n) (hgood:∀q:ℕ,∀[Fact q.Prime],q≠2→q∉S→¬q∣bad α β)
    {Y:GI→W→+Geom α β} {c:R}
    (hy:Weave.Thread (cutGroup χ) (T ∘ a) b e Y)
    (hz:TwistedDescent χ (-b) e P Q z) (hp:StableSheet χ P ζ)
    (h:Measured χ M a T b e c z Y)
    (ho:∀q:ℕ,∀[Fact q.Prime],q≠2→q≠r→q≠ℓ→q∉old→Fixed χ q P)
    (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (hχ:Cuts (-(p:ℚ)) χ) (hanti:Reflects χ b)
    {γ:GI} (hγ:γ∉cutGroup χ) (v:W)
    (hℓ:¬ℓ∣2) (hu:¬ℓ∣p) (hq:¬ℓ∣bad α β)
    (hlr:ℓ≠r) (hlS:ℓ∉S) (hol:ℓ∉old)
    (hc:∀g,AtInertia ℓ g→b g=0)
    (htor:∀g,AtInertia ℓ g→∀w:Geom α β,(2:ℕ)^e • w=0→G5.CTSk.act (stable α β) g w=w)
    (F:Ideal ZI) [F.IsPrime] [CharP (ZI ⧸ F) ℓ]
    (a₀ b₂:GI)
    (hsite:∀d:GI,d=a₀ ∨ d=b₂ →
      (∀g:G₂,twistedRes dyad d⁻¹ g∈cutGroup χ) ∧
      ∃k:Address n (ReciprocalSums.RayClassGroups.height r),Axis (b ∘ twistedRes dyad d⁻¹) k ζ ∧ k+k=0 ∧ T (a k)= -1)
    (hn:0<n)
    (mark:High.Mark ζ ξx g) (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hxx:Compatible f x) (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (ss:Packet α β)
    (hTag:Tag W (Fintype.card J') (n+1) cost len 0)
    {ι:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup} (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ)
    {F₁ F₂:cutField χ→+*k₂} (he:ReciprocalSums.RayClassGroups.Intertwines ι ρ)
    (hρ:Function.Surjective ρ) (h₁:Aligned ι F₁ a₀) (h₂:Aligned ι F₂ b₂)
    {s w:Γ (cutField χ)→ℕ} {π:ArithmeticFiber n} {L:Lens π} {d₀ C₀:ℕ}
    (P₀:W→+*L.space d₀) (M₀:Dial (L.Index d₀) (L.space d₀))
    {α₀:Address n (ReciprocalSums.RayClassGroups.height r)→L.space d₀}
    (hα₀:Wave e α₀) (hP₀:∀j,P₀ ((T ∘ a) j)=α₀ j)
    (hphase:∀g∈cutGroup χ,α₀ (b g)=phase (L.raised d₀) s w (A.pull g))
    (hC₀:Weave.discount α β hα hm hl hS ≤ C₀)
    {u₀ t₀:G₂→Address n (ReciprocalSums.RayClassGroups.height r)}
    (hu₀:Hand u₀) (ht₀:Hand t₀) (ho₀:∀g,u₀ g+t₀ g=0)
    (hr₀:b ∘ twistedRes dyad a₀⁻¹=u₀) :
    ∀y∈Triad.Shore.Stripe A M₀ P₀ ι hα hm hl F₁ F₂ s w r S e α₀ b u₀ t₀ ∪ Triad.Shore.Eligible M χ a T b r ζ e old,
      ∃X:GI→W→+Geom α β,(∀g:cutGroup χ,X g.val=((2:ℕ)^C₀*2^C) • y g) ∧
      Weave.Prepaid N hα hm hl χ (T ∘ a) b ℓ e
        (jointFee (Fintype.card J') cost * jointFee (Fintype.card J') cost)
        (1 * jointFee (Fintype.card J') cost)
        a₀⁻¹ b₂⁻¹ (insert r old) {g|InQ F g}
        (Weave.shiftBy v (Weave.against γ ((2:ℕ)^C • Y))) X := by
  have ht₂:∀g:G₂,twistedRes dyad b₂⁻¹ g∈cutGroup χ:=(hsite b₂ (Or.inr rfl)).1
  refine prepaid_union N hα hm hl ht₂
    ((Weave.Thread.negative_at hanti hγ (hy.multiplied ((2:ℕ)^C))).translated v) ?_ ?_
  · rintro y ⟨_,_,_,_,hh⟩
    exact initial_prepaid old u hθ hψ N T ht ha ha' sm hS hC d hb heb hgood
      hy hz hp h ho hα hm hl hχ hanti hγ v hℓ hu hq hlr hlS F a₀ b₂ hsite hn mark hζ hf
      hfix hxx hZ ss hTag A he hρ h₁ h₂ P₀ M₀ hα₀ hP₀ hphase hC₀ hu₀ ht₀ ho₀ hr₀ y hh
  · exact eligible_prepaid old u hθ hψ N T ht ha ha' sm hS hC d hb heb hgood
      hy hz hp h ho hα hm hl hχ hanti hγ v hℓ hu hq hlr hol hc htor F a₀ b₂ hsite hn mark hζ
      hf hfix hxx hZ ss hTag

end ReciprocalSums.CrossPrime.Triad.Braid.OddDeck
end
