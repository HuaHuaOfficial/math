import ReciprocalSums.GaloisActions.CrossGODPool
import ReciprocalSums.GaloisActions.CrossGODPacket
import ReciprocalSums.GaloisActions.CrossGAnchor

/-! A full CM-vs-CM generator for the actual prepaid fibre.
The two ordinary payments, divisibility at the moving auxiliary inertia
and all required odd splittings are proved on the very same rows. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ReciprocalSums.CrossPrime.Triad.Braid.OddDeck
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.DescentCohomology.Braid (Motion roll Reflects)
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.DescentCohomology.Pass.Lens Triad.Geometry
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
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

theorem eligible_prepaid [hr:Fact r.Prime] [Fact ℓ.Prime] (old:Finset ℕ)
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
    (hlr:ℓ≠r) (hol:ℓ∉old)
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
    (hTag:Tag W (Fintype.card J') (n+1) cost len 0) :
    ∀w∈Triad.Shore.Eligible M (α:=α) (β:=β) χ a T b r ζ e old,∃X:GI→W→+Geom α β,
      (∀g:cutGroup χ,X g.val=(2:ℕ)^C • w g) ∧
      Weave.Prepaid N hα hm hl χ (T ∘ a) b ℓ e
        (jointFee (Fintype.card J') cost) (jointFee (Fintype.card J') cost)
        a₀⁻¹ b₂⁻¹ (insert r old) {g|InQ F g}
        (Weave.shiftBy v (Weave.against γ ((2:ℕ)^C • Y))) X := by
  rintro w ⟨P₁,Q₁,z₁,c₁,X,hz₁,hp₁,ho₁,hx,h₁,hw⟩
  refine ⟨(2:ℕ)^C • X,fun g=>by rw [Pi.smul_apply,hw],?_⟩
  have hm₁:=(h₁.represents ht ha).cover C
  have hm₂:=(h.represents ht ha).cover C
  have hlocal (d₀:GI) (hd:d₀=a₀ ∨ d₀=b₂) :
      Split ⊤ (2^e) (localValue dyad d₀⁻¹ (Weave.cup N hα hm hl e (T ∘ a) b
        (jointFee (Fintype.card J') cost • ((2:ℕ)^C • X))
        (Weave.shiftBy v (Weave.against γ ((2:ℕ)^C • Y))))) := by
    obtain ⟨hret,k,hs,hmid,hmiddle⟩:=hsite d₀ hd
    exact measured_pair N hz₁ hp₁ (h₁.multiplied _) d hb hanti hγ hz hp (h.multiplied _)
      hret rfl hα hm hl ha ha' hs hmid (fun _=>rfl) ht sm hn hmiddle mark hζ hf hfix hxx hZ ss
      hTag (hy.multiplied _) (hx.multiplied _) v
  exact prepaid_at old u hθ hψ N ha' sm hS hC d hb heb hgood
    (hx.multiplied _) (hy.multiplied _) hz₁ ho₁ hm₁ hz ho hm₂ hα hm hl hχ hanti hγ v
    hℓ hu hq hlr hol hc htor F (hlocal a₀ (Or.inl rfl)) (hlocal b₂ (Or.inr rfl))

end ReciprocalSums.CrossPrime.Triad.Braid.OddDeck
end
