import ReciprocalSums.Modularity.OriginB
import ReciprocalSums.Modularity.OrdinaryC
import ReciprocalSums.PrincipalSeries.Anchor

/-! Prepay a strict generator on the same left and right embeddings and
at the same missing old switches as the CM-vs-CM block. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace ReciprocalSums.DescentCohomology.Braid.OddDeck
open ReciprocalSums.DescentCohomology ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.Shore ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.TateModule ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
local notation "AA₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]
variable {χ:Quad ℚ} {m:ℚ} {K e C n r ℓ p cost len:ℕ} {ε:ℚ}
    {S:Finset ℕ} {J J' R W:Type} [Fintype J] [Fintype J']
    [CommRing R] [Algebra O R] [CommRing W] [Algebra O W]
    {U:Axes (Geom m)} {τ:GI} {ζ:AA₂}
    {α:ZMod (2^(n+1))→Tate.U (n+1)}
    {g:ZMod (2^(n+1))→G₂} {f:G₂} {x:ℕ→Unram.L} {Z:Points (m:C₂)→+C₂}

theorem initial_prepaid [hr:Fact r.Prime] [Fact ℓ.Prime] (old:Finset ℕ)
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {t:cutGroup χ} {ψ:cutGroup χ→*Digit (ReciprocalSums.RayClassGroups.height r)} (u:Oˣ)
    (hθ:Visible (cutGroup χ) S θ) (hψ:Signed r t ψ)
    {a:Address n (ReciprocalSums.RayClassGroups.height r)→R} {b:GI→Address n (ReciprocalSums.RayClassGroups.height r)}
    {P Q:Address n (ReciprocalSums.RayClassGroups.height r)→Geom m} {z:GI→Address n (ReciprocalSums.RayClassGroups.height r)→Geom m}
    {M:Dial J R} (N:Dial J' W)
    (T:R→+*W) (ht:Function.Surjective T) (ha:Wave e a) (ha':Wave e (T ∘ a))
    (sm:Sample K ε m) (hS:∀p∈S,p.Prime ∧ ¬p∣2)
    (hC:OddDeck.table_floor sm hS ≤ C) (d:Base m U χ τ) (hb:Motion (cutGroup χ) b)
    (heb:b=roll θ r ψ u n) (hgood:∀q:ℕ,∀[Fact q.Prime],q≠2→q∉S→¬q∣bad m)
    {Y:GI→W→+Geom m} {c:R}
    (hy:Weave.Thread (cutGroup χ) (T ∘ a) b e Y)
    (hz:TwistedDescent χ (-b) e P Q z) (hp:StableSheet χ P ζ)
    (h:Measured χ M a T b e c z Y)
    (ho:∀q:ℕ,∀[Fact q.Prime],q≠2→q≠r→q≠ℓ→q∉old→Fixed χ q P)
    (hm:m≠0) (hl:m≠1)
    (hχ:Cuts (-(p:ℚ)) χ) (hanti:Reflects χ b)
    {γ:GI} (hγ:γ∉cutGroup χ) (v:W)
    (hℓ:¬ℓ∣2) (hu:¬ℓ∣p) (hq:¬ℓ∣bad m)
    (hlr:ℓ≠r) (hlS:ℓ∉S)
    (F:Ideal ZI) [F.IsPrime] [CharP (ZI ⧸ F) ℓ]
    (a₀ b₂:GI)
    (hsite:∀d:GI,d=a₀ ∨ d=b₂ →
      (∀g:G₂,twistedRes dyad d⁻¹ g∈cutGroup χ) ∧
      ∃k:Address n (ReciprocalSums.RayClassGroups.height r),Axis (b ∘ twistedRes dyad d⁻¹) k ζ ∧ k+k=0 ∧ T (a k)= -1)
    (hn:0<n)
    (mark:High.Mark ζ α g) (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hxx:Compatible f x) (hZ:NormalLog (m:=m) Z)
    (hTag:Tag W (Fintype.card J') (n+1) cost len 0)
    {ι:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup} (A:Anchor χ ρ)
    {F₁ F₂:cutField χ→+*k₂} (he:ReciprocalSums.RayClassGroups.Intertwines ι ρ)
    (hρ:Function.Surjective ρ) (h₁:Aligned ι F₁ a₀) (h₂:Aligned ι F₂ b₂)
    {s w:Γ (cutField χ)→ℕ} {π:ArithmeticFiber n} {L:Lens π} {d₀ C₀:ℕ}
    (P₀:W→+*L.space d₀) (M₀:Dial (L.Index d₀) (L.space d₀))
    {α₀:Address n (ReciprocalSums.RayClassGroups.height r)→L.space d₀}
    (hα₀:Wave e α₀) (hP₀:∀j,P₀ ((T ∘ a) j)=α₀ j)
    (hphase:∀g∈cutGroup χ,α₀ (b g)=phase (L.raised d₀) s w (A.pull g))
    (hC₀:Weave.discount m hm hl hS ≤ C₀)
    {u₀ t₀:G₂→Address n (ReciprocalSums.RayClassGroups.height r)}
    (hu₀:Hand u₀) (ht₀:Hand t₀) (ho₀:∀g,u₀ g+t₀ g=0)
    (hr₀:b ∘ twistedRes dyad a₀⁻¹=u₀) :
    ∀y∈Weave.RootRows A P₀ M₀ ι hm hl F₁ F₂ s w r S b hα₀ hu₀ ht₀ ho₀,
      ∃X:GI→W→+Geom m,
      (∀g:cutGroup χ,X g.val=(2:ℕ)^C₀ • y g) ∧
      Weave.Prepaid N hm hl χ (T ∘ a) b ℓ e
        (jointFee (Fintype.card J') cost) 1
        a₀⁻¹ b₂⁻¹ (insert r old) {g|InQ F g}
        (Weave.shiftBy v (Weave.against γ ((2:ℕ)^C • Y))) X := by
  rintro y ⟨Y₀,Y₁,Y₂,E,B,hY,hY',hf₁,hf₂,hQuiet,rfl⟩
  let X:=Weave.reduceRow P₀ (Weave.weft A ι m Y₀)
  have hx:=Weave.Thread.reduce P₀ hP₀ (Weave.weft_thread A he hY hphase)
  have hLive:=hx.multiplied ((2:ℕ)^C₀)
  refine ⟨(2:ℕ)^C₀ • X,fun _=>rfl,hLive,?_,?_,?_,?_⟩
  · intro σ hσ y'
    have hi :AtInertia ℓ σ:=⟨F,inferInstance,inferInstance,hσ⟩
    have hl₂:ℓ≠2:=fun h=>hℓ (dvd_of_eq h)
    have hl':¬ℓ∣r:=mt (Nat.prime_dvd_prime_iff_eq (Fact.out:ℓ.Prime) hr.out).mp hlr
    have hx₀:=Weave.quiet_strict A hS he hρ hα₀ hphase hY hlS hl₂ hl'
      (ReciprocalSums.WeilPairing.FixedOdd.cut_inertia hχ hℓ hu hi) hi
    exact DFunLike.congr_fun (Weave.scaled_zero P₀ C₀ hx₀) y'
  · obtain ⟨hret,k,hs,hmid,hmiddle⟩:=hsite a₀ (Or.inl rfl)
    have hs : Axis u₀ k ζ := (congrArg (fun c : G₂→Address n (ReciprocalSums.RayClassGroups.height r) => Axis c k ζ) hr₀).mp hs
    obtain ⟨X₀,hOne,hX,hq'⟩:=Weave.raised_at A P₀ M₀ N he h₁ hm hl ha' hα₀ hP₀ hphase
      hs ht₀ ho₀ hr₀ hY hQuiet ((2:ℕ)^C₀)
    exact tariff_at N d hb hanti hγ hz hp (h.multiplied _) hret hr₀ hm hl ha ha'
      hs hmid (fun _=>rfl) ht sm hn hmiddle mark hζ hf hfix hxx hZ hTag
      (hy.multiplied _) hLive X₀ hOne hX hq' v
  · rw [one_smul,Weave.cup_at N hm hl dyad b₂⁻¹ (place_ne_zero dyad hm) (place_ne_one dyad hl)]
    refine ⟨fun _=>1,fun _=>Eventually.of_forall fun _=>rfl,fun g _=>⟨one_pow _,fun f _=>?_⟩⟩
    refine Eq.trans ?_ (show Descent.boundary (fun _:G₂=>(1:(Ω k₂)ˣ)) g f=1 by simp [Descent.boundary,actU]).symm
    unfold Weave.cup Weave.line
    refine Finset.prod_eq_one fun j _=>?_
    unfold X
    erw [Weave.raised_zero A P₀ he h₂ hY ((2:ℕ)^C₀) g (N.b j),pairing_flip,pairing,Symbols.at_null]
    exact inv_one
  · exact Weave.genuine_places A P₀ u hθ hψ sm d hS hgood hC he hρ hm hl hC₀ hb heb N
      ha' hP₀ hα₀ hphase hY hY' hf₁ hf₂ (hy.multiplied _) hz
      ((h.represents ht ha).cover C) ℓ old ho hγ v

end ReciprocalSums.DescentCohomology.Braid.OddDeck
end
