import ReciprocalSums.Modularity.NoStartB
import ReciprocalSums.GaloisActions.CrossGOverrun
import ReciprocalSums.LevelStructures.CrossKAHub
import ReciprocalSums.Cohomology.CrossMFamily

/-! Eliminate the exact challenge of the real low rows, using the
auxiliary place chosen by that challenge with its original uniformity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.CrossPrime.Triad.Shore.Compare
open ReciprocalSums.DescentCohomology.Shore ReciprocalSums.DescentCohomology.Shore.Compare

open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.ResidualRepresentations
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open ReciprocalSums.WeilPairing.Moving ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical
open ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.Primary ReciprocalSums.TameSymbols
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "C₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "G₂" => Γ ℚ_[2]
local notation "DX" => ℕ × ℕ
local notation "k₂" => ℚ_[2]
variable {χ:Quad ℚ} {α β:ℚ} {U:Axes (ReciprocalSums.CrossPrime.Triad.Geom α β)}
    {u:Ultrafilter ℕ} {τ:Γ ℚ} {C:Type} [CommRing C] [IsLocalRing C]
    {n H k N:ℕ} {p:ArithmeticFiber n} {Q:Lens p}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {r:ℕ→ℕ} {η:∀i,cutGroup χ→*Digit (height (r i))}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {S:Finset ℕ}
    {s v:ℕ→Γ (cutField χ)→ℕ} {w:Oˣ}


variable {e:ℕ} {h₀:DX→cutGroup χ}
    {B:∀i:ℕ,Address n (height (r i))→ReciprocalSums.CrossPrime.Triad.Geom (α:k₂) (β:k₂)}
    {g:DX→cutGroup χ→Q.space H→+ReciprocalSums.CrossPrime.Triad.Geom α β}
    {a₀ b₀ b₂:Γ ℚ} {ζ:A₂} {ι:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {F₁ F₂:cutField χ→+*k₂}
    {Ω₀:∀i,G₂→Address n (height (r i))}
    {Y₀:Submodule O (LineRecord χ DX (Q.space H))}
    {K:ℕ} {ε:ℚ} {Zlog:ReciprocalSums.CrossPrime.Triad.Points (α:C₂) (β:C₂)→+C₂}
    {ξx:ZMod (2^(n+1))→ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.U (n+1)}
    {γ:ZMod (2^(n+1))→G₂} {f:G₂} {v':ℕ→Unram.L}


theorem finish (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (hk:0 < k) (hH:0<H) (hle:k ≤ H)
    (D:ReciprocalSums.CrossPrime.Triad.RealBase α β U χ τ) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (hN:0<N) (hχ:Cuts (-(N:ℚ)) χ)
    (π:ArithmeticFiber n →+* ResidueField C) (hp:Prime p) (hπ:π p=0)
    (hθ:Visible (cutGroup χ) S θ) (hn:3 ≤ n)
    (hh:Tendsto (fun i=>height (r i)) (u:Filter ℕ) atTop)
    (hr:Tendsto r (u:Filter ℕ) atTop)
    (sm:RadicalFrame α β) (hS:∀l∈S,l.Prime ∧ ¬l∣2)
    (hbad:ReciprocalSums.ResidualRepresentations.divisors (ReciprocalSums.CrossPrime.Triad.Geometry.bad α β) ⊆ S)
    (mark:ReciprocalSums.DescentCohomology.LocalTwo.Unram.High.Mark ζ ξx γ) (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hxx:Compatible f v') (hZ:ReciprocalSums.CrossPrime.Triad.NormalLog (α:=α) (β:=β) Zlog) (ss:Packet α β)
    (he:ReciprocalSums.RayClassGroups.Intertwines ι ρ) (hρ:Function.Surjective ρ)
    (h₁':Aligned ι F₁ a₀) (h₂':Aligned ι F₂ b₂) (hF:F₁≠F₂)
    (hstage:∀ᶠ i in (u:Filter ℕ),
      let b:=roll θ (r i) (η i) w n
      Fact (r i).Prime ∧ ¬r i∣2 ∧ ¬r i∣N ∧
      (∃g t:cutGroup χ,AbsoluteFrob (r i) g.val ∧
        shave 3 (θ g)=Multiplicative.ofAdd 4 ∧ AtInertia (r i) t.val ∧ Signed (r i) t (η i)) ∧
      Hand (Ω₀ i) ∧ b ∘ twistedRes dyad a₀⁻¹=Ω₀ i ∧
      (∀c:GI,c=a₀ ∨ c=b₂ →
        (∀g:G₂,twistedRes dyad c⁻¹ g∈cutGroup χ) ∧
        ∃j:Address n (ReciprocalSums.RayClassGroups.height (r i)),Axis (b ∘ twistedRes dyad c⁻¹) j ζ ∧
          j+j=0 ∧ Q.unbeam w H (ReciprocalSums.RayClassGroups.height (r i)) j= -1))
    (h : ∀ᶠ i in (u:Filter ℕ), ¬2 ∣ r i ∧ (∃ y, Signed (r i) y (η i)) ∧
      ∀ x ∈ cutGroup χ, Q.unbeam w H (height (r i)) (roll θ (r i) (η i) w n x) =
        ReciprocalSums.DescentCohomology.Radial.phase (Q.raised H) (s i) (v i) (A.pull x)) :
    let U₁:=twin r u
    let M:=dial Q hH
    let L:=symbol A M.b U₁ (s ∘ Prod.snd) (v ∘ Prod.snd)
    let a:=fun i:DX=>Q.unbeam w H (height (r i.2))
    let b:=fun i:DX=>roll θ (r i.2) (η i.2) w n
    let t:=AdjoinRoot.mk (Q.raised H) Q.test
    let aLow:=fun i:ℕ=>Q.unbeam w k (height (r i))
    let b':=fun i:ℕ=>roll θ (r i) (η i) w n
    let δ:=2^n*Q.test.natDegree

    L (h₀*h₀)= -1 →
    ∀ X:Fin (2^e+1)→DX→ReciprocalSums.CrossPrime.Triad.Radial.Tape (α:cutField χ) (β:cutField χ) (Q.raised k),
      ReciprocalSums.CrossPrime.Triad.Shore.InitialRows A (dial Q hk) hα hm hl ι F₁ F₂ s v S r u aLow b' Ω₀ e X →
      (∀ᶠ i in (U₁:Filter DX),Wave (i.1+1) (a i)) →
      (∀ᶠ i in (U₁:Filter DX),Motion (cutGroup χ) (b i) ∧ Reflects χ (b i)) →
      (∀y:DX→cutGroup χ,Near U₁ (fun i=>a i (b i (y i).val)) (L y)) → L 1=1 →
      ReciprocalSums.CrossPrime.Triad.Shore.Challenge U U₁ L {h₀*h₀} t H δ τ N (ReciprocalSums.CrossPrime.Triad.Shore.lawfulRows U M U₁ (fun i=>i.1+1) a b
        (r ∘ Prod.snd) ζ L (h₀*h₀) t k
        (Submodule.span O (Set.range (fun j=>inflateRow (Q.fall hle)
          (ReciprocalSums.CrossPrime.Triad.Shore.reading A ι U U₁ (fun i=>i.1+1) (X j)))))
        (ReciprocalSums.CrossPrime.Triad.Panel.Permit U τ N U₁ (fun i=>i.1+1) (r ∘ Prod.snd) b
          (fun _ P=>ReciprocalSums.CrossPrime.Triad.Braid.StableSheet χ P ζ))) → False := by
  intro U₁ M L a b t aLow b' δ hL X hX hA hB hlam h₁ hch
  letI : Algebra O (ResidueField C) := (coeffTo π).toAlgebra
  obtain ⟨q,hQ,_⟩:=Q.same_character hp hH π hπ
  have ha:Tendsto (fun i:DX=>i.1+1) (U₁:Filter DX) atTop:=
    tendsto_atTop_mono (fun _=>Nat.le_succ _) (twin_first hr)
  have hd:0<δ:=Nat.mul_pos (by positivity) Q.pos
  have hLoc:=readings U₁ (fun i=>i.1+1) a b hA hB
  obtain ⟨G,hG,v₀,x,Z,Z',X₀,X₁,r₀,s₀,Y,hd₀,hrs,hsH,hs,
    hold,hnew,hedge,hc,hc',hband,hy,hzero,hz,hread,hwin⟩:=
    overrun Q M hp (coeffTo_injective π) hQ hd U hα hm hl ha hA hlam hL h₁ hch
  letI:Fintype G:=hG
  let N₀:=dial Q hs
  let g:=atSquare χ (fun i=>(x i).frob)
  let j:=fun i=>(x i).inertia⁻¹
  have hgood:∀l:ℕ,∀[Fact l.Prime],l≠2→l∉S→¬l∣ReciprocalSums.CrossPrime.Triad.Geometry.bad α β:=by
    intro l hp' h₂ hS' hl'
    exact hS' (hbad (Finset.mem_erase.mpr ⟨h₂,Nat.mem_primeFactors.mpr
      ⟨hp'.out,hl',ReciprocalSums.CrossPrime.Triad.Geometry.bad_ne sm⟩⟩))
  have ht:∀y,twistedRes dyad b₂⁻¹ y∈cutGroup χ:=by
    obtain ⟨i,_,_,_,_,_,_,hs'⟩:=hstage.exists
    exact (hs' b₂ (Or.inr rfl)).1
  have hne:χ a₀⁻¹≠χ b₂⁻¹:=by
    rw [map_inv,map_inv,Ne,_root_.inv_inj]
    exact h₁'.sign h₂' hF
  refine refute (u₀:=w) (A:=a) (b:=b) (l:=L) (h:=h₀) (X₁:=X₁) (Z':=Z')
    (q:=r ∘ Prod.snd) (ζ:=ζ) (a₀:=a₀) (b₂:=b₂) Q M N₀ hα hm hl U τ hN hχ D.toBase hθ hgood ht hne ha hlam hLoc hL hrs hsH Q.pos Y g j
    hc' hband hread hwin ?_

  exact ReciprocalSums.CrossPrime.Triad.Braid.OddDeck.family (v:=v₀) (y:=x) (Z₀:=Z) (Z₁:=Z') (h₀:=h₀) (l:=L)
    (η:=η) (τ:=τ) (u:=w) Q A M (dial Q hk) N₀ hα hm hl hn hk hH hs hd₀ hrs hsH sm hS
    D.toBase hgood hχ hθ mark hζ hf hfix hxx hZ ss he hρ h₁' h₂' hr hh hstage h
    hX hB hlam hLoc hL hnew hedge hc' hy hzero hz


theorem no_start (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (hk:0 < k) (hH:0<H) (hle:k ≤ H)
    (D:ReciprocalSums.CrossPrime.Triad.RealBase α β U χ τ) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (hN:0<N) (hχ:Cuts (-(N:ℚ)) χ)
    (π:ArithmeticFiber n →+* ResidueField C) (hp:Prime p) (hπ:π p=0)
    (hθ:Visible (cutGroup χ) S θ) (hn:3 ≤ n)
    (hh:Tendsto (fun i=>height (r i)) (u:Filter ℕ) atTop)
    (hr:Tendsto r (u:Filter ℕ) atTop)
    (sm:RadicalFrame α β) (hS:∀l∈S,l.Prime ∧ ¬l∣2)
    (hbad:ReciprocalSums.ResidualRepresentations.divisors (ReciprocalSums.CrossPrime.Triad.Geometry.bad α β) ⊆ S)
    (mark:ReciprocalSums.DescentCohomology.LocalTwo.Unram.High.Mark ζ ξx γ) (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hxx:Compatible f v') (hZ:ReciprocalSums.CrossPrime.Triad.NormalLog (α:=α) (β:=β) Zlog) (ss:Packet α β)
    (he:ReciprocalSums.RayClassGroups.Intertwines ι ρ) (hρ:Function.Surjective ρ)
    (h₁':Aligned ι F₁ a₀) (h₂':Aligned ι F₂ b₂) (hF:F₁≠F₂)
    (hstage:∀ᶠ i in (u:Filter ℕ),
      let b:=roll θ (r i) (η i) w n
      Fact (r i).Prime ∧ ¬r i∣2 ∧ ¬r i∣N ∧
      (∃g t:cutGroup χ,AbsoluteFrob (r i) g.val ∧
        shave 3 (θ g)=Multiplicative.ofAdd 4 ∧ AtInertia (r i) t.val ∧ Signed (r i) t (η i)) ∧
      Hand (Ω₀ i) ∧ b ∘ twistedRes dyad a₀⁻¹=Ω₀ i ∧
      (∀c:GI,c=a₀ ∨ c=b₂ →
        (∀g:G₂,twistedRes dyad c⁻¹ g∈cutGroup χ) ∧
        ∃j:Address n (ReciprocalSums.RayClassGroups.height (r i)),Axis (b ∘ twistedRes dyad c⁻¹) j ζ ∧
          j+j=0 ∧ Q.unbeam w H (ReciprocalSums.RayClassGroups.height (r i)) j= -1))
    (h : ∀ᶠ i in (u:Filter ℕ), ¬2 ∣ r i ∧ (∃ y, Signed (r i) y (η i)) ∧
      ∀ x ∈ cutGroup χ, Q.unbeam w H (height (r i)) (roll θ (r i) (η i) w n x) =
        ReciprocalSums.DescentCohomology.Radial.phase (Q.raised H) (s i) (v i) (A.pull x))
    (ht:ReciprocalSums.CrossPrime.Triad.Shore.Tracks (twin r u) (fun i=>i.1+1)
      (fun i x=>ReciprocalSums.DescentCohomology.Radial.phase (Q.raised H) (s i.2) (v i.2) (A.pull x.val)) g)
    (hd:∀ᶠ i in (twin r u:Filter DX), ReciprocalSums.CrossPrime.Triad.Braid.Dossier χ (dial Q hH)
        (Q.unbeam w H (height (r i.2))) (roll θ (r i.2) (η i.2) w n)
        (i.1+1) b₀ b₂ (B i.2) (g i))
    {c:ℤ} (hc:c≠0)
    (hpanel:∀ᶠ i in (twin r u:Filter DX),
      ∀P E:Address n (height (r i.2))→ReciprocalSums.CrossPrime.Triad.Geom α β,(∀j,(2:ℕ)^(i.1+1) • E j=P j) →
        (∀x∈cutGroup χ,∀j,G5.CTSk.act (stable α β) x (P j)=P (j+roll θ (r i.2) (η i.2) w n x)) →
        B i.2=ReciprocalSums.CrossPrime.Triad.branchAt α β b₀ ∘ P →
        ReciprocalSums.CrossPrime.Triad.Panel.Stage (χ:=χ) U τ N (i.1+1) (r i.2) (roll θ (r i.2) (η i.2) w n)
          (fun P=>ReciprocalSums.CrossPrime.Triad.Braid.StableSheet χ P ζ) (fun j:Empty=>Empty.elim j)
          (fun x j=>(4:ℕ) • c • ReciprocalSums.CrossPrime.Triad.shiftedPair α β (-(roll θ (r i.2) (η i.2) w n))
            (ReciprocalSums.CrossPrime.Triad.orient α β b₂ b₀ E) x j)) :
    let U₁:=twin r u
    let M:=dial Q hH
    let L:=symbol A M.b U₁ (s ∘ Prod.snd) (v ∘ Prod.snd)
    let a:=fun i:DX=>Q.unbeam w H (height (r i.2))
    let b:=fun i:DX=>roll θ (r i.2) (η i.2) w n
    let t:=AdjoinRoot.mk (Q.raised H) Q.test
    let aLow:=fun i:ℕ=>Q.unbeam w k (height (r i))
    let b':=fun i:ℕ=>roll θ (r i) (η i) w n
    let δ:=2^n*Q.test.natDegree
    let X₀:=ReciprocalSums.CrossPrime.Triad.Shore.orientAt U U₁ (h₀*h₀) (ReciprocalSums.CrossPrime.Triad.Shore.register U U₁ (fun i=>i.1+1) g)
    L (h₀*h₀)= -1 → ∀hw:X₀∈ReciprocalSums.CrossPrime.Triad.Shore.envelope U U₁ L {h₀*h₀},
    ReciprocalSums.CrossPrime.Triad.Shore.Starts U A (dial Q hk) hα hm hl ι F₁ F₂ s v S r u aLow b' Ω₀ e (Q.fall hle) hw Y₀ →
    ReciprocalSums.CrossPrime.Triad.Shore.Band U U₁ L {h₀*h₀} t k δ X₀ Y₀ → 2*(H*δ)<Module.finrank O Y₀+k*δ →
    False:=by
  intro U₁ M L a b t aLow b' δ X₀ hL hw hstart hband hlarge
  obtain ⟨X,hinitial,hA,hB,ham,h₁,hch⟩:=ReciprocalSums.CrossPrime.Triad.Shore.challenge_at (Q:=Q) (h₀:=h₀)
    (η:=η) (w:=w) (g:=g) A hk hH hle D hα hm hl hN hχ π hp hπ hθ
    (show 2 ≤ n from le_trans (by decide : 2 ≤ 3) hn) hh hr h ht hd hc hpanel hL
    hw hstart hband hlarge
  exact finish (Q:=Q) (h₀:=h₀) (η:=η) (w:=w) (e:=e)
    A hk hH hle D hα hm hl hN hχ π hp hπ hθ hn hh hr sm hS hbad
    mark hζ hf hfix hxx hZ ss he hρ h₁' h₂' hF hstage h hL X hinitial hA hB ham h₁ hch

end ReciprocalSums.CrossPrime.Triad.Shore.Compare
end
