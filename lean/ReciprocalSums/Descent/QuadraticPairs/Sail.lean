import ReciprocalSums.Descent.QuadraticPairs.Meter

/-! Apply the finite local comparison at the original signed sample.
Both choices of the addressed row are available; neither changes the
auxiliary primes, embedding, or any of the Galois clocks. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
local notation "K₂" => ℂ_[2]
open Velu UpperHalfPlane Filter QSeries ReciprocalSums.OnePlace
open ReciprocalSums.TateModule (J_matrix)
open QSeries.Quay QSeries.Jet ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders Facing NumberField

open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]


open ReciprocalSums.RayClassGroups PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open IsLocalRing Tate.Wire Angle
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2

variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {m δ ε:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (m:K₂)→+K₂}
    {F:Sheet O} {c:I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {ζ:A₂} {c₀:Oˣ} {α:I (n+1)→Tate.U (n+1)} {γ:I (n+1)→G₂}

open Solving
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Wire

variable {sm:Sample K ε m} {τ:Γ ℚ} {g:Tate ((ordinary m).HSel χ)}
    {f:G₂} {v':ℕ→Unram.L} {s₀:ℕ} {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:I (height r)→Geom (m:k₂)} {C:I (height r)→O}

omit [NeZero N] [Algebra.IsQuadraticExtension ℤ (𝓞 W)] in
theorem Fed.clock {B:I (n+1)×I (height r)→Geom (m:k₂)}
    (h:Fed sm hs b₀ r n X J ιc π₀ z D b E ξ Y B) (hr:Odd r) :
    IsLocallyConstant (branchMap hs b₀ ξ) ∧ (∀σ∈inertia,branchMap hs b₀ ξ σ=1):=by
  obtain ⟨x,φ,hx,hφ,_,halign,_⟩:=h
  obtain ⟨_,y,ψ,_,hh,_,hψ⟩:=ReciprocalSums.DescentCohomology.Stage.signed_along (cut_fixing χ) hx hφ
  have hs':ψ=ξ:=by
    apply MonoidHom.ext
    intro a
    let ax:(cutField χ).fixingSubgroup:=⟨a.val,by rw [cut_fixing];exact a.property⟩
    exact (hh ax a rfl).symm.trans (halign ax a rfl)
  subst ψ
  exact ⟨branch_lc hs b₀ _ hψ.1,fun σ hσ=>inertia_quiet hr hψ
    ⟨_,cut_send hs b₀ σ⟩ (local_inertia b₀ hσ)⟩

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₁:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}
variable {P₀:I (n+1)→Tape} {j:ℕ} {π:ArithmeticFiber n}

theorem Sail.meter
    (h:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P₀)
    (hn:0<n) (ht:Continuous θ) (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hr:∀ᶠ i in U₀,Odd (r₀ i))
    {σ:ℂ→+*K₂} (hσ:∀x,σ (X.o.i x)=incl (X.S.e x)) (hem:emb b₀=σ.comp ιc)
    (hM:Ray.Mounted θ d X J ιc z G u D)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ) (hu:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1)
    (hZ:NormalLog (m:=m) Z) (hm:(m:k₂)≠0) (hl:(m:k₂)≠1)
    (L₀:Lens π) (hj:0<j) (φ:PowerSeries (Store n)→+*L₀.space j)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L₀.raised j) g)
    (rev:Bool) :
  let b:=(ReciprocalSums.OnePlace.scale u.val).comp θ
  let t:=branchMap hs b₀ ((shave (n+1)).comp b)
  let p:=fun i=>branchMap hs b₀ (η i)
  ∃(B:∀i,I (n+1)×I (height (r₀ i))→Geom (m:k₂)) (ζ:A₂)
    (α:I (n+1)→Tate.U (n+1)) (γ:I (n+1)→G₂) (f:G₂) (v':ℕ→Unram.L),
    IsPrimitiveRoot ζ (2^(n+1+2):ℕ) ∧ High.Mark ζ α γ ∧ cyclo 2 f ∧ f ζ=ζ ∧ Compatible f v' ∧
    (∀ᶠ i in U₀,Fed sm hs b₀ (r₀ i) n X J ιc π₀ z D b (E₀ i) (η i) (Y₀ i) (B i)) ∧
    ∃C₀:ℕ,∀e:ℕ,∀ᶠ i in U₀,
      Marks L₀ hm hl (dial L₀ hj) (L₀.unbeam u j (height (r₀ i))) (B i ∘ way rev _)
        ((way rev _) ∘ coords t (p i)) e C₀ γ ζ f (v' (height (r₀ i))) Z
        (φ (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (Physical.entry rev P₀)))):=by
  intro b t p'
  obtain ⟨B,ζ,α,γ,f,v',hζ,mark,hf,hfix,hv,hfed,hd⟩:=h
  obtain ⟨k,hk,hp,ρ,he⟩:=PrincipalTest.residue_two σ ιc
  have ha:∀j:ZI,ρ j=0 ↔ ‖emb b₀ (algebraMap ZI AA j)‖<1:=by rw [hem];exact he
  obtain ⟨c',hc',_⟩:=full_local (b:=b) hs b₀ X.o X.S ho hχ ιc hσ hem ha X.even X.odd hu hM.1 hM.2.1
  have he':Measured n ζ t:=ReciprocalSums.EllipticCurves.Tower.Binary.Duo.measured hs b₀ (hM.clock ht).1 ha hc' hζ
  have hp':∀ᶠ i in U₀,IsLocallyConstant (p' i) ∧ (∀σ∈inertia,p' i σ=1):=by
    filter_upwards [hfed,hr] with i hi hi'
    exact hi.clock hi'
  exact ⟨B,ζ,α,γ,f,v',hζ,mark,hf,hfix,hv,hfed,
    ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical.meter L₀ hj φ hφ hm hl rev sm he' mark hn hζ hf hfix hv hZ hh hp' hd⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
