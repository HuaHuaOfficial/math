import DotsCrossDCrew
import DotsCrossDRecover
import DotsCrossDBanks
import DotsCrossKDDeep
import DotsCrossMStrait
import DotsCrossMFeed
import DotsCrossDNodal

/-! At fixed depth use a single nodal model for every orbital row of the given packet. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace DotsLift.CrossPrime.Triad
open DotsCurve.Center (cutGroup cutField)
open DotsCurve.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open AstraSelmer (Quad Γ Cuts)
open G5.AstraFrob (AA AbsoluteFrob GI)
open G5.AstraTate (Axes)
open DotsCurve.Derivative
open scoped Classical nonZeroDivisors DotsCurve.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet G5.AstraOnePlace
open AstraQuadraticOrder NumberField
open DotsCT.LocalTwo DotsCT.LocalTwo.Unram DotsCT.LocalTwo.Unram.Generator
open DotsCT.Ink DotsCurve.Horizontal
open AstraRay (Signed)
open CM.AxisPair.Angle (address)
open CM.AxisPair.Integral (pile pile_equivariant pile_sum)
open CM.AxisPair.Hilbert (ClearAt)
open CM.AxisPair.Pulse (unbeam tape_unbeam branch_join)
open IsLocalRing PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open G5.AstraFrob (ZI)
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {α β δ:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom α β→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*G5.AstraOnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→DotsCT.Ink.I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*G5.AstraOnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (α:K₂) (β:K₂)→+K₂}
    {F:Sheet O} {c:DotsCT.Ink.I h→O} {hs:DotsCT.LocalTwo.Splits χ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {ζ:A₂} {c₀:Oˣ} {α₁:DotsCT.Ink.I (n+1)→Tate.U (n+1)} {γ:DotsCT.Ink.I (n+1)→G₂}

variable {sm:RadicalFrame α β}
    {f:G₂} {v':ℕ→Unram.L} {s₀:ℕ} {E:(((cutField χ).fixingSubgroup)→*Digit (AstraRay.height r))→Prop}
    {ξ:cutGroup χ→*Digit (AstraRay.height r)} {Y:DotsCT.Ink.I (AstraRay.height r)→Geom (α:k₂) (β:k₂)} {C:DotsCT.Ink.I (AstraRay.height r)→O}
theorem Crew.feed (pk:Packet α β)
    (hc:Crew sm δ θ r d X J ιc π₀ G z u D b₀ g₀ v Z hs s₀ w E ξ Y C F)
    (hlo:s₀ ≤ n) (hhi:n ≤ s₀+w) (hn:n+1≤AstraRay.height r) (hr:Odd r)
    (he:∀j:ZI,ρ j=0 ↔ ‖Unram.emb b₀ (algebraMap ZI AA j)‖<1)
    (hb:∀w i,Tate.Wire.Rotor ρ w i→(((G5.AstraOnePlace.scale u.val).comp θ) i).toAdd=c₀.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (mu:High.Mark ζ α₁ γ)
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hv:Compatible f v')
    (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hd:δ≠0) (hG:Ray.Calibrated (Unram.emb b₀) δ G)
    (h₂:(2:O)∈maximalIdeal O) :
    let b:=(G5.AstraOnePlace.scale u.val).comp θ
    let t:=branchMap hs b₀ ((shave (n+1)).comp b)
    let p:=branchMap hs b₀ ξ
    IsLocallyConstant p ∧ (∀σ∈inertia,p σ=1) ∧
    ∃B:DotsCT.Ink.I (n+1)×DotsCT.Ink.I (AstraRay.height r)→Geom (α:k₂) (β:k₂),∃x:DotsCT.Ink.I (n+1)×DotsCT.Ink.I (AstraRay.height r)→O,
      Fed sm hs b₀ r n X J ιc π₀ z D b E ξ Y B ∧
      Recovered α β n (AstraRay.height r) Z B (combine t p) γ ζ c₀ f v' x ∧ Invoice α δ n (AstraRay.height r) F u x h₂ := by
  intro b t p
  obtain ⟨x,φ,hx,hφ,ha,halign,P,R',L,a,hr',T,hj,_,_,hY,hF⟩:=hc
  obtain ⟨_,y,ψ,_,hh,_,hψ⟩:=DotsCT.Stage.signed_along (DotsCurve.Center.cut_fixing χ) hx hφ
  have hs':ψ=ξ:=by
    apply MonoidHom.ext
    intro a
    let ax:(cutField χ).fixingSubgroup:=⟨a.val,by rw [DotsCurve.Center.cut_fixing];exact a.property⟩
    exact (hh ax a rfl).symm.trans (halign ax a rfl)
  subst ψ
  obtain ⟨q,hq,hq'⟩:=hF.recover pk T (by omega) (by omega) hn hr hψ he hb hζ mu hf hfix hv hZ hd hG h₂
  rw [branch_join] at hq
  exact ⟨hF.1.constant,hF.1.tame,_,q,⟨x,φ,hx,hφ,ha,halign,P,R',L,a,hr',T,hj,hY,rfl⟩,hq,hq'⟩


variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (AstraRay.height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (AstraRay.height (r₀ i))} {c₁:∀i,DotsCT.Ink.I (AstraRay.height (r₀ i))→O}
    {Y₀:∀i,DotsCT.Ink.I (AstraRay.height (r₀ i))→Geom (α:k₂) (β:k₂)} {W₀:ℕ→Sheet O}

theorem mooring (pk:Packet α β)
    (hc:∀ᶠ i in U₀,Crew sm δ θ (r₀ i) d X J ιc π₀ G z u D b₀ g₀ v Z hs s₀ (w₀ i)
      (E₀ i) (η i) (Y₀ i) (c₁ i) (W₀ i))
    (hlo:s₀ ≤ n) (hw:Tendsto w₀ U₀ atTop) (hh:Tendsto (fun i=>AstraRay.height (r₀ i)) U₀ atTop)
    (hr:∀ᶠ i in U₀,Odd (r₀ i)) (hW:Tendsto W₀ U₀ (𝓝 F))
    (he:∀j:ZI,ρ j=0 ↔ ‖Unram.emb b₀ (algebraMap ZI AA j)‖<1)
    (hb:∀w i,Tate.Wire.Rotor ρ w i→(((G5.AstraOnePlace.scale u.val).comp θ) i).toAdd=c₀.val*log4 w)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (mu:High.Mark ζ α₁ γ)
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hv:Compatible f v')
    (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hd:δ≠0) (hG:Ray.Calibrated (Unram.emb b₀) δ G)
    (h₂:(2:O)∈maximalIdeal O) :
    let b:=(G5.AstraOnePlace.scale u.val).comp θ
    let t:=branchMap hs b₀ ((shave (n+1)).comp b)
    let p:=fun i=>branchMap hs b₀ (η i)
    ∃(B:∀i,DotsCT.Ink.I (n+1)×DotsCT.Ink.I (AstraRay.height (r₀ i))→Geom (α:k₂) (β:k₂)) (P:DotsCT.Ink.I (n+1)→Tape),
      (∀ᶠ i in U₀,Fed sm hs b₀ (r₀ i) n X J ιc π₀ z D b (E₀ i) (η i) (Y₀ i) (B i)) ∧
      DeepReads α β n f v' Z γ ζ c₀ (fun i=>AstraRay.height (r₀ i)) U₀ t p B P u ∧
      Associated (sampleAt h₂ n F) (sampleAt h₂ n (DotsCT.Ink.stamp P) * sampleAt h₂ n (DotsCT.Ink.stamp (flippedRow P))) := by
  intro b t p
  let H (i:ℕ) (B:DotsCT.Ink.I (n+1)×DotsCT.Ink.I (AstraRay.height (r₀ i))→Geom (α:k₂) (β:k₂))
      (x:DotsCT.Ink.I (n+1)×DotsCT.Ink.I (AstraRay.height (r₀ i))→O) : Prop :=
    Fed sm hs b₀ (r₀ i) n X J ιc π₀ z D b (E₀ i) (η i) (Y₀ i) B ∧
    Recovered α β n (AstraRay.height (r₀ i)) Z B (combine t (p i)) γ ζ c₀ f v' x ∧
    Invoice α δ n (AstraRay.height (r₀ i)) (W₀ i) u x h₂
  have H₀:∀ᶠ i in U₀,IsLocallyConstant (p i) ∧ (∀σ∈inertia,p i σ=1) ∧ ∃B x,H i B x := by
    filter_upwards [hc,hr,hh.eventually (eventually_ge_atTop (n+1)),hw.eventually (eventually_ge_atTop n)]
      with i hi hri hhi hwi
    exact hi.feed pk hlo (by omega) hhi hri he hb hζ mu hf hfix hv hZ hd hG h₂
  have ex (i:ℕ):∃B x,(∃B x,H i B x)→H i B x := by
    by_cases ha:∃B x,H i B x
    · obtain ⟨B,x,h⟩:=ha
      exact ⟨B,x,fun _=>h⟩
    exact ⟨0,0,fun h=>False.elim (ha h)⟩
  choose B x hx using ex
  have HL:∀ᶠ i in U₀,H i (B i) (x i):=H₀.mono fun i hi=>hx i hi.2.2
  obtain ⟨P,hP⟩:=across (N:=n+1) (h:=fun i=>AstraRay.height (r₀ i)) (fun i=>beam u (x i)) U₀
  refine ⟨B,P,HL.mono (fun _ hi=>hi.1),?_,banks (n:=n) (P:=P) (α:=α) pk.disk hh u h₂ hd hW (x:=x) hP
    (HL.mono fun _ hi=>hi.2.2)⟩
  have ht (j:DotsCT.Ink.I (n+1)) : Tendsto (fun i=>DotsCT.Ink.stamp (fun k=>x i (j,k))) U₀
      (𝓝 (P (unbeam u (n+1) j))) := by
    exact (tendsto_pi_nhds.mp hP (unbeam u (n+1) j)).congr'
      (Eventually.of_forall fun i=>(tape_unbeam u (x i) j).symm)
  obtain ⟨d₀,L,hL,heq⟩:=hZ
  refine ⟨d₀,L,hL,heq,?_⟩
  intro b' hb'
  exact node_fixed_strait (γ:=γ) (ζ:=ζ) (c:=c₀) pk.node_depth hf hv hL hh t p (fun i=>(2:ℕ)^(n+1) • framed (β/α) ((Disk.overA d₀ β).symm ∘ B i)) x
    (fun j=>P (unbeam u (n+1) j)) ht (H₀.mono fun _ hi=>⟨hi.1,hi.2.1⟩)
    (HL.mono fun _ hi=>hi.2.1 d₀ L hL heq) hb'

def Sail
    (sm:RadicalFrame α β) (hs:DotsCT.LocalTwo.Splits χ) (b₀:GI)
    (X:WithEis W p N q) (J:Model) (ιc:AA→+*ℂ)
    (π₀:(𝓞 W)→+*ZMod N) (z:ClassGroup (𝓞 W)→O)
    (D:∀n,Fibre X.S.e X.o n) (u:Oˣ)
    (θ:cutGroup χ→*G5.AstraOnePlace.Dyadic) (r₀:ℕ→ℕ) [∀i,Fact (r₀ i).Prime]
    (E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (AstraRay.height (r₀ i)))→Prop)
    (η:∀i,cutGroup χ→*Digit (AstraRay.height (r₀ i))) (Y₀:∀i,DotsCT.Ink.I (AstraRay.height (r₀ i))→Geom (α:k₂) (β:k₂))
    (U₀:Ultrafilter ℕ) (Z:Points (α:K₂) (β:K₂)→+K₂) (n:ℕ) (c₀:Oˣ) (P:DotsCT.Ink.I (n+1)→Tape) : Prop :=
  let b:=(G5.AstraOnePlace.scale u.val).comp θ
  let t:=branchMap hs b₀ ((shave (n+1)).comp b)
  let p:=fun i=>branchMap hs b₀ (η i)
  ∃(B:∀i,DotsCT.Ink.I (n+1)×DotsCT.Ink.I (AstraRay.height (r₀ i))→Geom (α:k₂) (β:k₂)) (ζ:A₂)
    (α₁:DotsCT.Ink.I (n+1)→Tate.U (n+1)) (γ:DotsCT.Ink.I (n+1)→G₂) (f:G₂) (v':ℕ→Unram.L),
    IsPrimitiveRoot ζ (2^(n+1+2):ℕ) ∧ High.Mark ζ α₁ γ ∧ cyclo 2 f ∧ f ζ=ζ ∧ Compatible f v' ∧
    (∀ᶠ i in U₀,Fed sm hs b₀ (r₀ i) n X J ιc π₀ z D b (E₀ i) (η i) (Y₀ i) (B i)) ∧
    DeepReads α β n f v' Z γ ζ c₀ (fun i=>AstraRay.height (r₀ i)) U₀ t p B P u

end Pulse
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.Pulse.Crew.feed
#print axioms DotsLift.CrossPrime.Triad.Pulse.mooring
#print axioms DotsLift.CrossPrime.Triad.Pulse.Sail
