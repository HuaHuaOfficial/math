import DotsCrossKAStart
import DotsCrossGODPool
import DotsCrossGOrigin
import DotsCrossMRowPress

/-! The initial rows remain actual paid generators at every intermediate
quotient. The set is independent of the translated vector and the
choice of history; no hidden uniform extraction is required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace DotsLift.CrossPrime.Triad.Shore
open DotsCurve DotsCurve.Center DotsCurve.Evaluation DotsCurve.TateImage
open DotsCurve.Derivative DotsCurve.Inert DotsCurve.Horizontal
open DotsCurve.Derivative.Distribution.Fixed (representative repr_val)
open AstraSelmer (Γ Ω Quad Cuts)
open G5.AstraTate G5.AstraShear Filter AstraRay G5.AstraOnePlace
open DotsCurve.Tower.Binary.Port DotsCT.Radial DotsCT.Pass G5.AstraFrob
open DotsCT.Shore
open DotsCT.Braid (Motion roll Reflects)
open Triad.Braid
open DotsCT.Movement DotsCurve.Tower DotsCT.Pass.Lens
open DotsWeil DotsWeil.Moving DotsCurve.Center.Receiver.CM.AxisPair
open DotsCurve.Tower.Binary DotsCurve.Tower.Binary.Duo DotsCurve.Tower.Binary.Duo.Physical
open DotsCT.LocalTwo DotsCT.LocalTwo.Unram DotsCT.LocalTwo.Unram.Generator
open AstraResidual AstraTame G5.AstraPrimary Triad.Geometry IsLocalRing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]
local notation "Dy" => G5.AstraOnePlace.Dyadic
local notation "DX" => ℕ × ℕ
variable {χ : Quad ℚ} {S : Finset ℕ} {θ : cutGroup χ →* Dy}
    {r : ℕ → ℕ} {η : ∀ i, cutGroup χ →* Digit (AstraRay.height (r i))}
    {n d N e : ℕ} {p : ArithmeticFiber n} {L : Lens p}
    {ρ : Γ (cutField χ) →* (cutField χ).fixingSubgroup}
    {s v : ℕ → Γ (cutField χ) → ℕ} {α β : ℚ} {U : Axes (Geom α β)}
    {τ : Γ ℚ} {ι : AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {F F₁ : cutField χ →+* ℚ_[2]} {u : Ultrafilter ℕ}
    {C : Type} [CommRing C] [IsLocalRing C]
variable {b:∀j,Γ ℚ→Address n (AstraRay.height (r j))}
    {θ₀:∀j,G₂→Address n (AstraRay.height (r j))}
    {a:∀j,Address n (AstraRay.height (r j))→L.space d}
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:ℕ→Unram.L}
    {Z:Points (α:C₂) (β:C₂)→+C₂} {hα:α≠0} {hm:β≠0} {hl:α≠β}




open Triad.Weave
variable {H j₀ E:ℕ} {θ₁:∀j,G₂→Address n (AstraRay.height (r j))}
  (A:DotsCurve.Tower.Binary.Port.Anchor χ ρ) (M:Dial (L.Index d) (L.space d))

def Stripe {W:Type} [CommRing W] [Algebra O W] (Q:W→+*L.space d)
    (ι:AA ≃ₐ[cutField χ] Ω (cutField χ)) (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (F₁ F:cutField χ→+*k₂) (s v:Γ (cutField χ)→ℕ) (r:ℕ)
    (S:Finset ℕ) (e:ℕ) (a:Address n (AstraRay.height r)→L.space d)
    (b:GI→Address n (AstraRay.height r))
    (θ₀ θ₁:G₂→Address n (AstraRay.height r)) : Set (cutGroup χ→W→+Geom α β) :=
  {x|∃ (ha:DotsCurve.Tower.Binary.Duo.Wave e a) (hu:Hand θ₀) (ht:Hand θ₁)
    (ho:∀g,θ₀ g+θ₁ g=0),x ∈ RootRows A Q M ι hα hm hl F₁ F s v r S b ha hu ht ho}

theorem stripe_cap {W:Type} [CommRing W] [Algebra O W] {Q:W→+*L.space d}
    {s' v':Γ (cutField χ)→ℕ} {r':ℕ} {a':Address n (AstraRay.height r')→L.space d}
    {b':GI→Address n (AstraRay.height r')}
    {i j:G₂→Address n (AstraRay.height r')} {x:cutGroup χ→W→+Geom α β}
    (hx:x ∈ Stripe A M Q ι hα hm hl F₁ F s' v' r' S e a' b' i j) :
    ∀g y,(2:ℕ)^e • x g y=0:=by
  obtain ⟨_,_,_,_,Z,_,_,_,_,hz,_,_,_,_,rfl⟩:=hx
  intro g y
  rw [reduce_at,weft_at,←map_nsmul,hz.capped,map_zero]

theorem stripe_meets (U:Axes (Geom α β))
    {rawRows : Fin (2^E+1) → (ℕ × ℕ) → Triad.Radial.Tape (α:cutField χ) (β:cutField χ) (L.raised d)}
    (hY:InitialRows A M hα hm hl ι F₁ F s v S r u a b θ₀ E rawRows)
    (hd:d ≤ j₀) (hj:j₀ ≤ H) (hru:Tendsto r u atTop)
    (ha:∀ᶠ i in (u:Filter ℕ),DotsCurve.Tower.Binary.Duo.Wave e (a i) ∧
      Hand (θ₀ i) ∧ Hand (θ₁ i) ∧ ∀g,θ₀ i g+θ₁ i g=0)
    (B:DX→Set (cutGroup χ→L.space j₀→+Geom α β)) :
    Submodule.span O (Set.range (fun j=>inflateRow (L.fall (hd.trans hj))
      (reading A ι U (twin r u) (fun w=>w.1+1) (rawRows j))))  ≤ 
      Meets U (twin r u) (L.fall hj) e (fun i=>AddSubmonoid.closure
        (Stripe A M (L.fall hd) ι hα hm hl F₁ F (s i.2) (v i.2) (r i.2) S e
          (a i.2) (b i.2) (θ₀ i.2) (θ₁ i.2) ∪ B i)) := by
  have ht:Tendsto (fun j:DX=>j.1+1) (twin r u:Filter DX) atTop:=
    tendsto_atTop_mono (fun _=>Nat.le_succ _) (twin_first hru)
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨j,hj'⟩ := hx
  rw [← hj']
  refine strict_meets (s:=s ∘ Prod.snd) (v:=v ∘ Prod.snd) (X:=rawRows j) (F:=F)
    (N:=fun i:DX=>outside ρ (r i.2) S) A ι U ht
    (hY.tail.mono fun _ hi=>hi.2.1 j) (L.fall hj) (L.fall hd) (L.fall (hd.trans hj))
    (lens_tower L hd hj) e _ ?_
  filter_upwards [hY.tail,ht.eventually (eventually_ge_atTop e),
    (twin_last r u).eventually ha] with i hi hei hi'
  obtain ⟨hinj,hX,E₁,b₁,m',_,X,z,hcluster,hdiff⟩:=hi
  obtain ⟨hv₀,hu,hv,ho⟩:=hi'
  apply AddSubmonoid.subset_closure
  exact Or.inl ⟨hv₀,hu,hv,ho,from_cluster (X:=fun l=>rawRows l i) (p:=z)
    A (L.fall hd) M hcluster hinj hX hdiff hei hv₀ hu hv ho j⟩

#print axioms stripe_cap
#print axioms stripe_meets
end DotsLift.CrossPrime.Triad.Shore
end