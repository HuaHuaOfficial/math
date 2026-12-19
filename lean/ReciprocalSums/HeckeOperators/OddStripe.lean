import ReciprocalSums.PrincipalSeries.Start
import ReciprocalSums.HeckeOperators.OddPool
import ReciprocalSums.Modularity.OriginB

/-! The initial rows remain actual paid generators at every intermediate
quotient. The set is independent of the translated vector and the
choice of history; no hidden uniform extraction is required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Moving ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.DescentCohomology.Geometry IsLocalRing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]
local notation "Dy" => ReciprocalSums.OnePlace.Dyadic
local notation "DX" => ℕ × ℕ
variable {χ : Quad ℚ} {S : Finset ℕ} {θ : cutGroup χ →* Dy}
    {r : ℕ → ℕ} {η : ∀ i, cutGroup χ →* Digit (ReciprocalSums.RayClassGroups.height (r i))}
    {n d N e : ℕ} {p : ArithmeticFiber n} {L : Lens p}
    {ρ : Γ (cutField χ) →* (cutField χ).fixingSubgroup}
    {s v : ℕ → Γ (cutField χ) → ℕ} {m : ℚ} {U : Axes (Geom m)}
    {τ : Γ ℚ} {ι : AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {F F₁ : cutField χ →+* ℚ_[2]} {u : Ultrafilter ℕ}
    {C : Type} [CommRing C] [IsLocalRing C]
variable {b:∀j,Γ ℚ→Address n (ReciprocalSums.RayClassGroups.height (r j))}
    {θ₀:∀j,G₂→Address n (ReciprocalSums.RayClassGroups.height (r j))}
    {a:∀j,Address n (ReciprocalSums.RayClassGroups.height (r j))→L.space d}
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:ℕ→Unram.L}
    {Z:Points (m:C₂)→+C₂} {hm:m≠0} {hl:m≠1}

local notation "Line" => Tape (m:cutField χ) (L.raised d)


open ReciprocalSums.DescentCohomology.Weave
variable {H j₀ E:ℕ} {θ₁:∀j,G₂→Address n (ReciprocalSums.RayClassGroups.height (r j))}
  (A:Anchor χ ρ) (M:Dial (L.Index d) (L.space d))

def Stripe {W:Type} [CommRing W] [Algebra O W] (Q:W→+*L.space d)
    (ι:AA ≃ₐ[cutField χ] Ω (cutField χ)) (hm:m≠0) (hl:m≠1)
    (F₁ F:cutField χ→+*k₂) (s v:Γ (cutField χ)→ℕ) (r:ℕ)
    (S:Finset ℕ) (e:ℕ) (a:Address n (ReciprocalSums.RayClassGroups.height r)→L.space d)
    (b:GI→Address n (ReciprocalSums.RayClassGroups.height r))
    (θ₀ θ₁:G₂→Address n (ReciprocalSums.RayClassGroups.height r)) : Set (cutGroup χ→W→+Geom m) :=
  {x|∃ (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e a) (hu:Hand θ₀) (ht:Hand θ₁)
    (ho:∀g,θ₀ g+θ₁ g=0),x ∈ RootRows A Q M ι hm hl F₁ F s v r S b ha hu ht ho}

theorem stripe_cap {W:Type} [CommRing W] [Algebra O W] {Q:W→+*L.space d}
    {s' v':Γ (cutField χ)→ℕ} {r':ℕ} {a':Address n (ReciprocalSums.RayClassGroups.height r')→L.space d}
    {b':GI→Address n (ReciprocalSums.RayClassGroups.height r')}
    {i j:G₂→Address n (ReciprocalSums.RayClassGroups.height r')} {x:cutGroup χ→W→+Geom m}
    (hx:x ∈ Stripe A M Q ι hm hl F₁ F s' v' r' S e a' b' i j) :
    ∀g y,(2:ℕ)^e • x g y=0:=by
  obtain ⟨_,_,_,_,Z,_,_,_,_,hz,_,_,_,_,rfl⟩:=hx
  intro g y
  rw [reduce_at,weft_at,←map_nsmul,hz.capped,map_zero]

theorem stripe_meets (U:Axes (Geom m))
    {rawRows : Fin (2^E+1) → (ℕ × ℕ) → Tape (m:cutField χ) (L.raised d)}
    (hY:InitialRows A M hm hl ι F₁ F s v S r u a b θ₀ E rawRows)
    (hd:d ≤ j₀) (hj:j₀ ≤ H) (hru:Tendsto r u atTop)
    (ha:∀ᶠ i in (u:Filter ℕ),ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e (a i) ∧
      Hand (θ₀ i) ∧ Hand (θ₁ i) ∧ ∀g,θ₀ i g+θ₁ i g=0)
    (B:DX→Set (cutGroup χ→L.space j₀→+Geom m)) :
    Submodule.span O (Set.range (fun j=>inflateRow (L.fall (hd.trans hj))
      (reading A ι U (twin r u) (fun w=>w.1+1) (rawRows j))))  ≤
      Meets U (twin r u) (L.fall hj) e (fun i=>AddSubmonoid.closure
        (Stripe A M (L.fall hd) ι hm hl F₁ F (s i.2) (v i.2) (r i.2) S e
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
  obtain ⟨hα,hu,hv,ho⟩:=hi'
  apply AddSubmonoid.subset_closure
  exact Or.inl ⟨hα,hu,hv,ho,from_cluster (X:=fun l=>rawRows l i) (p:=z)
    A (L.fall hd) M hcluster hinj hX hdiff hei hα hu hv ho j⟩

end ReciprocalSums.DescentCohomology.Shore
end
