import ReciprocalSums.GaloisActions.CrossGStrand
import ReciprocalSums.GaloisActions.CrossGClock

/-! Restriction of the same global test row to an odd branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.Selmer (Γ Ω Quad)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.WeilPairing.FixedOdd (Hand Wave)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.Radial (phase)
open Radial (Strict Tape)
open OddBound (Vect)
open Triad.FixedOdd
open Artin (act)
open ReciprocalSums.Frobenius Filter
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {α β:ℚ} {I:Type} [AddCommGroup I] {e n:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {F:cutField χ→+*k₂}
    {p:Polynomial (Store n)} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {X:Tape (α:cutField χ) (β:cutField χ) p} {a:I→AdjoinRoot p} {b:Γ ℚ→I}
    {q:ℕ} [Fact q.Prime] {d:GI}

def dock (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (q:ℕ) [Fact q.Prime] (d:GI) (hx:Strict (α:cutField χ) (β:cutField χ) s v B F p e X)
    (g:Γ ℚ_[q]):Tangent (AdjoinRoot p) (α:ℚ_[q]) (β:ℚ_[q]) e:=
  AddMonoidHom.mk' (fun x:AdjoinRoot p=>(⟨Triad.place α β (vertex q) d
      (abroad i α β (X (A.pull (atVertex q d g)) x)),by
    change (2:ℕ)^e • Triad.place α β (vertex q) d _=0
    rw [←map_nsmul,←map_nsmul,hx.capped,map_zero,map_zero]⟩:Vect (α:ℚ_[q]) (β:ℚ_[q]) e))
    (fun x y=>Subtype.ext (by
      change Triad.place α β (vertex q) d (abroad i α β (X _ (x+y)))=
        Triad.place α β (vertex q) d _+Triad.place α β (vertex q) d _
      rw [map_add,map_add,map_add]))

theorem dock_read (hx:Strict (α:cutField χ) (β:cutField χ) s v B F p e X)
    (g:Γ ℚ_[q]) (x:AdjoinRoot p):
    (dock A i q d hx g x).val=
      Triad.place α β (vertex q) d (abroad i α β (X (A.pull (atVertex q d g)) x)):=rfl

theorem dock_near (hx:Strict (α:cutField χ) (β:cutField χ) s v B F p e X)
    {J:Type} (bas:Module.Basis J O (AdjoinRoot p)) [Fintype J]:
    Loc (dock A i q d hx):=by
  intro g
  have hn (j:J):∀ᶠ f in 𝓝 g,
      X (A.pull (atVertex q d f)) (bas j)=X (A.pull (atVertex q d g)) (bas j):=
    (hx.continuousAt (bas j)).pre (A.cont.comp (atVertex q d).continuous) g
  filter_upwards [eventually_all.mpr hn] with f hf
  apply Triad.FixedOdd.unique bas
  intro j
  apply Subtype.ext
  rw [dock_read,dock_read,hf]

theorem dock_law (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hx:Strict (α:cutField χ) (β:cutField χ) s v B F p e X)
    (ha:Wave e a) (hs:∀g,atVertex q d g∈cutGroup χ)
    (ht:Hand (b ∘ atVertex q d))
    (hw:∀g∈cutGroup χ,a (b g)=phase p s v (A.pull g)):
    ReciprocalSums.DescentCohomology.OddBound.Law (rotary (α:ℚ_[q]) (β:ℚ_[q]) ha ht) (dock A i q d hx):=by
  intro g f
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change (dock A i q d hx (g*f) x).val=(dock A i q d hx g x).val+
    act (α:ℚ_[q]) (β:ℚ_[q]) g (dock A i q d hx f (a (b (atVertex q d g))*x)).val
  rw [dock_read,dock_read,dock_read,map_mul,A.mul _ (hs g) _ (hs f),
    hx.rule,map_add,map_add,abroad_act he,A.on_cut _ (hs g),hw _ (hs g)]
  exact congrArg (fun y:Geom (placeMap (vertex q) α) (placeMap (vertex q) β)=>
    Triad.place α β (vertex q) d (abroad i α β (X (A.pull (atVertex q d g)) x))+y)
    (Triad.place_act (α:=α) (β:=β) (vertex q) d g
      (abroad i α β (X (A.pull (atVertex q d f)) (phase p s v (A.pull (atVertex q d g))*x))))

theorem dock_local (hx:Strict (α:cutField χ) (β:cutField χ) s v B F p e X)
    (a:I→AdjoinRoot p) (c:AdjoinRoot p):
    restrictAt (vertex q) d (strand A i α β a X c)=
      fun g j=>(dock A i q d hx g (c*a j)).val:=rfl

end ReciprocalSums.CrossPrime.Triad.Braid
end
