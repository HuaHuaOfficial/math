import ReciprocalSums.GaloisActions.CrossGDock
import ReciprocalSums.GaloisActions.CrossGInvoice
import ReciprocalSums.LocalOperators.Ports
import ReciprocalSums.LocalOperators.Ration
import ReciprocalSums.ModularForms.CrossHRation

/-! Restrict a genuine row on the cut field. One tangent functional
pays at once for every value of its scalar argument. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.Selmer (Γ Ω Quad)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.WeilPairing.FixedOdd (Hand Wave)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.LocalTwo
open Radial (Strict Tape)
open OddBound (Vect)
open Triad.FixedOdd
open Artin (act)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open ReciprocalSums.DescentCohomology.Braid (subPlace Motion)
open scoped Classical Topology Pointwise
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

section
variable {χ:Quad ℚ} {α β:ℚ} {I:Type} [AddCommGroup I] {e n:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {F:cutField χ→+*k₂}
    {p:Polynomial (Store n)} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {X:Tape (α:cutField χ) (β:cutField χ) p} {a:I→AdjoinRoot p} {b:Γ ℚ→I}
    {q:ℕ} [Fact q.Prime] {d:GI}
variable {V:Type} [CommRing V] [Algebra O V] {ω:I→V} {t:Γ ℚ_[q]→I}
    {z:Γ ℚ_[q]→Tangent V (α:ℚ_[q]) (β:ℚ_[q]) e} {R:Set (Γ ℚ_[q])} {K:Subgroup (Γ ℚ_[q])}

/-- A single boundary for the whole additive row gives one on the
physical orbit for *every* scalar, including non-units. -/
theorem slab (ha:Wave e ω) (ht:Hand t) {N:ℕ}
    (h:∃v:Tangent V (α:ℚ_[q]) (β:ℚ_[q]) e,∀g∈R, rotary (α:ℚ_[q]) (β:ℚ_[q]) ha ht g v-v=N • z g) (c:V):
    paid K t e (N • fun g j=>(z g (c*ω j)).val) R:=by
  obtain ⟨v,hv⟩:=h
  refine ⟨fun j=>(v (c*ω j)).val,fun j=>(v (c*ω j)).property,fun g _ hg=>?_⟩
  funext j
  have hd:(2:V)^e∣c*ω (j+t g)-ω (t g)*(c*ω j):=by
    rw [mul_comm (ω (t g)),mul_assoc,←mul_sub]
    exact dvd_mul_of_dvd_right (ha.shift _ _) _
  change N • (z g (c*ω j)).val=
    act (α:ℚ_[q]) (β:ℚ_[q]) g (v (c*ω (j+t g))).val-(v (c*ω j)).val
  rw [Triad.FixedOdd.residue v hd]
  have hh:=congrArg (fun f:Tangent V (α:ℚ_[q]) (β:ℚ_[q]) e=>(f (c*ω j)).val) (hv g hg).symm
  simp only [AddMonoidHom.nsmul_apply,AddMonoidHom.sub_apply,rotary_at] at hh
  exact hh

theorem pier (hx:Strict (α:cutField χ) (β:cutField χ) s v B F p e X)
    (ha:Wave e a) (ht:Hand (b ∘ atVertex q d)) {N:ℕ}
    (h:∃v:Tangent (AdjoinRoot p) (α:ℚ_[q]) (β:ℚ_[q]) e,∀g∈R,
      rotary (α:ℚ_[q]) (β:ℚ_[q]) ha ht g v-v=N • dock A i q d hx g) (c:AdjoinRoot p):
    paid (subPlace (cutGroup χ) q d) (b ∘ atVertex q d) e
      (restrictAt (vertex q) d (N • strand A i α β a X c)) R:=by
  rw [show restrictAt (vertex q) d (N • strand A i α β a X c)=
    N • restrictAt (vertex q) d (strand A i α β a X c) by
      funext g j
      simp only [restrictAt,Pi.smul_apply,map_nsmul],dock_local A hx]
  exact slab ha ht (z:=dock A i q d hx) h c

end
variable {χ:Quad ℚ} {α β:ℚ} {e n k r K:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)} {F:cutField χ→+*k₂}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ)
    {p:ArithmeticFiber n} (Q:Lens p) {s v:Γ (cutField χ)→ℕ}
    {B:Set (Γ (cutField χ))} {I:Type} [AddCommGroup I]
    {q:ℕ} [hqq:Fact q.Prime] {d:GI}

lemma dock_sub {X Y:Tape (α:cutField χ) (β:cutField χ) (Q.raised k)}
    (hx:Strict (α:cutField χ) (β:cutField χ) s v B F (Q.raised k) e X)
    (hy:Strict (α:cutField χ) (β:cutField χ) s v B F (Q.raised k) e Y):
    dock A i q d (hx.difference hy)=dock A i q d hx-dock A i q d hy:=by
  funext g
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change Triad.place α β (vertex q) d (abroad i α β
    (X (A.pull (atVertex q d g)) x-Y (A.pull (atVertex q d g)) x))=_
  rw [map_sub,map_sub]
  rfl


end ReciprocalSums.CrossPrime.Triad.Braid
end
