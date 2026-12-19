import ReciprocalSums.LocalOperators.Mooring
import ReciprocalSums.WeilPairing.PureClock

/-! Restrict an integral strict row at a split odd
place. This is the actual additive row, not just the residue of a
chosen coefficient. Its phase is the restriction of the same clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.OddBound
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {m:ℚ} {I:Type} [AddCommGroup I] {e n:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {F:cutField χ→+*k₂}
    {p:Polynomial (Store n)} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {X:Tape (m:cutField χ) p} {a:I→AdjoinRoot p} {b:Γ ℚ→I}
    {q:ℕ} [Fact q.Prime] {d:GI}

def dock (A:Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (q:ℕ) [Fact q.Prime] (d:GI) (hx:Strict (m:cutField χ) s v B F p e X)
    (g:Γ ℚ_[q]):Tangent (AdjoinRoot p) (m:ℚ_[q]) e:=
  AddMonoidHom.mk' (fun x:AdjoinRoot p=>(⟨twistedPoint (vertex q) d m
      (abroad i m (X (A.pull (atVertex q d g)) x)),by
    change (2:ℕ)^e • twistedPoint (vertex q) d m _=0
    rw [←map_nsmul,←map_nsmul,hx.capped,map_zero,map_zero]⟩:Vect (m:ℚ_[q]) e))
    (fun x y=>Subtype.ext (by
      change twistedPoint (vertex q) d m (abroad i m (X _ (x+y)))=
        twistedPoint (vertex q) d m _+twistedPoint (vertex q) d m _
      rw [map_add,map_add,map_add]))

theorem dock_read (hx:Strict (m:cutField χ) s v B F p e X)
    (g:Γ ℚ_[q]) (x:AdjoinRoot p):
    (dock A i q d hx g x).val=
      twistedPoint (vertex q) d m (abroad i m (X (A.pull (atVertex q d g)) x)):=rfl

theorem dock_near (hx:Strict (m:cutField χ) s v B F p e X)
    {J:Type} (bas:Module.Basis J O (AdjoinRoot p)) [Fintype J]:
    Loc (dock A i q d hx):=by
  intro g
  have hn (j:J):∀ᶠ f in 𝓝 g,
      X (A.pull (atVertex q d f)) (bas j)=X (A.pull (atVertex q d g)) (bas j):=
    (hx.continuousAt (bas j)).pre (A.cont.comp (atVertex q d).continuous) g
  filter_upwards [eventually_all.mpr hn] with f hf
  apply ReciprocalSums.WeilPairing.FixedOdd.unique bas
  intro j
  apply Subtype.ext
  rw [dock_read,dock_read,hf]

theorem Motion.rotor_at (hb:Motion (cutGroup χ) b)
    (hs:∀g,atVertex q d g∈cutGroup χ):
    Hand (b ∘ atVertex q d):=by
  obtain ⟨w,hw⟩:=hb.stop
  refine ⟨hb.near.pre (atVertex q d).continuous,fun g f=>?_,w,fun _=>hw _⟩
  rw [Function.comp_apply,map_mul]
  exact hb.plus _ (hs g) _ (hs f)

theorem dock_law (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hx:Strict (m:cutField χ) s v B F p e X)
    (ha:Wave e a) (hs:∀g,atVertex q d g∈cutGroup χ)
    (ht:Hand (b ∘ atVertex q d))
    (hw:∀g∈cutGroup χ,a (b g)=phase p s v (A.pull g)):
    ReciprocalSums.DescentCohomology.OddBound.Law (rotary (m:ℚ_[q]) ha ht) (dock A i q d hx):=by
  intro g f
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change (dock A i q d hx (g*f) x).val=(dock A i q d hx g x).val+
    act (m:ℚ_[q]) g (dock A i q d hx f (a (b (atVertex q d g))*x)).val
  rw [dock_read,dock_read,dock_read,map_mul,A.mul _ (hs g) _ (hs f),
    hx.rule,map_add,map_add,abroad_act he,A.on_cut _ (hs g),hw _ (hs g)]
  exact congrArg (fun y:Geom (placeMap (vertex q) m)=>
    twistedPoint (vertex q) d m (abroad i m (X (A.pull (atVertex q d g)) x))+y)
    (twisted_action (m:=m) (vertex q) d g
      (abroad i m (X (A.pull (atVertex q d f)) (phase p s v (A.pull (atVertex q d g))*x))))

theorem dock_local (hx:Strict (m:cutField χ) s v B F p e X)
    (a:I→AdjoinRoot p) (c:AdjoinRoot p):
    restrictAt (vertex q) d (strand A i m a X c)=
      fun g j=>(dock A i q d hx g (c*a j)).val:=rfl


variable {V:Type} [CommRing V] [Algebra O V] {α:I→V} {t:Γ ℚ_[q]→I}
    {z:Γ ℚ_[q]→Tangent V (m:ℚ_[q]) e} {R:Set (Γ ℚ_[q])} {K:Subgroup (Γ ℚ_[q])}

/-- A single boundary for the whole additive row gives one on the
physical orbit for *every* scalar, including non-units. -/
theorem slab (ha:Wave e α) (ht:Hand t) {N:ℕ}
    (h:∃v:Tangent V (m:ℚ_[q]) e,∀g∈R, rotary (m:ℚ_[q]) ha ht g v-v=N • z g) (c:V):
    paid K t e (N • fun g j=>(z g (c*α j)).val) R:=by
  obtain ⟨v,hv⟩:=h
  refine ⟨fun j=>(v (c*α j)).val,fun j=>(v (c*α j)).property,fun g _ hg=>?_⟩
  funext j
  have hd:(2:V)^e∣c*α (j+t g)-α (t g)*(c*α j):=by
    rw [mul_comm (α (t g)),mul_assoc,←mul_sub]
    exact dvd_mul_of_dvd_right (ha.shift _ _) _
  change N • (z g (c*α j)).val=
    act (m:ℚ_[q]) g (v (c*α (j+t g))).val-(v (c*α j)).val
  rw [ReciprocalSums.WeilPairing.FixedOdd.residue v hd]
  have hh:=congrArg (fun f:Tangent V (m:ℚ_[q]) e=>(f (c*α j)).val) (hv g hg).symm
  simp only [AddMonoidHom.nsmul_apply,AddMonoidHom.sub_apply,rotary_at] at hh
  exact hh

theorem pier (hx:Strict (m:cutField χ) s v B F p e X)
    (ha:Wave e a) (ht:Hand (b ∘ atVertex q d)) {N:ℕ}
    (h:∃v:Tangent (AdjoinRoot p) (m:ℚ_[q]) e,∀g∈R,
      rotary (m:ℚ_[q]) ha ht g v-v=N • dock A i q d hx g) (c:AdjoinRoot p):
    paid (subPlace (cutGroup χ) q d) (b ∘ atVertex q d) e
      (restrictAt (vertex q) d (N • strand A i m a X c)) R:=by
  rw [show restrictAt (vertex q) d (N • strand A i m a X c)=
    N • restrictAt (vertex q) d (strand A i m a X c) by
      funext g j
      simp only [restrictAt,Pi.smul_apply,map_nsmul],dock_local A hx]
  exact slab ha ht (z:=dock A i q d hx) h c

end ReciprocalSums.DescentCohomology.Braid
end
