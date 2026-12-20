import ReciprocalSums.GaloisActions.CrossGSurvey
import ReciprocalSums.GaloisActions.CrossGReflect

/-! Cross a lower strict row with a true CM derivative.  The strict row
is passed to the current lattice by the *same* quotient as the clock.
The old switched primes remain reserved for the combined transverse pair.
The moving prime is paid later, once on the sum. -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.Selmer (Γ Ω Quad)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing ReciprocalSums.Frobenius
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.WeilPairing.FixedOdd
open Finset MulAction Filter ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Pass
open Radial (Strict Tape)
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.WeilPairing.Unramified ReciprocalSums.WeilPairing.Descent
open scoped Classical Topology Pointwise ReciprocalSums.EllipticCurves.Center.System
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]

variable {χ:Quad ℚ} {α β:ℚ} {e E B C n:ℕ} {q:ℕ} [Fact q.Prime]
    {H:Subgroup GI} {I V J:Type} [AddCommGroup I] [CommRing V]
    [Algebra O V] [Fintype J] {a:I→V} {b:GI→I}
    {Y:GI→V→+Geom α β}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {p:Polynomial (Store n)} (T:V→+*AdjoinRoot p)
    {α₀:I→AdjoinRoot p} {F₂:cutField χ→+*k₂} {s v:Γ (cutField χ)→ℕ}
    {Z Z₀ Z₁:Tape (α:cutField χ) (β:cutField χ) p} {S:Finset ℕ} {r:ℕ}

open ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.EllipticCurves.Tower.Binary.Port
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass
variable {p':ArithmeticFiber n} (Q:Lens p') {k N:ℕ}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
open Triad.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.TateModule
variable {K:ℕ} {ε:ℚ} {U:Axes (Geom α β)} {τ:GI}

theorem quiet_strict (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ) (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e α₀)
    (hph:∀g∈cutGroup χ,α₀ (b g)=ReciprocalSums.DescentCohomology.Radial.phase p s v (A.pull g))
    (hx:Strict (α:cutField χ) (β:cutField χ) s v (outside ρ r S) F₂ p e Z)
    (hq:q∉S) (ho:q≠2) (hr:¬q∣r) {g:GI} (hg:g∈cutGroup χ)
    (hi:AtInertia q g) : weft A i α β Z g=0 := by
  apply AddMonoidHom.ext
  intro t
  have hc:=(Braid.strand_thread A he ha hx hph t).calm
    (Braid.strand_quiet A hx i α₀ t) hρ hS ho hq hr hg hi
  have hh:=congrFun hc 0
  rw [Braid.strand,ha.origin,mul_one] at hh
  exact hh

private theorem paid_zero_table {K:Type} [Field K] [CharZero K] {α β:K}
    {H:Subgroup (Γ K)} {L:Set (Γ K)} {b:Γ K→I} {X:Γ K→V→+Geom α β}
    (hx:∀g∈H,g∈L→X g=0) : paid H a b e X L := by
  refine ⟨0,fun v=>by rw [AddMonoidHom.zero_apply,Braid.nat_zero],?_⟩
  intro g hg hL
  rw [hx g hg hL]
  apply AddMonoidHom.ext
  intro t
  change 0 = (G5.CTSk.actHom (stable α β) g) 0 - 0
  rw [map_zero,sub_zero]

theorem paid_of_quiet {α β:ℚ} {H:Subgroup GI} {q:ℕ} [Fact q.Prime]
    {X:GI→V→+Geom α β} (d:GI) {L:Set (Γ ℚ_[q])}
    (hx:∀g∈ReciprocalSums.DescentCohomology.Braid.subPlace H q d,g∈L→X (atVertex q d g)=0) :
    paid (ReciprocalSums.DescentCohomology.Braid.subPlace H q d) a (b ∘ atVertex q d) e (restrictAt (vertex q) d X) L := by
  apply paid_zero_table
  intro g hg hL
  apply AddMonoidHom.ext
  intro t
  change Triad.place α β (vertex q) d (X (atVertex q d g) t)=0
  rw [hx g hg hL,AddMonoidHom.zero_apply,map_zero]

omit [Algebra O V] in
theorem scaled_zero (C:ℕ) {X:GI→AdjoinRoot p→+Geom α β} {g:GI} (hx:X g=0) :
    ((2:ℕ)^C • reduceRow T X) g=0:=by
  apply AddMonoidHom.ext
  intro v
  simp only [Pi.smul_apply,AddMonoidHom.nsmul_apply,reduce_at,hx,AddMonoidHom.zero_apply,Braid.nat_zero]

/-- A strict row pulled to a thicker ring and a genuine (flipped) CM row.
At old auxiliary places the caller may discharge the *aggregate* cup only. -/
theorem at_ordinary {C₂:ℕ} {r:ℕ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {t:cutGroup χ} {ψ:cutGroup χ→*Digit (ReciprocalSums.RayClassGroups.height r)} (u:Oˣ)
    (hθ:Visible (cutGroup χ) S θ) (hψ:Signed r t ψ)
    (sm:RadicalFrame α β) (base:Base α β U χ τ) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hB:∀q:ℕ,∀[Fact q.Prime],q≠2→q∉S→¬q∣Geometry.bad α β) (hC':Braid.OddDeck.table_floor sm hS ≤ C₂)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (hC:discount α β hα hm hl hS ≤ C)
    {β₀:GI→Address n (ReciprocalSums.RayClassGroups.height r)} {α₀:Address n (ReciprocalSums.RayClassGroups.height r)→AdjoinRoot p}
    {a:Address n (ReciprocalSums.RayClassGroups.height r)→V}
    (hb:ReciprocalSums.DescentCohomology.Braid.Motion (cutGroup χ) β₀) (heq:β₀=ReciprocalSums.DescentCohomology.Braid.roll θ r ψ u n)
    (M:Dial J V) (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e a)
    (ht:∀j,T (a j)=α₀ j) (hα₀:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e α₀)
    (hph:∀g∈cutGroup χ,α₀ (β₀ g)=ReciprocalSums.DescentCohomology.Radial.phase p s v (A.pull g))
    (hx:Strict (α:cutField χ) (β:cutField χ) s v (outside ρ r S) F₂ p e Z)
    (hxZ:Z=(2:ℕ)^B • (Z₁-Z₀))
    (z:GI) (hc:∀c,Braid.cleared (cutGroup χ) β₀ E (Braid.strand A i α β α₀ Z₀ c) 0 q z)
    (hf:∀c,Braid.cleared (cutGroup χ) β₀ E (Braid.strand A i α β α₀ Z₁ c) 0 q z)
    (hy:Thread (cutGroup χ) a (-β₀) e Y)
    {P D:Address n (ReciprocalSums.RayClassGroups.height r)→Geom α β}
    {Z':GI→Address n (ReciprocalSums.RayClassGroups.height r)→Geom α β}
    (hz:Triad.TwistedDescent χ (-β₀) e P D Z') (hfix:Braid.OddDeck.Fixed χ q P)
    (hyz:Braid.OddDeck.Represents χ (-β₀) e C₂ Z' Y) (hqo:q≠2) (hnr:¬q∣r):
    Split (ReciprocalSums.DescentCohomology.Braid.subPlace (cutGroup χ) q z) (2^e)
      (localValue (vertex q) z (cup M hα hm hl e a β₀ ((2:ℕ)^C • reduceRow T (weft A i α β Z)) Y)) :=by
  subst β₀
  let β₀:=ReciprocalSums.DescentCohomology.Braid.roll θ r ψ u n
  have hxw:=(Thread.reduce T ht (weft_thread A he hx hph)).rescale ((2:ℕ)^C)
  refine cleared.total M hα hm hl ha hb hxw hy (Center.cut_open χ) hqo z ?_
  have h2:¬q∣2:=mt (Nat.prime_dvd_prime_iff_eq (Fact.out:q.Prime) Nat.prime_two).mp hqo
  obtain ⟨J₀,hJ,hq,j,H⟩:=ReciprocalSums.WeilPairing.FixedOdd.branch (r:=q) z
  let L:Set (Γ ℚ_[q]):={g|InQ J₀ (atVertex q z g)}
  have h0 (g:Γ ℚ_[q]) (hg:g∈ReciprocalSums.DescentCohomology.Braid.subPlace (cutGroup χ) q z) (hL:g∈L) :
      β₀ (atVertex q z g)=0:=Braid.cold_table hθ hψ h2 hnr z J₀ u n g hg hL
  have h0' (g:Γ ℚ_[q]) (hg:g∈ReciprocalSums.DescentCohomology.Braid.subPlace (cutGroup χ) q z) (hL:g∈L) :
      (-β₀) (atVertex q z g)=0:=by rw [Pi.neg_apply,h0 _ hg hL,neg_zero]
  have hv:q∈S→∀g,atVertex q z g∈cutGroup χ:=
    fun hs=>old_vertex (Center.cut_open χ) hθ hs z
  have hgood:q∉S→¬q∣Geometry.bad α β:=hB q hqo
  have H':=Braid.OddDeck.at_branch sm hS hC' base hb.backwards h2 hgood z J₀ H hv h0' hz hfix
  refine Or.inr ⟨J₀,hJ,hq,H.stable,?_,Braid.OddDeck.on_sheet M ha hy z L h0' h0' H' hyz⟩
  by_cases hqS:q∈S
  · exact old_strict A T M hα hm hl hS hC he ha ht hph hx hxZ hqS hqo z J₀ H (hv hqS)
      (fun g hg=>h0 g (hv hqS g) hg) hc hf
  refine paid_of_quiet z ?_
  intro g hg hI
  exact scaled_zero T C (quiet_strict A hS he hρ hα₀ hph hx hqS hqo hnr hg
    (show AtInertia q (atVertex q z g) from ⟨J₀,hJ,hq,hI⟩))

theorem genuine_places {C₂:ℕ} {r:ℕ} [hr:Fact r.Prime] {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {t:cutGroup χ} {ψ:cutGroup χ→*Digit (ReciprocalSums.RayClassGroups.height r)} (u:Oˣ)
    (hθ:Visible (cutGroup χ) S θ) (hψ:Signed r t ψ)
    (sm:RadicalFrame α β) (base:Base α β U χ τ) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hB:∀q:ℕ,∀[Fact q.Prime],q≠2→q∉S→¬q∣Geometry.bad α β) (hC':Braid.OddDeck.table_floor sm hS ≤ C₂)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (hC:discount α β hα hm hl hS ≤ C)
    {β₀:GI→Address n (ReciprocalSums.RayClassGroups.height r)} {α₀:Address n (ReciprocalSums.RayClassGroups.height r)→AdjoinRoot p}
    {a:Address n (ReciprocalSums.RayClassGroups.height r)→V}
    (hb:ReciprocalSums.DescentCohomology.Braid.Motion (cutGroup χ) β₀) (heq:β₀=ReciprocalSums.DescentCohomology.Braid.roll θ r ψ u n)
    (M:Dial J V) (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e a)
    (ht:∀j,T (a j)=α₀ j) (hα₀:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e α₀)
    (hph:∀g∈cutGroup χ,α₀ (β₀ g)=ReciprocalSums.DescentCohomology.Radial.phase p s v (A.pull g))
    (hx:Strict (α:cutField χ) (β:cutField χ) s v (outside ρ r S) F₂ p e Z)
    (hxZ:Z=(2:ℕ)^B • (Z₁-Z₀))

    (hc:∀c,∀p':ℕ,∀[Fact p'.Prime], p'≠2→∀z:GI,
        Braid.cleared (cutGroup χ) β₀ E (Braid.strand A i α β α₀ Z₀ c) 0 p' z)
    (hf:∀c,∀p':ℕ,∀[Fact p'.Prime], p'≠2→∀z:GI,
        Braid.cleared (cutGroup χ) β₀ E (Braid.strand A i α β α₀ Z₁ c) 0 p' z)
    (hy:Thread (cutGroup χ) a β₀ e Y)
    {P D:Address n (ReciprocalSums.RayClassGroups.height r)→Geom α β}
    {Z':GI→Address n (ReciprocalSums.RayClassGroups.height r)→Geom α β}
    (hz:Triad.TwistedDescent χ (-β₀) e P D Z')
    (hyz:Braid.OddDeck.Represents χ (-β₀) e C₂ Z' Y)
    (ℓ:ℕ) (old:Finset ℕ)
    (hfix:∀q:ℕ,∀[Fact q.Prime],q≠2→q≠r→q≠ℓ→q∉old→Braid.OddDeck.Fixed χ q P)
    {γ:GI} (hγ:γ∉cutGroup χ) (x:V) :
    ∀q:ℕ,∀[Fact q.Prime],q≠2→q≠ℓ→q∉insert r old→∀z:GI,
      Split (ReciprocalSums.DescentCohomology.Braid.subPlace (cutGroup χ) q z) (2^e)
        (localValue (vertex q) z (cup M hα hm hl e a β₀
          ((2:ℕ)^C • reduceRow T (weft A i α β Z)) (shiftBy x (against γ Y)))):=by
  intro q hq hqo hqℓ hqold z
  have hqr:q≠r:=fun e=>hqold (mem_insert.mpr (Or.inl e))
  have hnr:¬q∣r:=mt (Nat.prime_dvd_prime_iff_eq hq.out hr.out).mp hqr
  have hanti:ReciprocalSums.DescentCohomology.Braid.Reflects χ β₀:=heq.symm ▸ ReciprocalSums.DescentCohomology.Braid.roll_reflects hθ hψ u n
  have hback:ReciprocalSums.DescentCohomology.Braid.Reflects χ (-β₀):=by
    intro y hn g hg
    simp only [Pi.neg_apply,hanti y hn g hg]
  obtain ⟨hZ,hF,hR⟩:=Braid.ReturnRow.return_at hback hγ hz (hfix q hqo hqr hqℓ (fun h=>hqold (mem_insert.mpr (Or.inr h)))) hyz x
  exact at_ordinary A T u hθ hψ sm base hS hB hC' he hρ hα hm hl hC hb heq M ha ht hα₀
    hph hx hxZ z (fun c=>hc c q hqo z) (fun c=>hf c q hqo z)
    ((hy.negative_at hanti hγ).translated x) hZ hF hR hqo hnr

end ReciprocalSums.CrossPrime.Triad.Weave
end
