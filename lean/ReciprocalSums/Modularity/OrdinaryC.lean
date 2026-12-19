import ReciprocalSums.Modularity.SurveyC
import ReciprocalSums.Modularity.ReflectC

/-! Cross a lower strict row with a true CM derivative.  The strict row
is passed to the current lattice by the *same* quotient as the clock.
The old switched primes remain reserved for the combined transverse pair.
The moving prime is paid later, once on the sum. -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing ReciprocalSums.Frobenius
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.WeilPairing.FixedOdd
open Finset MulAction Filter ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.WeilPairing.Unramified ReciprocalSums.WeilPairing.Descent
open scoped Classical Topology Pointwise ReciprocalSums.EllipticCurves.Center.System
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]

variable {χ:Quad ℚ} {m:ℚ} {e E B C n:ℕ} {q:ℕ} [Fact q.Prime]
    {H:Subgroup GI} {I V J:Type} [AddCommGroup I] [CommRing V]
    [Algebra O V] [Fintype J] {a:I→V} {b:GI→I}
    {Y:GI→V→+Geom m}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {p:Polynomial (Store n)} (T:V→+*AdjoinRoot p)
    {α:I→AdjoinRoot p} {F₂:cutField χ→+*k₂} {s v:Γ (cutField χ)→ℕ}
    {Z Z₀ Z₁:Tape (m:cutField χ) p} {S:Finset ℕ} {r:ℕ}

open ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.EllipticCurves.Tower.Binary.Port
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass
variable {p':ArithmeticFiber n} (Q:Lens p') {k N:ℕ}
    {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.TateModule
variable {K:ℕ} {ε:ℚ} {U:Axes (Geom m)} {τ:GI}

theorem quiet_strict (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ) (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e α)
    (hph:∀g∈cutGroup χ,α (b g)=ReciprocalSums.DescentCohomology.Radial.phase p s v (A.pull g))
    (hx:Strict (m:cutField χ) s v (outside ρ r S) F₂ p e Z)
    (hq:q∉S) (ho:q≠2) (hr:¬q∣r) {g:GI} (hg:g∈cutGroup χ)
    (hi:AtInertia q g) : weft A i m Z g=0 := by
  apply AddMonoidHom.ext
  intro t
  have hc:=(Braid.strand_thread A he ha hx hph t).calm
    (Braid.strand_quiet A hx i α t) hρ hS ho hq hr hg hi
  have hh:=congrFun hc 0
  rw [Braid.strand,ha.origin,mul_one] at hh
  exact hh

private theorem paid_zero_table {K:Type} [Field K] [CharZero K] {m:K}
    {H:Subgroup (Γ K)} {L:Set (Γ K)} {b:Γ K→I} {X:Γ K→V→+Geom m}
    (hx:∀g∈H,g∈L→X g=0) : paid H a b e X L := by
  refine ⟨0,fun v=>by rw [AddMonoidHom.zero_apply,smul_zero],?_⟩
  intro g hg hL
  rw [hx g hg hL]
  apply AddMonoidHom.ext
  intro t
  change 0 = (actHom m g) 0 - 0
  rw [map_zero,sub_zero]

theorem paid_of_quiet {m:ℚ} {H:Subgroup GI} {q:ℕ} [Fact q.Prime]
    {X:GI→V→+Geom m} (d:GI) {L:Set (Γ ℚ_[q])}
    (hx:∀g∈Braid.subPlace H q d,g∈L→X (atVertex q d g)=0) :
    paid (Braid.subPlace H q d) a (b ∘ atVertex q d) e (restrictAt (vertex q) d X) L := by
  apply paid_zero_table
  intro g hg hL
  apply AddMonoidHom.ext
  intro t
  change twistedPoint (vertex q) d m (X (atVertex q d g) t)=0
  rw [hx g hg hL,AddMonoidHom.zero_apply,map_zero]

omit [Algebra O V] in
theorem scaled_zero (C:ℕ) {X:GI→AdjoinRoot p→+Geom m} {g:GI} (hx:X g=0) :
    ((2:ℕ)^C • reduceRow T X) g=0:=by
  apply AddMonoidHom.ext
  intro v
  simp only [Pi.smul_apply,AddMonoidHom.nsmul_apply,reduce_at,hx,AddMonoidHom.zero_apply,smul_zero]

/-- A strict row pulled to a thicker ring and a genuine (flipped) CM row.
At old auxiliary places the caller may discharge the *aggregate* cup only. -/
theorem at_ordinary {C₂:ℕ} {r:ℕ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {t:cutGroup χ} {ψ:cutGroup χ→*Digit (ReciprocalSums.RayClassGroups.height r)} (u:Oˣ)
    (hθ:Visible (cutGroup χ) S θ) (hψ:Signed r t ψ)
    (sm:Sample K ε m) (base:Base m U χ τ) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hB:∀q:ℕ,∀[Fact q.Prime],q≠2→q∉S→¬q∣Geometry.bad m) (hC':Braid.OddDeck.table_floor sm hS ≤ C₂)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ)
    (hm:m≠0) (hl:m≠1) (hC:discount m hm hl hS ≤ C)
    {β:GI→Address n (ReciprocalSums.RayClassGroups.height r)} {α:Address n (ReciprocalSums.RayClassGroups.height r)→AdjoinRoot p}
    {a:Address n (ReciprocalSums.RayClassGroups.height r)→V}
    (hb:Braid.Motion (cutGroup χ) β) (heq:β=Braid.roll θ r ψ u n)
    (M:Dial J V) (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e a)
    (ht:∀j,T (a j)=α j) (hα:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e α)
    (hph:∀g∈cutGroup χ,α (β g)=ReciprocalSums.DescentCohomology.Radial.phase p s v (A.pull g))
    (hx:Strict (m:cutField χ) s v (outside ρ r S) F₂ p e Z)
    (hxZ:Z=(2:ℕ)^B • (Z₁-Z₀))
    (z:GI) (hc:∀c,Braid.cleared (cutGroup χ) β E (Braid.strand A i m α Z₀ c) 0 q z)
    (hf:∀c,Braid.cleared (cutGroup χ) β E (Braid.strand A i m α Z₁ c) 0 q z)
    (hy:Thread (cutGroup χ) a (-β) e Y)
    {P D:Address n (ReciprocalSums.RayClassGroups.height r)→Geom m}
    {Z':GI→Address n (ReciprocalSums.RayClassGroups.height r)→Geom m}
    (hz:Braid.TwistedDescent χ (-β) e P D Z') (hfix:Braid.OddDeck.Fixed χ q P)
    (hyz:Braid.OddDeck.Represents χ (-β) e C₂ Z' Y) (hqo:q≠2) (hnr:¬q∣r):
    Split (Braid.subPlace (cutGroup χ) q z) (2^e)
      (localValue (vertex q) z (cup M hm hl e a β ((2:ℕ)^C • reduceRow T (weft A i m Z)) Y)) :=by
  subst β
  let β:=Braid.roll θ r ψ u n
  have hxw:=(Thread.reduce T ht (weft_thread A he hx hph)).rescale ((2:ℕ)^C)
  refine cleared.total M hm hl ha hb hxw hy (Center.cut_open χ) hqo z ?_
  have h2:¬q∣2:=mt (Nat.prime_dvd_prime_iff_eq (Fact.out:q.Prime) Nat.prime_two).mp hqo
  obtain ⟨J₀,hJ,hq,j,H⟩:=branch (r:=q) z
  let L:Set (Γ ℚ_[q]):={g|InQ J₀ (atVertex q z g)}
  have h0 (g:Γ ℚ_[q]) (hg:g∈Braid.subPlace (cutGroup χ) q z) (hL:g∈L) :
      β (atVertex q z g)=0:=Braid.cold_table hθ hψ h2 hnr z J₀ u n g hg hL
  have h0' (g:Γ ℚ_[q]) (hg:g∈Braid.subPlace (cutGroup χ) q z) (hL:g∈L) :
      (-β) (atVertex q z g)=0:=by rw [Pi.neg_apply,h0 _ hg hL,neg_zero]
  have hv:q∈S→∀g,atVertex q z g∈cutGroup χ:=
    fun hs=>old_vertex (Center.cut_open χ) hθ hs z
  have hgood:q∉S→¬q∣Geometry.bad m:=hB q hqo
  have H':=Braid.OddDeck.at_branch sm hS hC' base hb.backwards h2 hgood z J₀ H hv h0' hz hfix
  refine Or.inr ⟨J₀,hJ,hq,H.stable,?_,Braid.OddDeck.on_sheet M ha hy z L h0' h0' H' hyz⟩
  by_cases hqS:q∈S
  · exact old_strict A T M hm hl hS hC he ha ht hph hx hxZ hqS hqo z J₀ H (hv hqS)
      (fun g hg=>h0 g (hv hqS g) hg) hc hf
  refine paid_of_quiet z ?_
  intro g hg hI
  exact scaled_zero T C (quiet_strict A hS he hρ hα hph hx hqS hqo hnr hg
    (show AtInertia q (atVertex q z g) from ⟨J₀,hJ,hq,hI⟩))

theorem genuine_places {C₂:ℕ} {r:ℕ} [hr:Fact r.Prime] {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {t:cutGroup χ} {ψ:cutGroup χ→*Digit (ReciprocalSums.RayClassGroups.height r)} (u:Oˣ)
    (hθ:Visible (cutGroup χ) S θ) (hψ:Signed r t ψ)
    (sm:Sample K ε m) (base:Base m U χ τ) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hB:∀q:ℕ,∀[Fact q.Prime],q≠2→q∉S→¬q∣Geometry.bad m) (hC':Braid.OddDeck.table_floor sm hS ≤ C₂)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ)
    (hm:m≠0) (hl:m≠1) (hC:discount m hm hl hS ≤ C)
    {β:GI→Address n (ReciprocalSums.RayClassGroups.height r)} {α:Address n (ReciprocalSums.RayClassGroups.height r)→AdjoinRoot p}
    {a:Address n (ReciprocalSums.RayClassGroups.height r)→V}
    (hb:Braid.Motion (cutGroup χ) β) (heq:β=Braid.roll θ r ψ u n)
    (M:Dial J V) (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e a)
    (ht:∀j,T (a j)=α j) (hα:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e α)
    (hph:∀g∈cutGroup χ,α (β g)=ReciprocalSums.DescentCohomology.Radial.phase p s v (A.pull g))
    (hx:Strict (m:cutField χ) s v (outside ρ r S) F₂ p e Z)
    (hxZ:Z=(2:ℕ)^B • (Z₁-Z₀))

    (hc:∀c,∀p':ℕ,∀[Fact p'.Prime], p'≠2→∀z:GI,
        Braid.cleared (cutGroup χ) β E (Braid.strand A i m α Z₀ c) 0 p' z)
    (hf:∀c,∀p':ℕ,∀[Fact p'.Prime], p'≠2→∀z:GI,
        Braid.cleared (cutGroup χ) β E (Braid.strand A i m α Z₁ c) 0 p' z)
    (hy:Thread (cutGroup χ) a β e Y)
    {P D:Address n (ReciprocalSums.RayClassGroups.height r)→Geom m}
    {Z':GI→Address n (ReciprocalSums.RayClassGroups.height r)→Geom m}
    (hz:Braid.TwistedDescent χ (-β) e P D Z')
    (hyz:Braid.OddDeck.Represents χ (-β) e C₂ Z' Y)
    (ℓ:ℕ) (old:Finset ℕ)
    (hfix:∀q:ℕ,∀[Fact q.Prime],q≠2→q≠r→q≠ℓ→q∉old→Braid.OddDeck.Fixed χ q P)
    {γ:GI} (hγ:γ∉cutGroup χ) (x:V) :
    ∀q:ℕ,∀[Fact q.Prime],q≠2→q≠ℓ→q∉insert r old→∀z:GI,
      Split (Braid.subPlace (cutGroup χ) q z) (2^e)
        (localValue (vertex q) z (cup M hm hl e a β
          ((2:ℕ)^C • reduceRow T (weft A i m Z)) (shiftBy x (against γ Y)))):=by
  intro q hq hqo hqℓ hqold z
  have hqr:q≠r:=fun e=>hqold (mem_insert.mpr (Or.inl e))
  have hnr:¬q∣r:=mt (Nat.prime_dvd_prime_iff_eq hq.out hr.out).mp hqr
  have hanti:Braid.Reflects χ β:=heq.symm ▸ Braid.roll_reflects hθ hψ u n
  have hback:Braid.Reflects χ (-β):=by
    intro y hn g hg
    simp only [Pi.neg_apply,hanti y hn g hg]
  obtain ⟨hZ,hF,hR⟩:=Braid.ReturnRow.return_at hback hγ hz (hfix q hqo hqr hqℓ (fun h=>hqold (mem_insert.mpr (Or.inr h)))) hyz x
  exact at_ordinary A T u hθ hψ sm base hS hB hC' he hρ hm hl hC hb heq M ha ht hα
    hph hx hxZ z (fun c=>hc c q hqo z) (fun c=>hf c q hqo z)
    ((hy.negative_at hanti hγ).translated x) hZ hF hR hqo hnr

end ReciprocalSums.DescentCohomology.Weave
end
