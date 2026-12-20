import ReciprocalSums.DescentConditions.CrossDBorder
import ReciprocalSums.DescentConditions.CrossDLevy
import ReciprocalSums.DescentConditions.CrossDReader

/-! The fixed and moving bounds on the original three-root equation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.Selmer (Γ Ω Quad Cuts)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.WeilPairing.FixedOdd (Hand Wave Branch Chosen branch old_vertex moving_vertex)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo
open Radial (Strict Tape)
open OddBound (Vect)
open Triad.FixedOdd
open Artin (act)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open ReciprocalSums.DescentCohomology.Braid (subPlace Motion roll roll_value height_congr roll_first roll_second)
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Pass.Lens Finset
open scoped Classical Topology Pointwise
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

open ReciprocalSums.DescentCohomology.Braid (old_roll_zero)
variable {χ:Quad ℚ} {α β:ℚ} {e n k r K N:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {p:ArithmeticFiber n} (Q:Lens p)
    {S:Finset ℕ} {d:GI} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {t:cutGroup χ}
    {ψ:cutGroup χ→*Digit (height r)} {q:ℕ} [Fact q.Prime]

theorem border (x:S→GI) (hd:χ d≠1) (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (sm:RadicalFrame α β)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hn:3≤n) (hk:0<k) (hp:Prime p) (φ:PowerSeries (Store n)→+*Q.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (Q.raised k) g)
    (h0:∀f,φ f=0 ↔ (Q.test:PowerSeries (Store n))^k∣f)
    (P:S→Bool→PowerSeries (Store n))
    (hP:∀j t,algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (P j t)≠0)
    (hχ:Cuts (-(N:ℚ)) χ) (hθ:Visible (cutGroup χ) S θ)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (u:Oˣ) :
    ∃C₀ C₁:ℕ,∀e:ℕ,∃w:ℕ,∀{r:ℕ},∀[hr:Fact r.Prime],w≤height r→¬r∣2→¬r∣N→
    (∀q∈S,¬q∣r)→
    ∀{ψ:cutGroup χ→*Digit (height r)} {g t:cutGroup χ},
      AbsoluteFrob r g.val → shave 3 (θ g)=Multiplicative.ofAdd 4 →
      AtInertia r t.val → Signed r t ψ →
    let b:=roll θ r ψ u n
    let a:=Q.unbeam u k (height r)
    Motion (cutGroup χ) b→Wave e a→
    (∀j:S,∀[Fact j.val.Prime],inSync d (x j) e j.val α β a b (φ ∘ P j))→
    ∀{s v:Γ (cutField χ)→ℕ},(∀g∈cutGroup χ,a (b g)=ReciprocalSums.DescentCohomology.Radial.phase (Q.raised k) s v (A.pull g))→
    ∀{B:Set (Γ (cutField χ))} {F:cutField χ→+*k₂} {D:Address n (height r)→Geom α β},
      Thread (cutGroup χ) b e (shiftedPair α β b D)→
    ∀{ι:Type} [Finite ι] {X:ι→Tape (α:cutField χ) (β:cutField χ) (Q.raised k)},
      (∀l,Strict (α:cutField χ) (β:cutField χ) s v B F (Q.raised k) e (X l))→
      ∃key:ι→Fin (2^(e*(2^n*(Q.test.natDegree*levy p P))+C₁)),
      ∀l l',key l=key l'→∀c:Q.space k,∀q:ℕ,∀[Fact q.Prime],q≠2→∀z:GI,
      q∈S ∨ q=r→Invoice (cutGroup χ) b e C₀
        (strand A i α β a (X l-X l') c) (shiftedPair α β b D) q z:=by

  exact border_of_readable A Q x hd he sm (fun _ _ h => all_reader sm h)
    hS hn hk hp φ hφ h0 P hP hχ hθ hα hm hl u

end ReciprocalSums.CrossPrime.Triad.Braid
end
