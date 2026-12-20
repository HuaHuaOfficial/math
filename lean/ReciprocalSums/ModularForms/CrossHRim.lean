import ReciprocalSums.GaloisActions.CrossGStrand
import ReciprocalSums.GaloisActions.CrossGInvoice
import ReciprocalSums.ModularForms.CrossHRation
import ReciprocalSums.PrincipalSeries.Bill

/-! Locally unramified pairs cost nothing away from the starting list and the moving prime. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.CrossPrime.Triad
namespace Braid
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.Frobenius (GI AA AbsoluteFrob ZI)
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Wave Hand Dial point neutral)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary Filter
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.Radial (phase pin_count)
open ReciprocalSums.DescentCohomology.Braid (Motion roll roll_motion roll_actual roll_quiet)
open ReciprocalSums.CrossPrime.Triad.Radial
open ReciprocalSums.CrossPrime.Triad.Duo
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]
local notation "O" => ℤ_[2]
section Strand
variable {χ:Quad ℚ} {α β d:ℚ} {I:Type} [AddCommGroup I] [Fintype I] {e n:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {k:ℕ} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {X:Tape (α:cutField χ) (β:cutField χ) (Q.raised k)} {a:I→(Q.space k)} {b:Γ ℚ→I}
    {P D:I→Geom α β} {u t:G₂→I}
    {J:Type} [Fintype J] (M:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial J ((Q.space k)))

theorem strand_smul (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (α β:ℚ) (a:I→(Q.space k)) (c:(Q.space k)) (l:ℕ) (X:Tape (α:cutField χ) (β:cutField χ) (Q.raised k)):
    strand A i α β a (l • X) c=l • strand A i α β a X c:=by
  funext g j
  simp only [strand,Pi.smul_apply,AddMonoidHom.nsmul_apply,map_nsmul]

theorem strand_sub (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (α β:ℚ) (a:I→(Q.space k)) (c:(Q.space k)) (X Z:Tape (α:cutField χ) (β:cutField χ) (Q.raised k)):
    strand A i α β a (X-Z) c=strand A i α β a X c-strand A i α β a Z c:=by
  funext g j
  simp only [strand,Pi.sub_apply,AddMonoidHom.sub_apply,map_sub]


end Strand

section Both
variable {α β:ℚ} {e C:ℕ}

theorem Invoice.discard {I:Type} [AddCommGroup I] {H:Subgroup (Γ ℚ)}
    {q:ℕ} [Fact q.Prime] {d:GI} {X Y:GI→I→Geom α β} {b:GI→I}
    (h:Invoice H b e C X Y q d):
    cleared H b e ((2:ℕ)^C • X) 0 q d:=by
  obtain ⟨i,j,hij,h⟩:=h.allocate
  rw [hij,add_comm,pow_add,mul_smul]
  have hv:=h.more ((2:ℕ)^j)
  unfold cleared at hv ⊢
  rcases hv with hh|⟨Q,hQ,hP,hs,hx,_⟩
  · exact Or.inl hh
  refine Or.inr ⟨Q,hQ,hP,hs,hx,paid.of_zero ?_⟩
  intro g _ _
  funext u
  change Triad.place α β (vertex q) d 0=0
  exact map_zero _

theorem Invoice.both_fixed {I:Type} [AddCommGroup I] {H:Subgroup (Γ ℚ)}
    {q:ℕ} [Fact q.Prime] {d:GI} {X Y:GI→I→Geom α β} {b:GI→I}
    (h:Invoice H b e C X Y q d):
    cleared H b e ((2:ℕ)^C • X) ((2:ℕ)^C • Y) q d:=by
  obtain ⟨i,j,hij,h⟩:=h.allocate
  have hh:=h.more ((2:ℕ)^j)
  have he:(2:ℕ)^j • ((2:ℕ)^i • X)=(2:ℕ)^C • X:=by
    rw [←mul_smul,←pow_add,add_comm j i,←hij]
  rw [he] at hh
  unfold cleared at hh ⊢
  rcases hh with hu|⟨Q,hQ,hP,hs,hx,hy⟩
  · exact Or.inl hu
  refine Or.inr ⟨Q,hQ,hP,hs,hx,?_⟩
  rw [hij,pow_add,mul_smul,restrict_times]
  exact hy.times _

end Both

section Rim

variable {χ:Quad ℚ} {α β d:ℚ} {h e n k C C₀:ℕ} {S:Finset ℕ} {r l:ℕ} {ε:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {a:Address n h→Q.space k} {b:Γ ℚ→Address n h}
    {P D:Address n h→Geom α β} {u t:G₂→Address n h}
    (M:Dial (Q.Index k) (Q.space k))
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:Unram.L}
    {Z:Points (α:C₂) (β:C₂)→+C₂} {z:Q.space k}

theorem rim_invoice {X:Tape (α:cutField χ) (β:cutField χ) (Q.raised k)}
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ) (hbb:χ b₀=χ a₀)
    (hp':r.Prime) (sm:RadicalFrame α β) (hB:divisors (Geometry.bad α β) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hv:Wave e a) (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (hz:∀g∈cutGroup χ,A.pull g∈outside ρ r S→b g=0)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+b g))
    (hx:Strict (α:cutField χ) (β:cutField χ) s v (outside ρ r S) F₂ (Q.raised k) e X)
    (c:Q.space k) (q:ℕ) [hq:Fact q.Prime] (ho:q≠2) (d':Γ ℚ)
    (hloc:q∈S ∨ q=r→Invoice (cutGroup χ) b e C (strand A i α β a X c)
      (shiftedPair α β b (orient α β a₀ b₀ D)) q d'):
    Invoice (cutGroup χ) b e C (strand A i α β a X c)
      (shiftedPair α β b (orient α β a₀ b₀ D)) q d':=by
  by_cases h:q∈S ∨ q=r
  · exact hloc h
  have hr:¬q∣r:=mt (Nat.prime_dvd_prime_iff_eq hq.out hp').mp (fun heq=>h (Or.inr heq))
  have hy:=oriented_thread hb hbb hD hp
  exact free_invoice hρ hS ho (fun hq=>h (Or.inl hq)) hr (strand_thread A he hv hx hw c)
    hy (strand_quiet A hx i a c) (opposite_quiet A sm hB _ hy hz) C d'


end Rim

end Braid
end ReciprocalSums.CrossPrime.Triad

end
