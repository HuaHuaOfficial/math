import ReciprocalSums.ModularForms.CrossHRim
import ReciprocalSums.ModularForms.CrossHOrdinary

/-! The local cup evaluated by the true shifted board is the full line product. -/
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

open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (neutral_iff)
open ReciprocalSums.WeilPairing.Descent (Split)
open ReciprocalSums.DescentCohomology.Braid (return_inside)
open Finset
section Expand
variable {I:Type} [AddCommGroup I] [Fintype I] {e:ℕ}
variable {V:Type} [CommRing V] [Algebra ℤ_[2] V] {J:Type} [Fintype J]
    (M:Dial J V) {α β:k₂} (hα:α≠0) (hm:β≠0) (hl:α≠β)
    {a:I→V} {s t:G₂→I}

theorem expanding (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (X:G₂→Tangent V α β e) (c:V) (D:Triad.Duo.Board α β t e) :
    (fun g h=>(((Triad.Duo.Dial.pair M) hα hm hl ha hs ht ho).cup X ((Triad.Duo.Dial.source M) a c D) g h).toMul)=
      braid hα hm hl s e (fun g j=>(X g (c*a j)).val) (shifted α β t D.val):=by
  funext g h
  change ((Triad.Duo.Dial.chord M) hα hm hl e (X g) (spin a t α β e g ((Triad.Duo.Dial.source M) a c D h))).toMul=_
  rw [(Triad.Duo.Dial.spin_source M) ha,map_sum,toMul_sum,braid]
  refine Finset.prod_congr rfl fun j _=>?_
  rw [(Triad.Duo.Dial.right_atom M) hα hm hl]
  have hh:j-t g=j+s g:=by rw [sub_eq_add_neg,eq_neg_of_add_eq_zero_left (ho g)]
  rw [hh]
  rfl

theorem local_receipt (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (X:G₂→Tangent V α β e) (c:V) (D:Triad.Duo.Board α β t e)
    (h:Split ⊤ (2^e) (braid hα hm hl s e (fun g j=>(X g (c*a j)).val) (shifted α β t D.val))):
    neutral e (((Triad.Duo.Dial.pair M) hα hm hl ha hs ht ho).cup X ((Triad.Duo.Dial.source M) a c D)):=by
  rw [neutral_iff,expanding M hα hm hl ha hs ht ho]
  exact h

end Expand

section Board
variable {n k e r:ℕ} {p:ArithmeticFiber n} {Q:Lens p} {α β:ℚ}
    {χ:Quad ℚ} {S:Finset ℕ} {u:Oˣ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k₂} {a₀ b₀:GI}
theorem actual_board {I:Type} [AddCommGroup I] {b:Γ ℚ→I} {t:Γ k₂→I}
    {P D:I→Geom α β} (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (ha:Aligned i F a₀) (hs:χ b₀=χ a₀)
    (hb:Motion (cutGroup χ) b) (hd:∀j,(2:ℕ)^e • D j=P j)
    (hp:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+b g))
    (ho:∀g,b (twistedRes dyad a₀⁻¹ g)+t g=0):
    (fun j=>branchAt α β b₀ (D (-j)))∈Triad.Duo.Board (α:k₂) (β:k₂) t e:=by
  have h:=(oriented_thread hb hs hd hp).at_place dyad a₀⁻¹
  rw [pair_place a₀ b₀ D ho] at h
  exact fun g j=>h.apt g (return_inside he ha g) j
end Board

end Braid
end ReciprocalSums.CrossPrime.Triad

end
