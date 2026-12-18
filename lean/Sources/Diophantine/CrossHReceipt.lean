import DotsCrossHRim
import DotsCrossHOrdinary

/-! The local cup evaluated by the true shifted board is the full line product. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DotsLift.CrossPrime.Triad
namespace Braid
open AstraSelmer (Γ Ω ι Quad Cuts resGal)
open G5.AstraFrob (GI AA AbsoluteFrob ZI)
open DotsCurve.Center (cutGroup cutField)
open DotsCurve.Tower DotsCurve.Tower.Binary
open DotsCurve.Tower.Binary.Port (Aligned)
open DotsCurve.Tower.Binary.Duo (Wave Hand Dial point neutral)
open DotsCT.Pass DotsCT.Movement DotsCT.LocalTwo DotsCurve.Horizontal
open DotsCT.LocalTwo.Unram DotsCT.LocalTwo.Unram.Generator
open AstraRay AstraResidual AstraTame G5.AstraPrimary Filter
open DotsCT.Pass.Lens (Address)
open DotsCT.Tame DotsCT.First G5.AstraOnePlace
open DotsCT.Radial (phase pin_count)
open DotsCT.Braid (Motion roll roll_motion roll_actual roll_quiet)
open DotsLift.CrossPrime.Triad.Radial
open DotsLift.CrossPrime.Triad.Duo
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]
local notation "O" => ℤ_[2]

open DotsCurve.Tower.Binary.Duo (neutral_iff)
open DotsWeil.Descent (Split)
open DotsCT.Braid (return_inside)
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
    {P D:I→Geom α β} (he:AstraRay.Intertwines i ρ) (ha:Aligned i F a₀) (hs:χ b₀=χ a₀)
    (hb:Motion (cutGroup χ) b) (hd:∀j,(2:ℕ)^e • D j=P j)
    (hp:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+b g))
    (ho:∀g,b (twistedRes dyad a₀⁻¹ g)+t g=0):
    (fun j=>branchAt α β b₀ (D (-j)))∈Triad.Duo.Board (α:k₂) (β:k₂) t e:=by
  have h:=(oriented_thread hb hs hd hp).at_place dyad a₀⁻¹
  rw [pair_place a₀ b₀ D ho] at h
  exact fun g j=>h.apt g (return_inside he ha g) j
end Board

end Braid
end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.Braid.expanding
#print axioms DotsLift.CrossPrime.Triad.Braid.local_receipt
#print axioms DotsLift.CrossPrime.Triad.Braid.actual_board
end
