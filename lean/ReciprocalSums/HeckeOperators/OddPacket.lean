import ReciprocalSums.HeckeOperators.OddQuiet
import ReciprocalSums.LocalConditions.Gather
import ReciprocalSums.Modularity.ReflectC
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
namespace ReciprocalSums.DescentCohomology.Braid.OddDeck
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Horizontal Finset
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.WeilPairing.Descent MulAction
open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.TateModule
open scoped Classical Topology Pointwise ReciprocalSums.EllipticCurves.Center.System
variable {χ:Quad ℚ} {m ε:ℚ} {e K:ℕ} {S:Finset ℕ}
    {U:Axes (Geom m)} {τ:GI}

local notation "O" => ℤ_[2]
variable {V J:Type} [Fintype J] [CommRing V] [Algebra O V]
    {X Y:GI→V→+Geom m} {C:ℕ}

/-- The two inputs are genuine positively oriented global rows. Opposite
orientation and every clock shift are made here, not assumed. -/
theorem prepaid_at {r ℓ N : ℕ} [hr:Fact r.Prime] [Fact ℓ.Prime] (old:Finset ℕ) {n : ℕ} {θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic}
    {t : cutGroup χ} {ψ : cutGroup χ →* Digit (ReciprocalSums.RayClassGroups.height r)} (u : Oˣ)
    (hθ : Visible (cutGroup χ) S θ) (hψ : Signed r t ψ)
    {a:Address n (ReciprocalSums.RayClassGroups.height r)→V} {b:GI→Address n (ReciprocalSums.RayClassGroups.height r)}
    {P Q:Address n (ReciprocalSums.RayClassGroups.height r)→Geom m} {Z:GI→Address n (ReciprocalSums.RayClassGroups.height r)→Geom m}
    (M:Dial J V) (ha:Wave e a)
    (sm:Sample K ε m) (hS:∀p∈S,p.Prime ∧ ¬p∣2)
    (hC:OddDeck.table_floor sm hS ≤ C) (d:Base m U χ τ) (hb:Motion (cutGroup χ) b)
    (heb:b=roll θ r ψ u n) (hgood:∀q:ℕ,∀[Fact q.Prime],q≠2→q∉S→¬q∣bad m)
    (hx:Weave.Thread (cutGroup χ) a b e X)
    (hy:Weave.Thread (cutGroup χ) a b e Y)
    (hX:TwistedDescent χ (-b) e P Q Z) (hf:∀q:ℕ,∀[Fact q.Prime],q≠2→q≠r→q∉old→Fixed χ q P) (hXZ:Represents χ (-b) e C Z X)
    {P' Q':Address n (ReciprocalSums.RayClassGroups.height r)→Geom m} {Z':GI→Address n (ReciprocalSums.RayClassGroups.height r)→Geom m}
    (hY:TwistedDescent χ (-b) e P' Q' Z') (hf':∀q:ℕ,∀[Fact q.Prime],q≠2→q≠r→q≠ℓ→q∉old→Fixed χ q P') (hYZ:Represents χ (-b) e C Z' Y)
    (hm:m≠0) (hl:m≠1)
    (hχ:Cuts (-(N:ℚ)) χ) (hanti:Reflects χ b)
    {γ:GI} (hγ:γ∉cutGroup χ) (v:V)
    (hℓ:¬ℓ∣2) (hu:¬ℓ∣N) (hq:¬ℓ∣bad m)
    (hlr:ℓ≠r) (hol:ℓ∉old)
    (hc:∀g,AtInertia ℓ g→b g=0)
    (ht:∀g,AtInertia ℓ g→∀w:Geom m,(2:ℕ)^e • w=0→act m g w=w)
    (F:Ideal ZI) [F.IsPrime] [CharP (ZI ⧸ F) ℓ]
    {c d':ℕ} {x y:GI}
    (h₁:Split ⊤ (2^e) (localValue dyad x (Weave.cup M hm hl e a b (c • X)
      (Weave.shiftBy v (Weave.against γ Y)))))
    (h₂:Split ⊤ (2^e) (localValue dyad y (Weave.cup M hm hl e a b (d' • X)
      (Weave.shiftBy v (Weave.against γ Y))))) :
    Weave.Prepaid M hm hl χ a b ℓ e c d' x y (insert r old) {g|InQ F g}
      (Weave.shiftBy v (Weave.against γ Y)) X := by
  have ho:ℓ≠2:=fun h=>hℓ (dvd_of_eq h)
  have hrs:Reflects χ (-b):=by
    intro g hg w hw
    rw [Pi.neg_apply,hanti g hg w hw,Pi.neg_apply]
  refine ⟨hx,hXZ.at_new sm d hχ hℓ hu hq hb hX (hf ℓ ho hlr hol) hc ht F,h₁,h₂,?_⟩
  have hy' := (Weave.Thread.negative_at hanti hγ hy).translated v
  have hY' := ReturnRow.descend hY hrs hγ
  have hYZ' := ReturnRow.reverse hrs hγ hYZ v
  refine away old u hθ hψ M ha sm hS hC d hb heb hgood hx hy' hX
    (fun q i h h₀ _ h'=>hf q h h₀ h') hXZ hY' ?_ hYZ' hm hl
  intro q inst h h₀ hq' h'
  exact ReturnRow.odd_fix γ (hf' q h h₀ hq' h')


section Scale
open Weave
variable {I:Type} [AddCommGroup I] {ℓ D C' D' P P':ℕ}
    {a:I→V} {b:GI→I} {x y:GI} {old:Finset ℕ} {quiet:Set GI}
    (M:Dial J V) (hm:m≠0) (hl:m≠1)

theorem prepaid_scale
    (ht:∀g,twistedRes dyad y g∈cutGroup χ)
    (hy:Weave.Thread (cutGroup χ) a (-b) e Y)
    (h:Prepaid M hm hl χ a b ℓ e C D x y old quiet Y X)
    (B L R:ℕ) :
    Prepaid M hm hl χ a b ℓ e (L*C) (R*D) x y old quiet Y (B • X) := by
  refine ⟨h.live.multiplied B,fun g hg v=>?_,?_,?_,?_⟩
  · rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,h.unram g hg,smul_zero]
  · rw [mul_smul,smul_comm C B,←mul_smul]
    exact mul_split M hm hl (h.live.multiplied C) hy
      (fun g _=>both χ y ht x g) h.left (L*B)
  · rw [mul_smul,smul_comm D B,←mul_smul]
    exact mul_split M hm hl (h.live.multiplied D) hy
      (fun g _=>ht g) h.right (R*B)
  · intro q hq hn hs ho z
    exact mul_split M hm hl h.live hy (fun _ hg=>hg) (h.away q hn hs ho z) B

/-- Combine the old strict rows with the CM translates. The total price
does not scale with the number of generators in either source. -/
theorem prepaid_union
    (ht:∀g,twistedRes dyad y g∈cutGroup χ)
    (hy:Weave.Thread (cutGroup χ) a (-b) e Y)
    {S T:Set (cutGroup χ→V→+Geom m)}
    (hs:∀z∈S,∃X:GI→V→+Geom m,(∀g:cutGroup χ,X g.val=P • z g) ∧
      Prepaid M hm hl χ a b ℓ e C D x y old quiet Y X)
    (hc:∀z∈T,∃X:GI→V→+Geom m,(∀g:cutGroup χ,X g.val=P' • z g) ∧
      Prepaid M hm hl χ a b ℓ e C' D' x y old quiet Y X) :
    ∀z∈S∪T,∃X:GI→V→+Geom m,(∀g:cutGroup χ,X g.val=(P*P') • z g) ∧
      Prepaid M hm hl χ a b ℓ e (C*C') (D*D') x y old quiet Y X:=by
  rintro z (hz|hz)
  · obtain ⟨X,hX,h⟩:=hs z hz
    refine ⟨P' • X,fun g=>?_,?_⟩
    · rw [Pi.smul_apply,hX,mul_comm P P',mul_smul]
    · rw [mul_comm C C',mul_comm D D']
      exact prepaid_scale M hm hl ht hy h P' C' D'
  · obtain ⟨X,hX,h⟩:=hc z hz
    refine ⟨P • X,fun g=>?_,prepaid_scale M hm hl ht hy h P C D⟩
    rw [Pi.smul_apply,hX,mul_smul]

end Scale

end ReciprocalSums.DescentCohomology.Braid.OddDeck
end
