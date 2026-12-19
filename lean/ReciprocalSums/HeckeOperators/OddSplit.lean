import ReciprocalSums.HeckeOperators.OddTwin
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
variable {χ:Quad ℚ} {m ε:ℚ} {e K:ℕ} {S:Finset ℕ} {q:ℕ} [Fact q.Prime]
    {U:Axes (Geom m)} {τ:GI}

local notation "O" => ℤ_[2]
variable {V J:Type} [Fintype J] [CommRing V] [Algebra O V]
    {X Y:GI→V→+Geom m} {C:ℕ}

theorem ordinary_split {r : ℕ} {n : ℕ} {θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic}
    {t : cutGroup χ} {ψ : cutGroup χ →* Digit (ReciprocalSums.RayClassGroups.height r)} (u : Oˣ)
    (hθ : Visible (cutGroup χ) S θ) (hψ : Signed r t ψ)
    {a:Address n (ReciprocalSums.RayClassGroups.height r)→V} {b:GI→Address n (ReciprocalSums.RayClassGroups.height r)}
    {P Q:Address n (ReciprocalSums.RayClassGroups.height r)→Geom m} {Z:GI→Address n (ReciprocalSums.RayClassGroups.height r)→Geom m}
    (M:Dial J V) (ha:Wave e a)
    (sm:Sample K ε m) (hS:∀p∈S,p.Prime ∧ ¬p∣2)
    (hC:OddDeck.table_floor sm hS ≤ C) (d:Base m U χ τ) (hb:Motion (cutGroup χ) b)
    (heb:b=roll θ r ψ u n) (ho:q≠2) (hn:¬q∣r) (hgood:q∉S→¬q∣bad m) (z:GI)
    (hx:Weave.Thread (cutGroup χ) a b e X)
    (hy:Weave.Thread (cutGroup χ) a (-b) e Y)
    (hX:TwistedDescent χ b e P Q Z) (hf:Fixed χ q P) (hXZ:Represents χ b e C Z X)
    {P' Q':Address n (ReciprocalSums.RayClassGroups.height r)→Geom m} {Z':GI→Address n (ReciprocalSums.RayClassGroups.height r)→Geom m}
    (hY:TwistedDescent χ b e P' Q' Z') (hf':Fixed χ q P') (hYZ:Represents χ b e C Z' Y)
    (hm:m≠0) (hl:m≠1) :
    Split (subPlace (cutGroup χ) q z) (2^e)
      (localValue (vertex q) z (Weave.cup M hm hl e a b X Y)) := by
  have h2:¬q∣2:=mt (Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).mp ho
  subst b
  let b:=roll θ r ψ u n
  have hv : q∈S→∀g,atVertex q z g∈cutGroup χ :=
    fun h=>ReciprocalSums.WeilPairing.FixedOdd.old_vertex (Center.cut_open χ) hθ h z
  apply Weave.cleared.total M hm hl ha hb hx hy (Center.cut_open χ) ho z
  obtain ⟨F,hF,hq,j,H⟩:=ReciprocalSums.WeilPairing.FixedOdd.branch (r:=q) z
  let L:Set (Γ ℚ_[q]):={g|InQ F (atVertex q z g)}
  have hz (g:Γ ℚ_[q]) (hg:g∈subPlace (cutGroup χ) q z) (hL:g∈L) :
      b (atVertex q z g)=0:=cold_table hθ hψ h2 hn z F u n g hg hL
  have hz' (g:Γ ℚ_[q]) (hg:g∈subPlace (cutGroup χ) q z) (hL:g∈L) :
      (-b) (atVertex q z g)=0:= by rw [Pi.neg_apply,hz _ hg hL,neg_zero]
  have H₁:=at_branch sm hS hC d hb h2 hgood z F H hv hz hX hf
  have H₂:=at_branch sm hS hC d hb h2 hgood z F H hv hz hY hf'
  exact Or.inr ⟨F,hF,hq,H.stable,on_sheet M ha hx z L hz hz H₁ hXZ,
    on_sheet M ha hy z L hz hz' H₂ hYZ⟩

end ReciprocalSums.DescentCohomology.Braid.OddDeck
end
