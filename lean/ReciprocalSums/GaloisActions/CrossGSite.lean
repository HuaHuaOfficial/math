import ReciprocalSums.PrimeSelection.CrossPPlace
import ReciprocalSums.ModularForms.CrossHOverflow
import ReciprocalSums.LevelStructures.CrossKDTangent

/-! The restriction at two uses the same two roots, not a ratio curve. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ resGal over_act)
open Artin (act)
open WeierstrassCurve
open scoped Classical Topology
local notation "k₂" => ℚ_[2]

namespace Bank
theorem convert_act {K : Type} [Field K] {α β:ℚ} (F:K→+*k₂) (σ:Γ k₂)
    (P:Geom (α:K) (β:K)) :
    convertAt α β F (act (α:K) (β:K) (resGal F σ) P)=
      act (α:k₂) (β:k₂) σ (convertAt α β F P) := by
  cases P with
  | zero => rfl
  | some x y hp =>
    simp only [convertAt_apply]
    unfold act
    erw [G5.CTSk.act_some,G5.CTSk.onPoints_some,G5.CTSk.onPoints_some,
      G5.CTSk.act_some,Affine.Point.some.injEq]
    exact ⟨over_act F σ x,over_act F σ y⟩
end Bank

namespace Radial
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Pass ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.Radial (phase)
open Bank (convertAt convert_act)
open OddBound (Vect)
open Duo (rotor Tangent)
open ReciprocalSums.EllipticCurves.Tower (Loc)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Wave Hand)
open Filter
local notation "O" => ℤ_[2]
variable {K:Type} [Field K] [CharZero K] {n e:ℕ} {p:Polynomial (Store n)}
    {α β:ℚ} {s v:Γ K→ℕ} {B:Set (Γ K)} {F:K→+*k₂} {X:Tape (α:K) (β:K) p}
    {I:Type} [AddCommGroup I] {a:I→AdjoinRoot p} {w:Γ k₂→I}

namespace Strict
variable (h:Strict (α:K) (β:K) s v B F p e X) (F':K→+*k₂)

def atSite (g:Γ k₂):Tangent (AdjoinRoot p) (α:k₂) (β:k₂) e :=
  AddMonoidHom.mk' (fun x:AdjoinRoot p=> (⟨convertAt α β F' (X (resGal F' g) x),by
    change (2:ℕ)^e • convertAt α β F' _=0
    rw [←map_nsmul,h.capped,map_zero]⟩:Vect (α:k₂) (β:k₂) e))
    (fun x y=>Subtype.ext (by
      change convertAt α β F' (X _ (x+y))=convertAt α β F' _+convertAt α β F' _
      rw [map_add,map_add]))

theorem atSite_apply (g:Γ k₂) (x:AdjoinRoot p):
    (h.atSite F' g x).val=convertAt α β F' (X (resGal F' g) x):=rfl

theorem atSite_strict : h.atSite F=0:=by
  funext g
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change (h.atSite F g x).val=0
  rw [h.atSite_apply,h.strict,AddMonoidHom.zero_apply,map_zero]

theorem atSite_near {J:Type} [Fintype J] (b:Module.Basis J O (AdjoinRoot p)):
    Loc (h.atSite F'):=by
  intro g
  have hn (j:J):∀ᶠ f in 𝓝 g, X (resGal F' f) (b j)=X (resGal F' g) (b j):=
    (h.continuousAt (b j)).pre (resGal F').continuous g
  filter_upwards [eventually_all.mpr hn] with f hf
  apply Duo.unique b
  intro j
  apply Subtype.ext
  rw [h.atSite_apply,h.atSite_apply,hf]

theorem atSite_one {J:Type} [Fintype J] (b:Module.Basis J O (AdjoinRoot p))
    (hα:(α:k₂)≠0) (hm:(β:k₂)≠0) (hl:(α:k₂)≠(β:k₂)) (ha:Wave e a) (hw:Hand w)
    (he:∀g,a (w g)=phase p s v (resGal F' g)):
    ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (rotor hα hm hl ha hw) (h.atSite F'):=by
  refine ⟨h.atSite_near F' b,fun g f=>?_⟩
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change (h.atSite F' (g*f) x).val=(h.atSite F' g x).val+
    act (α:k₂) (β:k₂) g (h.atSite F' f (a (w g)*x)).val
  rw [h.atSite_apply,h.atSite_apply,h.atSite_apply,map_mul,h.rule,map_add,convert_act,he]

end Strict
end Radial
end ReciprocalSums.CrossPrime.Triad
end
