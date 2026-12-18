import DotsCrossDFrame
import DotsCrossMBranch
import DotsCrossHTag

/-! The local Legendre coordinates respect the chosen place and the entire
dyadic decomposition group. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace DotsLift.CrossPrime.Triad
open AstraSelmer (ι Γ Ω)
open DotsCurve.Center.Receiver
open DotsCT.LocalTwo DotsCT.LocalTwo.Unram
open WeierstrassCurve
open scoped Classical
local notation "C" => ℂ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "j₂" => (algebraMap ℚ_[2] ℂ_[2])
variable {α β:ℚ}

open G5.AstraFrob (AA)
namespace Disk

private theorem same_some {F:Type} [Field F] {a b x y x' y':F}
    {h:(E a b).Nonsingular x y} {h':(E a b).Nonsingular x' y'}
    (he:x=x' ∧ y=y') :
    (.some x y h : Points a b)=.some x' y' h' := by
  rw [Affine.Point.some.injEq]
  exact he

def eye (α β:ℚ) : Geom (α:k) (β:k) →+ Points (α:C) (β:C) :=
  G5.CTSk.pointHom evaluate2 (model_map evaluate2
    (show evaluate2 (ι k (α:k))=(α:C) by simp [AstraSelmer.ι])
    (show evaluate2 (ι k (β:k))=(β:C) by simp [AstraSelmer.ι]))

theorem eye_branch (a:Γ ℚ) (P:Geom α β) :
    eye α β (branchAt α β a P)=actualPlace (emb a) α β P := by
  cases P <;> rfl

variable (d:Key α)
theorem eye_turn (P:AstraSelmer.Geom ((β/α:ℚ):k)) :
    eye α β (overA d β P) = overC d β (local_view (β/α) P) := by
  cases P with
  | zero => rfl
  | some x y hp =>
    have he : evaluate2 (ι k (root α:k)) = CM.Tate.incl (root α) :=
      (IsScalarTower.algebraMap_apply k (Ω k) C (root α:k)).symm
    refine same_some ?_
    change evaluate2 ((ι k (root α:k))^2*x)=(CM.Tate.incl (root α))^2*evaluate2 x ∧
      evaluate2 ((ι k (root α:k))^3*y)=(CM.Tate.incl (root α))^3*evaluate2 y
    simp [he]

theorem act_turn (g:Γ k) (P:AstraSelmer.Geom ((β/α:ℚ):k)) :
    G5.CTSk.act (stable (α:k) (β:k)) g (overA d β P)=
      overA d β (AstraSelmer.act ((β/α:ℚ):k) g P) := by
  cases P with
  | zero => rfl
  | some x y hp =>
    refine same_some ?_
    change g ((ι k (root α:k))^2*x)=(ι k (root α:k))^2*g x ∧
      g ((ι k (root α:k))^3*y)=(ι k (root α:k))^3*g y
    have he:g (ι k (root α:k))=ι k (root α:k) := g.commutes _
    simp [he]

theorem turn_base (P:DotsCurve.Points ((β/α:ℚ):k)) :
    base (overK d β P)=overA d β (AstraSelmer.base _ P) := by
  cases P with
  | zero => rfl
  | some x y hp =>
    refine same_some ?_
    change ι k ((root α:k)^2*x)=(ι k (root α:k))^2*ι k x ∧
      ι k ((root α:k)^3*y)=(ι k (root α:k))^3*ι k y
    simp

def back (β:ℚ) (d:Key α) (a:Γ ℚ) :
    Geom α β →+ AstraSelmer.Geom ((β/α:ℚ):k) :=
  (overA d β).symm.toAddMonoidHom.comp (branchAt α β a)

theorem back_act (a:Γ ℚ) (g:Γ k) (P:Geom α β) :
    AstraSelmer.act ((β/α:ℚ):k) g (back β d a P) =
      back β d a (G5.CTSk.act (stable α β) (send a g) P) := by
  apply (overA d β).injective
  rw [←act_turn]
  simp only [back,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply]
  exact (branch_action α β a g P).symm

theorem back_view (a:Γ ℚ) (P:Geom α β) :
    overC d β (local_view (β/α) (back β d a P)) = actualPlace (emb a) α β P := by
  rw [←eye_turn]
  simp only [back,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply,eye_branch]

end Disk
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.Disk.turn_base
#print axioms DotsLift.CrossPrime.Triad.Disk.back_act
#print axioms DotsLift.CrossPrime.Triad.Disk.back_view
end
