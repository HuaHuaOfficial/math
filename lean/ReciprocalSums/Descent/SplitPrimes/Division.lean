import ReciprocalSums.Descent.SplitPrimes.Cocycle
import ReciprocalSums.Arithmetic.Sha
import ReciprocalSums.DescentCohomology.CTSplitLocal
import ReciprocalSums.RayClassGroups.Closure

/-! All local roots of division of a geometric point come from AA;
one does not need a prescribed global choice of these roots. Only the
two-division theorem and the three displayed points of order two enter. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative WeierstrassCurve
open scoped Classical ReciprocalSums.EllipticCurves.Center.System

variable {L:Type} [Field L] [CharZero L] [DecidableEq L] {m:ℚ}
    {v:L} (β:AA→+*L) (hβ:β (ι ℚ m)=v)

theorem lift_two (hm:m≠0) (hl:m≠1) (Z:Points v) (hZ:Z+Z=0) :
    ∃U:Geom m,pointHom β hβ U=Z := by
  have hv:v≠0 := hβ ▸ (map_ne_zero_iff β β.injective).mpr
    ((map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr hm)
  have hw:v≠1 := hβ ▸ (map_ne_one_iff β β.injective).mpr
    ((map_ne_one_iff (ι ℚ) (ι ℚ).injective).mpr hl)
  obtain ⟨u,w,rfl⟩:=torsion_surjective hv hw Z hZ
  refine ⟨geomTor hm hl u w,?_⟩
  change onPoints β hβ _=_
  rcases Int.units_eq_one_or u with rfl|rfl <;>
    rcases Int.units_eq_one_or w with rfl|rfl <;>
      simp [geomTor,T₀,T₁,Tₘ]
  simpa using hβ

theorem division (hm:m≠0) (hl:m≠1) (P:Geom m) (a:ℕ) (Z:Points v)
    (hZ:(2:ℕ)^a • Z=pointHom β hβ P) :
    ∃U:Geom m,pointHom β hβ U=Z := by
  induction a generalizing Z with
  | zero=> exact ⟨P,by simpa using hZ.symm⟩
  | succ a ih=>
    rw [pow_succ,mul_smul,two_smul] at hZ
    obtain ⟨Q,hQ⟩:=ih _ hZ
    obtain ⟨T,hT⟩:=geometric_half hm hl Q
    obtain ⟨W,hW⟩:=lift_two β hβ hm hl (Z-pointHom β hβ T) (by
      rw [sub_add_sub_comm,←map_add,hT,hQ,sub_self])
    exact ⟨W+T,by rw [map_add,hW,sub_add_cancel]⟩

omit [CharZero L] in
theorem follows (t:Γ ℚ) (τ:L→+*L) (ht:τ v=v)
    (he:∀x:AA,β (t x)=τ (β x)) (P:Geom m) :
    pointHom β hβ (act m t P)=onPoints τ ht (pointHom β hβ P) := by
  change onPoints β hβ _=onPoints τ ht (onPoints β hβ P)
  cases P with
  | zero=>rfl
  | some x y _=>
    rw [act_some,onPoints_some,onPoints_some,onPoints_some,Affine.Point.some.injEq]
    exact ⟨he x,he y⟩

variable {B I:Type} [AddCommGroup B]

/-- A local division with the true equivariance is all that is required.
No further global solvability of this division is assumed. -/
theorem local_division (hm:m≠0) (hl:m≠1) (a:ℕ)
    (X:B→Geom m) (t:I→Γ ℚ) (d:I→B)
    (τ:I→L→+*L) (ht:∀i,τ i v=v) (he:∀i,∀x:AA,β (t i x)=τ i (β x))
    (Z:B→Points v) (hZ:∀s,(2:ℕ)^a • Z s=pointHom β hβ (X s))
    (hlocal:∀i s,onPoints (τ i) (ht i) (Z (s-d i))=Z s) :
    ∃U:B→Geom m,(∀s,(2:ℕ)^a • U s=X s) ∧
      (∀i s,act m (t i) (U (s-d i))=U s) ∧ ∀s,pointHom β hβ (U s)=Z s := by
  choose U hU using fun s=>division β hβ hm hl _ a _ (hZ s)
  have hin:Function.Injective (pointHom β hβ):=onPoints_injective β hβ
  refine ⟨U,fun s=>hin ?_,fun i s=>hin ?_,hU⟩
  · rw [map_nsmul,hU,hZ]
  rw [follows β hβ (t i) (τ i) (ht i) (he i),hU,hU,hlocal]


/-! Pull back at the very same local place as the signed variables. -/
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.RayClassGroups
local notation "ℓ" => ℚ_[2]
local notation "cast₂" => Rat.castHom ℓ

def branch (a:Γ ℚ) : AA→+*Ω ℓ := (closureMap cast₂).comp a.toRingHom

theorem coordinates (a:Γ ℚ) (m:ℚ) : branch a (ι ℚ m)=ι ℓ (m:ℓ) := by
  exact (congrArg (closureMap cast₂) (a.commutes m)).trans (over_base cast₂ m)

theorem actual (a:Γ ℚ) (m:ℚ) (P:Geom m) :
    pointHom (branch a) (coordinates a m) P=branchAt m a P := by
  cases P <;> rfl

theorem aligned {K:IntermediateField ℚ AA} {α:AA ≃ₐ[K] Ω K}
    {ρ:Γ K→*K.fixingSubgroup} (he:Intertwines α ρ) (F:K→+*ℓ) :
    ∃a:Γ ℚ, branch a=(closureMap F).comp α.toRingHom ∧
      ∀σ:Γ ℓ,(ρ (resGal F σ)).val=a⁻¹*resGal cast₂ σ*a := by
  let e:=closureMap cast₂
  let b:AA→+*Ω ℓ:=(closureMap F).comp α.toRingHom
  let : Algebra AA (Ω ℓ):=e.toAlgebra
  let : IsScalarTower ℚ AA (Ω ℓ):=IsScalarTower.of_algebraMap_eq
    (fun x=>by change (algebraMap ℚ (Ω ℓ)) x=e (algebraMap ℚ AA x);simp)
  let a:=b.toRatAlgHom.restrictNormal' AA
  have hb:branch a=b:=RingHom.ext fun x=>b.toRatAlgHom.restrictNormal_commutes AA x
  refine ⟨a,hb,fun σ=>?_⟩
  apply mul_left_cancel (a:=a)
  rw [←mul_assoc,mul_inv_cancel_left]
  ext x
  apply e.injective
  change branch a ((ρ (resGal F σ)).val x)=e ((resGal cast₂ σ) (a x))
  rw [hb,show e ((resGal cast₂ σ) (a x))=σ (branch a x) from over_act cast₂ σ (a x),hb]
  change closureMap F (α ((ρ (resGal F σ)).val x))=σ (closureMap F (α x))
  rw [he,over_act]

theorem local_branch (hm:m≠0) (hl:m≠1) (j:ℕ)
    (X:B→Geom m) (a:Γ ℚ) (t:Γ ℓ→Γ ℚ) (d:Γ ℓ→B)
    (ht:∀σ,t σ=a⁻¹*resGal cast₂ σ*a)
    (Z:B→Geom (m:ℓ)) (hZ:∀s,(2:ℕ)^j • Z s=branchAt m a (X s))
    (hlocal:∀σ s,act (m:ℓ) σ (Z (s-d σ))=Z s) :
    ∃U:B→Geom m,(∀s,(2:ℕ)^j • U s=X s) ∧
      (∀σ s,act m (t σ) (U (s-d σ))=U s) ∧ ∀s,branchAt m a (U s)=Z s := by
  have hi (σ:Γ ℓ) (x:AA):branch a (t σ x)=σ (branch a x):=by
    rw [ht]
    change closureMap cast₂ ((a*(a⁻¹*resGal cast₂ σ*a)) x)=σ (branch a x)
    rw [←mul_assoc,mul_inv_cancel_left]
    exact over_act cast₂ σ (a x)
  obtain ⟨U,h₀,h₁,h₂⟩:=local_division (branch a) (coordinates a m) hm hl j X t d
    (fun σ=>σ.toRingHom) (fun σ=>σ.commutes (m:ℓ)) hi Z
    (fun s=>(hZ s).trans (actual a m _).symm) hlocal
  exact ⟨U,h₀,h₁,fun s=>(actual a m _).symm.trans (h₂ s)⟩


end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
