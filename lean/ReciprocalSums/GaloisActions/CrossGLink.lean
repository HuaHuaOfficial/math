import ReciprocalSums.GaloisActions.CrossGSigns
import ReciprocalSums.Cohomology.CrossMCoupled

/-! Simultaneous square and inertia coordinates, specialization and
the transverse zero on the original crossed cubic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.Frobenius (ZI)
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open ReciprocalSums.EllipticCurves.Inert (scaled IdentityAt related)
open ReciprocalSums.EllipticCurves.Good (Inertia)
open ReciprocalSums.EllipticCurves.Derivative (weighted_divisor)
open scoped Classical

variable {k : Type} [Field k] {ρ : ZI →+* k}
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {γ : Γ ℚ}
    {α β : ℚ} {χ : Quad ℚ} {a : ℕ}
    {X Y Q Z : Geom α β} {L : Subgroup (cutGroup χ)}
    {f : Geom α β →+ fiber α β ℓ k} {c b : L → Geom α β}
    {σ g : L}

theorem square_reduce (red : Reduction α β ℓ ρ γ f) {h : cutGroup χ}
    (hh : h.val=γ^2) (X : Geom α β) :
    f (move α β h X) = Series.power k (muBar α ℓ) (muBar β ℓ) (Series.power k (muBar α ℓ) (muBar β ℓ) (f X)) := by
  change f (G5.CTSk.act (stable α β) h.val X)=_
  rw [hh,pow_two,G5.CTSk.act_mul,red.frobenius,red.frobenius]

theorem finite_formula (red : Reduction α β ℓ ρ γ f) (hg : g.val.val=γ^2)
    (hc : Descent X Q a L c) (hX : move α β g.val X=X) :
    f (c g)=(4:ℕ) • ReciprocalSums.EllipticCurves.Inert.delta (Series.power k (muBar α ℓ) (muBar β ℓ)) (f Q) := by
  rw [hc.upstairs hX,map_sub,square_reduce red hg,map_nsmul,map_nsmul,map_nsmul,
    ReciprocalSums.EllipticCurves.Inert.delta,smul_sub]

theorem singular_formula (red : Reduction α β ℓ ρ γ f)
    (hσ : Inertia ρ σ.val.val)
    (hb : Descent (diffPoint σ.val (ℓ+1) Y) Z a L b)
    (hX : AbelianAt χ X) (hY : AbelianAt χ Y)
    (hperiod : move α β (σ.val^(ℓ+1)) Y=Y)
    (htrace : orbitTrace σ.val (ℓ+1) Y=Series.pointTrace (E α β) ℓ • X)
    (hred : f Y=Series.power k (muBar α ℓ) (muBar β ℓ) (f X))
    {r s : ℤ} (hr : (ℓ:ℤ)+1=2^a*r) (hs : Series.pointTrace (E α β) ℓ=2^a*s) :
    f (b σ)=(4:ℕ) • scaled (Series.power k (muBar α ℓ) (muBar β ℓ)) r s (f X) := by
  have hi : f (move α β σ.val Z)=f Z := red.inertia _ hσ Z
  have hp : ((ℓ+1:ℕ):ℤ)=2^a*r := by push_cast;exact hr
  rw [hb.formula σ _ (point_correction hX hY hperiod htrace hp hs),map_nsmul,
    map_sub,map_sub,map_sub,map_zsmul,map_zsmul,hi,sub_self,zero_sub,neg_sub,hred,scaled]

open Finset

theorem red_diff (red : Reduction α β ℓ ρ γ f) {σ : cutGroup χ} (hσ : Inertia ρ σ.val)
    (Y : Geom α β) :
    f (diffPoint σ (ℓ+1) Y)=(∑ j ∈ range (ℓ+1), j) • f Y := by
  have hi (j : ℕ) : f (move α β (σ^j) Y)=f Y := by
    induction j with
    | zero => rw [pow_zero,move_one]
    | succ j ih =>
      rw [pow_succ',move_mul]
      exact (red.inertia _ hσ _).trans ih
  rw [diffPoint,map_sum,Finset.sum_smul]
  exact sum_congr rfl fun j _ => by rw [map_nsmul,hi]

theorem transverse (red : Reduction α β ℓ ρ γ f) (hg : g.val.val=γ^2)
    (hσ : Inertia ρ σ.val.val) (hd : 2^(a+1) ∣ ℓ+1)
    (hi : IdentityAt (Series.power k (muBar α ℓ) (muBar β ℓ)) a)
    (hY : move α β g.val Y=Y)
    (hP : move α β g.val (diffPoint σ.val (ℓ+1) Y)=diffPoint σ.val (ℓ+1) Y)
    (hb : Descent (diffPoint σ.val (ℓ+1) Y) Z a L b) :
    b g=0 := by
  let F := Series.power k (muBar α ℓ) (muBar β ℓ)
  have hf : F (F (f Y))=f Y := (square_reduce red hg Y).symm.trans (congrArg f hY)
  obtain ⟨r,hr⟩ := weighted_divisor hd
  have ht : (2^a:ℕ) • (f Z-r • f Y)=0 := by
    rw [smul_sub,←map_nsmul,hb.division,red_diff red hσ,hr,mul_smul,sub_self]
  have he : F (F (f Z))=f Z := by
    have he' : F (F (f Z-r • f Y))=f Z-r • f Y := hi _ ht
    rw [map_sub,map_nsmul,map_sub,map_nsmul,hf,sub_left_inj] at he'
    exact he'
  apply red.special.inj_tors a (hb.torsion g)
  rw [finite_formula red hg hb hP,ReciprocalSums.EllipticCurves.Inert.delta,he,sub_self,smul_zero]

theorem compare (red : Reduction α β ℓ ρ γ f)
    (hg : g.val.val=γ^2) (hσ : Inertia ρ σ.val.val)
    (hc : Descent X Q a L c)
    (hb : Descent (diffPoint σ.val (ℓ+1) Y) Z a L b)
    (hX : AbelianAt χ X) (hY : AbelianAt χ Y) (hfixed : move α β g.val X=X)
    (hperiod : move α β (σ.val^(ℓ+1)) Y=Y)
    (htrace : orbitTrace σ.val (ℓ+1) Y=Series.pointTrace (E α β) ℓ • X)
    (hred : f Y=Series.power k (muBar α ℓ) (muBar β ℓ) (f X))
    {r s : ℤ} (hr : (ℓ:ℤ)+1=2^a*r) (hs : Series.pointTrace (E α β) ℓ=2^a*s) :
    (f (c g),f (b σ)) ∈ related (Series.power k (muBar α ℓ) (muBar β ℓ)) a r s := by
  have hδ := (square_reduce red hg X).symm.trans (congrArg f hfixed)
  have ht : (2^a:ℕ) • f Q=f X := by rw [←map_nsmul,hc.division]
  have h1 : (f (c g),f (b σ))=((4:ℕ) • ReciprocalSums.EllipticCurves.Inert.delta (Series.power k (muBar α ℓ) (muBar β ℓ)) (f Q),
      (4:ℕ) • scaled (Series.power k (muBar α ℓ) (muBar β ℓ)) r s (f X)) := by
    rw [finite_formula red hg hc hfixed,singular_formula red hσ hb hX hY hperiod htrace hred hr hs]
  rw [h1]
  exact (related _ _ _ _).nsmul_mem (show
    (ReciprocalSums.EllipticCurves.Inert.delta (Series.power k (muBar α ℓ) (muBar β ℓ)) (f Q),scaled (Series.power k (muBar α ℓ) (muBar β ℓ)) r s (f X)) ∈
      related (Series.power k (muBar α ℓ) (muBar β ℓ)) a r s from ⟨f Q,f X,ht,hδ,rfl,rfl⟩) 4

end ReciprocalSums.CrossPrime.Triad
