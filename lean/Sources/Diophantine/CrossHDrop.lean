import DotsCrossHShift
import DotsCrossHAxes
import ReceiverSplitDrop

/-! The old simultaneous pair of horizontal ray translations acts
on three-root points. Its eigenvalue is exactly the same for η and η⁻¹. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace DotsLift.CrossPrime.Triad
open DotsCurve.Center (cutGroup)
open DotsCurve.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.AxisPair.Ray (Law)
open CM.Return.Landing (Model newZ)
open AstraSelmer (Quad Cuts)
open G5.AstraFrob (AA AbsoluteFrob)
open NumberField
open scoped Classical TensorProduct nonZeroDivisors


open CM.AxisPair CM.Velu
open CM.AxisPair.Ray (factor Siblings)
open CM.QSeries (Allow)
namespace Ray
variable {α β:ℚ} {n:ℕ} {F:Type} [Field F] {J:Type} [Fintype J]

def weight (θ:AddChar (ZMod (2^n)) F) (i:J→ZMod (2^n)) :
    (J→Geom α β) →+ F ⊗[ℤ] Geom α β where
  toFun X := sum θ i X
  map_zero' := by simp [sum]
  map_add' := by intro x y; simp only [sum,Pi.add_apply,TensorProduct.tmul_add,Finset.sum_add_distrib]

def dropBoth (k:ℤ) (σ τ:Equiv.Perm J) (Y:J→Geom α β) : J→Geom α β :=
  k • Y - Y ∘ σ - Y ∘ τ

theorem sum_at (θ:AddChar (ZMod (2^n)) F) (i:J→ZMod (2^n)) (Y:J→Geom α β)
    (σ:Equiv.Perm J) {t:ZMod (2^n)} (ht:∀d,i (σ d)=i d+t) :
    weight θ i (Y ∘ σ)=θ (-t) • sum θ i Y := by
  change (∑d,θ (i d) ⊗ₜ[ℤ] Y (σ d))=θ (-t) • ∑d,θ (i d) ⊗ₜ[ℤ] Y d
  rw [←Equiv.sum_comp σ (fun d => θ (i d) ⊗ₜ[ℤ] Y d),Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ht d,TensorProduct.smul_tmul',smul_eq_mul,←AddChar.map_add_eq_mul]
  rw [show -t+(i d+t)=i d by abel]

theorem drop_pair (θ:AddChar (ZMod (2^n)) F) (i:J→ZMod (2^n)) (Y:J→Geom α β)
    (k:ℤ) (σ τ:Equiv.Perm J) {t s:ZMod (2^n)}
    (ht:∀d,i (σ d)=i d+t) (hr:∀d,i (τ d)=i d+ -t) (he:t=s ∨ t= -s) :
    sum θ i (dropBoth k σ τ Y)=CM.AxisPair.Ray.factor k (θ s) • sum θ i Y := by
  change weight θ i (dropBoth k σ τ Y)=_
  rw [dropBoth,map_sub,map_sub,map_zsmul,sum_at θ i Y σ ht,sum_at θ i Y τ hr,neg_neg,
    CM.AxisPair.Ray.factor,sub_smul,sub_smul,Int.cast_smul_eq_zsmul]
  change k • sum θ i Y - θ (-t) • sum θ i Y - θ t • sum θ i Y =
    k • sum θ i Y - θ s • sum θ i Y - (θ s)⁻¹ • sum θ i Y
  rcases he with h|h
  · rw [h,AddChar.map_neg_eq_inv];abel
  · rw [h,neg_neg,AddChar.map_neg_eq_inv]

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N q r:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented A f} {π:A→+*ZMod N} {S:DyadicAt p π}
    {M:Model} {D₀:ComplexFrame α β} {c:ℂ} {b:ℕ→ℤ}
    {ιc:AA→+*ℂ} {χ:Quad ℚ} {a:ClassGroup A→ℤ_[2]}
variable [Fact r.Prime] {P:Split A r} {B:ℤ_[2]} {D:Fibre S.e o n} {R:Reps A N q}

variable (H:Siblings D R a P B)

def trace (Y:CM.Disk A n→Geom α β) : CM.Disk A n→Geom α β :=
  dropBoth (Series.pointTrace (E α β) r) H.plus H.minus Y

theorem drop_geometric {hN:1<N} (hα:α≠0) (hβ:β≠0) (hab:α≠β) (ho:p%8=7) (hd:2∣N)
    (hp:D₀.Param M hN b c) (hs:Safe D N M) (ιc:AA→+*ℂ) (hb:Allow N b)
    (hc:r.Coprime N) (h₂:2<r) (d:CM.Disk A n) (G:OldBasis D R d)
    (hL:P.l G.w≠0) (hR:P.r G.w≠0) :
    let Y := Triad.read ιc M α β ∘ D.genuine π R
    (G.live P).card=r-1 ∧
      Triad.plain ιc α β (trace H Y d) = ∑i ∈ G.live P, D₀.periodMap (c*Series.eichler (E α β) N b (newZ r G.z i)) :=
  ⟨G.count_live P hL hR h₂,D₀.vertical_trace G hα hβ hab ho hd hp hs ιc hb P hc h₂ hL hR H.left H.right⟩

theorem euler (Y:CM.Disk A n→Geom α β) (θ:AddChar (ZMod (2^n)) F) :
    sum θ (coord a) (trace H Y) =
      CM.AxisPair.Ray.factor (Series.pointTrace (E α β) r) (θ (red n B)) • sum θ (coord a) Y :=
  drop_pair θ _ Y _ H.plus H.minus H.fwd H.bwd H.pin

theorem both (Y:CM.Disk A n→Geom α β) (θ:AddChar (ZMod (2^n)) F) :
    let e:=CM.AxisPair.Ray.factor (Series.pointTrace (E α β) r) (θ (red n B))
    sum θ (coord a) (trace H Y)=e • sum θ (coord a) Y ∧
    sum θ⁻¹ (coord a) (trace H Y)=e • sum θ⁻¹ (coord a) Y := by
  refine ⟨euler H Y θ,?_⟩
  have hf : CM.AxisPair.Ray.factor (Series.pointTrace (E α β) r) (θ⁻¹ (red n B))=
      CM.AxisPair.Ray.factor (Series.pointTrace (E α β) r) (θ (red n B)) := by
    rw [AddChar.inv_apply']
    unfold CM.AxisPair.Ray.factor
    rw [inv_inv,sub_right_comm]
  rw [euler H,hf]

end Ray
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.Ray.drop_pair
#print axioms DotsLift.CrossPrime.Triad.Ray.drop_geometric
#print axioms DotsLift.CrossPrime.Triad.Ray.both
