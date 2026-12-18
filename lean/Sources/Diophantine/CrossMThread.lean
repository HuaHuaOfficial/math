import DotsCrossMDescent
import DotsPulseBraid

/-! Twisted descent on the actual two-root representation. Motion is unchanged; the point-valued action are not borrowed from a Legendre curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace DotsLift.CrossPrime.Triad
open AstraSelmer (Ω Γ ι Quad)
open G5.AstraTate G5.AstraShear DotsCurve.TateImage DotsCurve.Center Filter Finset
open scoped Classical Topology
open DotsCT.Braid (Motion)
open DotsCurve.Tower (Loc)
section
variable {K : Type} [Field K] [CharZero K] {α β : K} {I:Type} [AddCommGroup I]

lemma loc_move (P : Geom α β) : Loc (fun g:Γ K => G5.CTSk.act (stable α β) g P) := by
  intro σ
  have hc : Tendsto (fun τ : Γ K => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    have h : Continuous (fun τ : Γ K => σ⁻¹ * τ) := by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=σ)
  filter_upwards [hc.eventually (G5.CTSk.act_stabilizer (stable α β) P)] with τ hτ
  have hh := G5.CTSk.act_mul (h:=stable α β) σ (σ⁻¹ * τ) P
  rw [mul_inv_cancel_left,hτ] at hh
  exact hh

structure Thread (H:Subgroup (Γ K)) (b:Γ K→I) (e:ℕ)
    (X:Γ K→I→Geom α β) : Prop where
  apt : ∀g∈H,∀j,(2:ℕ)^e • X g j=0
  near : ∀j,Loc (fun g=>X g j)
  law : ∀g∈H,∀f∈H,∀j,X (g*f) j=G5.CTSk.act (stable α β) g (X f (j+b g))+X g j

end


variable {I:Type} [AddCommGroup I] {χ:Quad ℚ} {α β:ℚ} {e:ℕ} {b:Γ ℚ→I}
  {P Q:I→Geom α β} {z:Γ ℚ→I→Geom α β} {U:Axes (Geom α β)} {τ:Γ ℚ}

structure TwistedDescent (χ:Quad ℚ) (b:Γ ℚ→I) (e:ℕ)
    (P Q:I→Geom α β) (z:Γ ℚ→I→Geom α β) : Prop where
  thread : Thread (cutGroup χ) b e z
  division : ∀j,(2:ℕ)^e • Q j=P j
  abelian : ∀j,AbelianAt χ (P j)
  admits : ∀g:cutGroup χ,∀j,∃A, AbelianAt χ A ∧
    (2:ℕ)^e • A=move α β g (P (j+b g.val))-P j
  formula : ∀g:cutGroup χ,∀j A, AbelianAt χ A →
    (2:ℕ)^e • A=move α β g (P (j+b g.val))-P j →
    z g.val j=(4:ℕ) • (move α β g (Q (j+b g.val))-Q j-A)

namespace TwistedDescent

theorem upstairs (h:TwistedDescent χ b e P Q z)
    (g:cutGroup χ) (j:I) (hf:move α β g (P (j+b g.val))=P j) :
    z g.val j=(4:ℕ) • (move α β g (Q (j+b g.val))-Q j) := by
  rw [h.formula g j 0 (abelian_zero χ) (by rw [hf,sub_self,smul_zero]),sub_zero]

theorem restricted (h:TwistedDescent χ b e P Q z)
    (L:Subgroup (cutGroup χ)) (hb:∀g∈L,b g.val=0) (j:I) :
    Descent (P j) (Q j) e L (fun g=>z g.val.val j) := by
  refine ⟨h.division j,fun g=>h.thread.apt g.val.val g.val.property j,?_,?_,?_⟩
  · intro g k
    have ht:=h.thread.law g.val.val g.val.property k.val.val k.val.property j
    rw [hb _ g.property,add_zero] at ht
    exact ht
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    exact ((show Continuous (fun x:L=>x.val.val) by fun_prop).tendsto g).eventually
      (h.thread.near j g.val.val)
  · intro g A hA
    have hx:=h.formula g.val j A hA.1
    rw [hb _ g.property,add_zero] at hx
    exact hx hA.2




end TwistedDescent

end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.loc_move
#print axioms DotsLift.CrossPrime.Triad.TwistedDescent.upstairs
#print axioms DotsLift.CrossPrime.Triad.TwistedDescent.restricted
