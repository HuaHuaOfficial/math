import ReciprocalSums.CMForms.CMAtTwo
import ReciprocalSums.CMForms.CMSquare

/-! Eliminate the conjugating element at the dyadic place
using the actual generalized dihedral law on individual geometric j's. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
open Return Return.Landing Tate ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {p N k t:ℕ} {f:Form p N}
   {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {χ:Quad ℚ}
   {I J P:Ideal A} {H:AddSubgroup A} {L:PeriodPair} {a b:ℂ}
   {ιc:AA→+*ℂ} {m:ℚ} {c d u v:A}
   {h:Principal o L} {B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b}
   {g:GI} {R:Motion h B (ιc.comp g.toRingHom)}


theorem unwind_outer {x:AA} {t u:GI}
    (hs:∀γ:GI,χ γ= -1 → (γ^2) x=x)
    (ht:χ t=1) (hx:t x=x) (hu:χ u= -1) :
    (u*t*u⁻¹) x=x:=by
  have h₁:=hs u hu
  have h₂:u x=u⁻¹ x:=by
    apply u.injective
    rw [←AlgEquiv.mul_apply,←pow_two,h₁,←AlgEquiv.mul_apply,mul_inv_cancel,AlgEquiv.one_apply]
  have h₃:=hs (u*t) (by rw [map_mul,ht,mul_one,hu])
  rw [pow_two,AlgEquiv.mul_apply,AlgEquiv.mul_apply,AlgEquiv.mul_apply,hx] at h₃
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,←h₂]
  exact h₃

theorem unwind {x:AA} {t τ:GI}
    (hs:∀γ:GI,χ γ= -1 → (γ^2) x=x) (hτ:χ τ= -1)
    (ht:χ t=1) (hx:t x=x) (u:GI) :
    (u*t*u⁻¹) x=x:=by
  rcases Int.units_eq_one_or (χ u) with hu|hu
  · let v:=τ⁻¹*u
    have hv:χ v= -1:=by
      unfold v
      rw [map_mul,map_inv,hτ,hu,mul_one]
      decide
    have hz:=unwind_outer hs ht hx hv
    have hd:χ (v*t*v⁻¹)=1:=by rw [map_mul,map_mul,ht,mul_one,map_inv,mul_inv_cancel]
    have hb:=unwind_outer hs hd hz hτ
    rwa [show τ*(v*t*v⁻¹)*τ⁻¹=u*t*u⁻¹ by unfold v;group] at hb
  exact unwind_outer hs ht hx hu

variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A] [CharZero A]
    [Fact p.Prime] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    [Fintype (ClassGroup A)]

theorem remove_conjugate (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ)
    {w t:cutGroup χ} {u:GI} (ht:t.val=u*w.val*u⁻¹)
    (hk:0<k) (hc:∀x:A,(k:A)*x∈H) (hf:t.val (coordJ ιc o H)=coordJ ιc o H) :
    w.val (coordJ ιc o H)=coordJ ιc o H:=by
  obtain ⟨L,a,b,h,⟨B⟩⟩:=principal_frame o S hm ιc
  obtain ⟨τ,hτ,_⟩:=Ray.real_at ιc
  have hs (γ:GI) (hy:χ γ= -1) : (γ^2) (coordJ ιc o H)=coordJ ιc o H:=
    Ray.square_j h B (Nat.odd_iff.mpr (by omega)) hχ hk hc hy
  have he:=unwind hs (hτ.outside (Fact.out:p.Prime).pos hχ)
    (show χ t.val=1 from t.property) hf u⁻¹
  rwa [ht,show u⁻¹*(u*w.val*u⁻¹)*(u⁻¹)⁻¹=w.val by group] at he

theorem unramified_j (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (w:cutGroup χ) (hw:AtInertia 2 w.val) (hk:Odd k) (hc:∀x:A,(k:A)*x∈H) :
    w.val (coordJ ιc o H)=coordJ ιc o H:=by
  obtain ⟨u,t,ht,hf⟩:=at_two o S hm hχ ιc hd w hw
  exact remove_conjugate o S hm hχ ιc ht (by obtain ⟨_,ha⟩:=hk;omega : 0<k)
    hc (hf k hk H hc)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
