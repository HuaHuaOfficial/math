import ReciprocalSums.CMForms.CMAllOdd
import ReciprocalSums.CMForms.CMAtTwo

/-! Off r: a single conjugate of the specified inertia
element, raised to h, fixes every actual lattice containing rA. At
the dyadic places first conjugate to the place picked by o and S;
there is no assumption that this is every dyadic place. -/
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

open ReciprocalSums.EllipticCurves.Good

theorem same_power (w:cutGroup χ) (x:AA) (hx:w.val x=x) (n:ℕ) : (w^n).val x=x:=by
  induction n with
  | zero => rw [pow_zero];rfl
  | succ n ih =>
    rw [pow_succ']
    change w.val ((w^n).val x)=x
    rw [ih,hx]

variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A] [CharZero A]
    [Fact p.Prime] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    [Fintype (ClassGroup A)]

theorem at_odd (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    {ℓ:ℕ} [Fact ℓ.Prime] (hℓ:2<ℓ) (w:cutGroup χ) (hg:AtInertia ℓ w.val)
    (k:ℕ) (hk:0<k) (hcop:¬ℓ∣k) (H:AddSubgroup A) (hH:∀x:A,(k:A)*x∈H) :
    (w^Fintype.card (ClassGroup A)).val (coordJ ιc o H)=coordJ ιc o H:=by
  obtain ⟨Q,hQ,hc,hi⟩:=hg
  let K:=FractionRing (ZI ⧸ Q)
  have : CharP K ℓ:=charP_of_injective_ringHom
    (IsFractionRing.injective (ZI ⧸ Q) K) ℓ
  let ρ:ZI→+*K:=(algebraMap (ZI ⧸ Q) K).comp (Ideal.Quotient.mk Q)
  have hρ:Inertia ρ w.val:=fun a=>congrArg (algebraMap (ZI ⧸ Q) K) (hi a)
  obtain ⟨L,a,b,h,B,hb⟩:=clean_frame o S hm ιc
  have hp:Odd p:=Nat.odd_iff.mpr (by omega)
  exact stationary_odd h B hp hχ _ hℓ (hb ℓ hℓ K ρ)
    (remains ρ w hρ _) (fixed_parameter h B hp hχ w hd S.e) hk hcop H hH

theorem quiet_full (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N) (hk:Odd k)
    (w:cutGroup χ) (hg:ReciprocalSums.RayClassGroups.Off (k:ZI) w.val) :
    ∃(u:GI) (t:cutGroup χ),t.val=u*w.val*u⁻¹ ∧
    ∀(H:AddSubgroup A),(∀x:A,(k:A)*x∈H) →
    (t^Fintype.card (ClassGroup A)).val (coordJ ιc o H)=coordJ ιc o H:=by
  rcases off_prime hg with he|⟨ℓ,hℓ,hcop,hi⟩
  · exact ⟨1,w,by simp,fun _ _=>same_power w _ (by rw [he];rfl) _⟩
  by_cases h2:ℓ=2
  · subst ℓ
    obtain ⟨u,t,ht,hu⟩:=at_two o S hm hχ ιc hd w hi
    exact ⟨u,t,ht,fun H hH=>same_power t _ (hu k hk H hH) _⟩
  have : Fact ℓ.Prime:=⟨hℓ⟩
  exact ⟨1,w,by simp,at_odd o S hm hχ ιc hd (lt_of_le_of_ne hℓ.two_le (Ne.symm h2))
    w hi k (by obtain ⟨_,ha⟩:=hk;omega : 0<k) hcop⟩

theorem quiet (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N) (hk:Odd k)
    (w:cutGroup χ) (hg:ReciprocalSums.RayClassGroups.Off (k:ZI) w.val) :
    ∃(u:GI) (t:cutGroup χ),t.val=u*w.val*u⁻¹ ∧
    (t^Fintype.card (ClassGroup A)).val (coordJ ιc o (std k A))=coordJ ιc o (std k A):=by
  obtain ⟨u,t,ht,hf⟩:=quiet_full o S hm hχ ιc hd hk w hg
  exact ⟨u,t,ht,hf _ (fun x=>(std_full k A).2 x Submodule.mem_top)⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
