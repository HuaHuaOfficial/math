import ReciprocalSums.RayClassGroups.Move
import ReciprocalSums.RayClassGroups.Unramified
import ReciprocalSums.CMForms.CMUnramified
import ReciprocalSums.CMForms.CMPlaceTwo
import ReciprocalSums.LocalRamification.RamRigidity

/-! Identify the residue characteristic of any actual
Off-inertia element, including the zero-prime convention. -/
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

theorem inert_zero {Q:Ideal ZI} (hQ:CharP (ZI ⧸ Q) 0) (hg:ReciprocalSums.RayClassGroups.InQ Q g) : g=1:=by
  have ht:Q.under ℤ=⊥:=by
    ext z
    rw [Ideal.mem_bot,Ideal.mem_under,←Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk Q (z:ZI)=0 ↔ _
    rw [map_intCast,CharP.intCast_eq_zero_iff _ 0]
    simp
  have hh:Q=⊥:=Ideal.eq_bot_of_under_eq_bot ht
  have hz (a:ZI) : g • a=a := by
    have he:=Ideal.Quotient.eq.mp (hg a)
    rwa [hh,Ideal.mem_bot,sub_eq_zero] at he
  apply AlgEquiv.ext
  intro x
  obtain ⟨n,z,hn,he⟩:=ReciprocalSums.EllipticCurves.CM.cleared x
  have hm:=congrArg g he
  rw [map_mul,map_natCast] at hm
  have hv:g (algebraMap ZI AA z)=algebraMap ZI AA z:=
    congrArg (algebraMap ZI AA) (hz z)
  rw [hv,← he] at hm
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) hm

theorem off_prime (hg:ReciprocalSums.RayClassGroups.Off (k:ZI) g) :
    g=1 ∨ ∃ℓ:ℕ,ℓ.Prime ∧ ¬ℓ∣k ∧ AtInertia ℓ g:=by
  obtain ⟨Q,hQ,hk,hg⟩:=hg
  let ℓ:=ringChar (ZI ⧸ Q)
  have hc:CharP (ZI ⧸ Q) ℓ:=inferInstance
  rcases CharP.char_is_prime_or_zero (R:=ZI ⧸ Q) ℓ with hp|hp
  · right
    refine ⟨ℓ,hp,fun he=>hk ?_,Q,hQ,hc,hg⟩
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_natCast,CharP.cast_eq_zero_iff _ ℓ]
    exact he
  exact Or.inl (inert_zero (Q:=Q) (hp ▸ hc) hg)

variable {ℓ:ℕ} {K:Type} [Field K] [CharP K ℓ]

theorem full_prime (ρ:ZI→+*K) (w:cutGroup χ) (hg:AtInertia ℓ w.val) :
    ∃ (u:GI) (t:cutGroup χ), t.val=u*w.val*u⁻¹ ∧ Inertia ρ t.val := by
  have : (RingHom.ker ρ).IsPrime:=RingHom.ker_isPrime ρ
  have : CharP (ZI ⧸ RingHom.ker ρ) ℓ := ⟨fun v=>by
    rw [←map_natCast (Ideal.Quotient.mk (RingHom.ker ρ)),Ideal.Quotient.eq_zero_iff_mem,
      RingHom.mem_ker,map_natCast,CharP.cast_eq_zero_iff _ ℓ]⟩
  obtain ⟨u,hu⟩:=ReciprocalSums.RayClassGroups.move_inertia (Q:=RingHom.ker ρ) hg
  have hx:u*w.val*u⁻¹ ∈ cutGroup χ:=
    by
      have hw:χ w.val=1:=w.property
      change χ (u*w.val*u⁻¹)=1
      rw [map_mul,map_mul,hw,mul_one,map_inv,mul_inv_cancel]
  refine ⟨u,⟨_,hx⟩,rfl,fun a=>?_⟩
  have hv:=Ideal.Quotient.eq.mp (hu a)
  rwa [RingHom.mem_ker,map_sub,sub_eq_zero] at hv

theorem remains (ρ:ZI→+*K) (w:cutGroup χ) (hg:Inertia ρ w.val) (n:ℕ) :
    Inertia ρ (w^n).val:=
  (ReciprocalSums.EllipticCurves.TameLine.inertiaOver χ ρ).pow_mem (show w∈ReciprocalSums.EllipticCurves.TameLine.inertiaOver χ ρ from hg) n

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! On the place obtained from the prescribed σ, all
odd-index lattices are simultaneous inertia invariants. -/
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
variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A] [CharZero A]
    [Fact p.Prime] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    [Fintype (ClassGroup A)]

theorem at_two (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (w:cutGroup χ) (hg:AtInertia 2 w.val) :
    ∃(u:GI) (t:cutGroup χ),t.val=u*w.val*u⁻¹ ∧
    ∀(k:ℕ),Odd k →∀(H:AddSubgroup A),(∀x:A,(k:A)*x∈H) →
    t.val (coordJ ιc o H)=coordJ ιc o H:=by
  obtain ⟨σ,hσ⟩:=Tate.place S o
  obtain ⟨K,hK,hc,ρ,hr⟩:=residue_two σ ιc
  obtain ⟨u,t,ht,hi⟩:=full_prime ρ w hg
  obtain ⟨L,a,b,h,⟨B⟩⟩:=principal_frame o S hm ιc
  have hp:Odd p:=Nat.odd_iff.mpr (by omega)
  refine ⟨u,t,ht,fun k hk H hH=>?_⟩
  have hf:Full k ⊤ H:=⟨fun x _=>show x∈(⊤:Ideal A) from Submodule.mem_top,fun x _=>hH x⟩
  have he:=real_j h B hp hχ (by obtain ⟨_,ha⟩:=hk;omega : 0<k) (show (⊤:Ideal A)≠0 from by rw [←Ideal.one_eq_top];exact one_ne_zero) hf
  exact Tate.DyadicMarker.inertia_fixed S o hχ hσ hr t hi hd hm ⟨k,hk,hH⟩ he

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
