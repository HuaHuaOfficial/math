import ReciprocalSums.RayClassGroups.Support
import ReciprocalSums.QuadraticOrders.At

/-!
# Orientation at the same prime as the auxiliary Frobenius

The absolute inertia element flips the rational square root of r.
It fixes the root of the conjugate generator, which is a unit there.
Consequently it flips the desired root of the principal power.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary NumberField Ideal
open ReciprocalSums.QuadraticOrders ReciprocalSums.TameSymbols G5.RootChar
open scoped Classical Pointwise

variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] {d r n : ℕ}
    {δ α π : A} {f : A →+* ZMod r} {e : A →+* ZI} {c γ : GI} {S : Finset ℕ}

theorem outer_ring (hd : d.Prime) (hδ : δ^2= -(d:A)) (hc : c∉base (e δ)) (x : A) :
    c • e x=e (bar A x) := by
  have hd' : (e δ)^2= -(d:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
  obtain ⟨b,_,hx,_⟩ := coordinates hd hδ x
  let g := MulSemiringAction.toRingHom GI ZI c
  have he := congrArg (g.comp e) hx
  have hb := congrArg (e.comp (bar A)) hx
  rw [map_mul,map_ofNat,map_add,map_mul,map_intCast,map_intCast,
    show (g.comp e) δ= -e δ from outside_neg hd' hc] at he
  rw [map_mul,map_ofNat,map_add,map_mul,map_intCast,map_intCast,
    show (e.comp (bar A)) δ= -e δ by rw [RingHom.comp_apply,bar_root hd hδ,map_neg]] at hb
  exact mul_left_cancel₀ (by norm_num : (2:ZI)≠0) (he.trans hb.symm)

variable [hr : Fact r.Prime] {Q : Ideal ZI}

theorem flip_at (Q : Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) r]
    {q : ZI} (hq : q^2=(r:ZI)) : ∃ s : GI, InQ Q s ∧ s • q= -q := by
  obtain ⟨t,ht,hq'⟩ := inertia_flip hr.out hq
  obtain ⟨u,hu⟩ := move_inertia (Q:=Q) ht
  have hh : (u⁻¹ • q)^2=q^2 := by rw [←i_pow,hq,i_nat]
  exact ⟨_,hu,by rw [mul_smul,mul_smul,same_square_flip hh hq',smul_neg,smul_inv_smul]⟩

variable [IsDedekindDomain A] [Module.Finite ℤ A]

theorem oriented_prime (h : PrimeAt e δ α n S γ f π) :
    ∃ Q : Ideal ZI, Q.IsPrime ∧ CharP (ZI ⧸ Q) r ∧ e (bar A π)∉Q := by
  obtain ⟨k,hk,hc,ρ,_,hf⟩ := h.lift
  refine ⟨RingHom.ker ρ,RingHom.ker_isPrime _,⟨fun m => ?_⟩,?_⟩
  · rw [←map_natCast (Ideal.Quotient.mk _),Ideal.Quotient.eq_zero_iff_mem,
      RingHom.mem_ker,map_natCast,CharP.cast_eq_zero_iff _ r]
  rw [RingHom.mem_ker,←hf]
  intro he
  have hh := (ZMod.castHom (dvd_refl r) k).injective (he.trans (map_zero _).symm)
  exact h.conjugate (by rw [hh];exact IsSquare.zero)

theorem oriented_generator (hd : d.Prime) (hm : d%8=7) (hδ : δ^2= -(d:A))
    (h : PrimeAt e δ α n S γ f π) {z : ZI} (hz : z^2=e π) :
    ∃ s : GI, s∈base (e δ) ∧ AtInertia r s ∧ s • z= -z ∧
      ∀ c : GI, c∉base (e δ) → Off (e π) (c*s*c⁻¹) := by
  obtain ⟨Q,hQ,hc,hb⟩ := oriented_prime h
  obtain ⟨q,hq⟩ := ZI_pow (p:=2) (r:ZI)
  obtain ⟨s,hs,hf⟩ := flip_at Q hq
  have hr8 := h.mod8
  have hr2 : ¬r∣2 := by
    have := hr.out.one_lt
    intro h
    have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  have hrD : ¬r∣d := mt (Nat.prime_dvd_prime_iff_eq hr.out hd).mp (by omega)
  have hi : AtInertia r s := ⟨Q,hQ,hc,hs⟩
  have ht : (e δ)^2= -(d:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
  have hs' : s∈base (e δ) := hi.root hr2 hrD
    ⟨-e δ,by rw [mul_neg,←sq,ht,neg_neg]⟩ (by rw [ht,smul_neg,i_nat])
  refine ⟨s,hs',hi,?_,?_⟩
  · obtain ⟨w,hw⟩ := ZI_pow (p:=2) (e (bar A π))
    have h2 : (2:ZI)∉Q := by
      rw [←Ideal.Quotient.eq_zero_iff_mem,map_ofNat]
      simpa using mt (CharP.cast_eq_zero_iff (ZI ⧸ Q) r 2).mp hr2
    have hws : s • w=w :=
      odd_fixed (j:=1) hQ h2 hs hb (by rw [pow_one,hw])
        (by rw [hw,base_action e hd hδ s hs'])
    have he : (z*w)^2=(q^n)^2 := by
      rw [mul_pow,hz,hw,←map_mul,norm_bar,h.norm,Int.cast_pow,Int.cast_natCast,
        map_pow,map_natCast,pow_right_comm q,hq]
    have hh := same_square_flip he
      (show s • q^n= -q^n by rw [i_pow,hf,h.odd.neg_pow])
    rw [i_mul,hws,←neg_mul] at hh
    exact mul_right_cancel₀ (show w≠0 by
      intro h0;apply hb;rw [←hw,h0,zero_pow (by decide : 2≠0)];exact Q.zero_mem) hh
  intro c ho
  refine ⟨c • Q,inferInstance,?_,hs.conj c⟩
  rw [mem_pointwise_smul_iff_inv_smul_mem,
    outer_ring hd hδ (mt (base (e δ)).inv_mem_iff.mp ho)]
  exact hb

end ReciprocalSums.RayClassGroups
