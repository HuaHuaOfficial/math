import ReciprocalSums.IdealSieve.IdealPair

/-!
# A class-number generator for a split odd prime

A single residue map with nonzero discriminant suffices. The twin map
is obtained by algebraic conjugation.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Primary ReciprocalSums.QuadraticOrders Ideal ReciprocalSums.TameSymbols
variable {d q h : ℕ} [hp : Fact q.Prime] {A : Type*} [CommRing A] [IsDedekindDomain A]
    [CharZero A] [Algebra.IsQuadraticExtension ℤ A] {δ ω x : A} {l : A →+* ZMod q}

theorem ideal_twin (hd : d.Prime) (hδ : δ^2= -(d:A)) (hq : q≠2)
    (hl : l δ≠0) (hx : (RingHom.ker l)^h=span {x}) : l (bar A x)≠0 := by
  have h2 : (2:ZMod q)≠0 := by
    have hn := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).not.mpr hq
    simpa using (ZMod.natCast_eq_zero_iff 2 q).not.mpr hn
  intro he
  let z := δ-((l δ).val:A)
  have hz : z∈RingHom.ker l := by
    rw [RingHom.mem_ker,show z=δ-((l δ).val:A) from rfl,map_sub,map_natCast,
      ZMod.natCast_zmod_val,sub_self]
  have hh : z^h ∈ span {x} := by rw [←hx];exact Ideal.pow_mem_pow hz h
  obtain ⟨v,hv⟩ := mem_span_singleton.mp hh
  have ht := congrArg (l.comp (bar A)) hv
  rw [map_pow,map_mul,RingHom.comp_apply,RingHom.comp_apply,he,zero_mul] at ht
  have ht' := eq_zero_of_pow_eq_zero ht
  change l (bar A (δ-((l δ).val:A)))=0 at ht'
  rw [map_sub,bar_root hd hδ,map_natCast,map_sub,map_neg,map_natCast,
    ZMod.natCast_zmod_val] at ht'
  exact mul_ne_zero h2 hl (by linear_combination -ht')


variable {B C : ℤ} {t : A →+* A} {u : A →+* ZMod q}

omit [CharZero A] [Algebra.IsQuadraticExtension ℤ A] in
theorem twin_coordinates (hδ : δ^2= -(d:A)) (he : x=(B:A)+(C:A)*δ)
    (hl : l x=0) (hu : u x≠0) (ht : l.comp t=u) :
    t δ= -δ ∧ t x=(B:A)-(C:A)*δ := by
  have h : t δ= -δ := by
    apply Or.resolve_left _ (show t δ≠δ from ?_)
    · apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [←map_pow,hδ,map_neg,map_natCast]
    intro hh
    have hx : t x=x := by rw [he,map_add,map_mul,hh,map_intCast,map_intCast]
    apply hu
    rw [←ht,RingHom.comp_apply,hx,hl]
  exact ⟨h,by rw [he,map_add,map_mul,h,map_intCast,map_intCast,mul_neg,sub_eq_add_neg]⟩

variable [Module.Finite ℤ A] [Fintype (ClassGroup A)]

theorem split_principal (hd : d.Prime) (hm : d%16=7) (hδ : δ^2= -(d:A)) (hw : 2*ω=1+δ)
    (hq : q≠2) (hl : l δ≠0) :
    let n := Fintype.card (ClassGroup A)
    Odd n ∧ ∃ (x : A) (B C : ℤ), (RingHom.ker l)^n=span {x} ∧
      Algebra.norm ℤ x=(q:ℤ)^n ∧ l x=0 ∧ l (bar A x)≠0 ∧ IsCoprime B C ∧
      B^2+(d:ℤ)*C^2=(q:ℤ)^n ∧ x=(B:A)+(C:A)*δ ∧
      (¬(q:ℤ)∣B) ∧ (¬(q:ℤ)∣C) ∧ (Odd B ∧ Even C ∨ Even B ∧ Odd C) := by
  obtain ⟨hn,x,hx,hN⟩ := powered_place hd hδ hw l
  have hz := ReciprocalSums.Primary.image_generator hn hx
  have hu := ideal_twin hd hδ hq hl hx
  obtain ⟨B,C,hBC⟩ := ideal_pair (u:=l.comp (bar A)) hd hm hδ hq hx hz hu
  exact ⟨hn,x,B,C,hx,hN,hz,hu,hBC⟩

end ReciprocalSums.RayClassGroups


/-!
# Which primitive coordinate is divisible by four

This gives both possible signs of the split odd prime modulo eight.
-/
set_option autoImplicit false
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Primary
variable {q d h : ℕ} {B C : ℤ}

theorem pair_mod_eight (hm : d%16=7) (hh : Odd h)
    (he : B^2+(d:ℤ)*C^2=(q:ℤ)^h) :
    (q%8=1 → (¬(2:ℤ)∣B) ∧ (4:ℤ)∣C) ∧
    (q%8=7 → (4:ℤ)∣B ∧ (¬(2:ℤ)∣C)) := by
  refine ⟨fun hq => odd_pair hm hq he,?_⟩
  intro hq
  have hp : (q:ZMod 8)=7 := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast,hq]
    rfl
  have he' := congrArg (fun z : ℤ => (z:ZMod 8)) he
  push_cast at he'
  obtain ⟨a,ha⟩ := hh
  rw [hp,eight_seven hm,ha,pow_succ (7:ZMod 8) (2*a),pow_mul (7:ZMod 8),show (7:ZMod 8)^2=1 by decide,
    one_pow,one_mul] at he'
  have hv : ∀ x y : ZMod 8, x^2+7*y^2=7 →
      ZMod.castHom (by decide : 4∣8) (ZMod 4) x=0 ∧
      ZMod.castHom (by decide : 2∣8) (ZMod 2) y≠0 := by decide
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hv _ _ he'

end ReciprocalSums.RayClassGroups
