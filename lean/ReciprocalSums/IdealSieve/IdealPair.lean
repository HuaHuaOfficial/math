import ReciprocalSums.QuadraticOrders.Generator
import ReciprocalSums.QuadraticOrders.Coordinates

/-!
# Primitive integral coordinates at every split odd prime

The odd norm rules out both half-integral coordinates even without
a normalization on the generator. Distinct reductions give primitivity.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Primary ReciprocalSums.QuadraticOrders Ideal
variable {d q h : ℕ} {a b B C : ℤ}

theorem odd_norm_even_pair (hm : d%16=7) (hz : Odd ((q:ℤ)^h))
    (he : a^2+(d:ℤ)*b^2=4*(q:ℤ)^h) : (2:ℤ)∣a ∧ (2:ℤ)∣b := by
  obtain ⟨u,hu⟩ := hz
  rw [hu] at he
  have hh := congrArg (fun z : ℤ => (z:ZMod 8)) he
  push_cast at hh
  have h8 : (8:ZMod 8)=0 := by decide
  rw [eight_seven hm,show 4*(2*(u:ZMod 8)+1)=4 by linear_combination (u:ZMod 8)*h8] at hh
  have hv : ∀ x y : ZMod 8, x^2+7*y^2=4 →
      ZMod.castHom (by decide : 2∣8) (ZMod 2) x=0 ∧
      ZMod.castHom (by decide : 2∣8) (ZMod 2) y=0 := by decide
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hv _ _ hh

theorem opposite_parity (hm : d%16=7) (hz : Odd ((q:ℤ)^h))
    (he : B^2+(d:ℤ)*C^2=(q:ℤ)^h) : Odd B ∧ Even C ∨ Even B ∧ Odd C := by
  obtain ⟨u,hu⟩ := hz
  rw [hu] at he
  have hh := congrArg (fun z : ℤ => (z:ZMod 2)) he
  push_cast at hh
  have hd : (d:ZMod 2)=1 := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast,show d%2=1 by omega]
    rfl
  rw [hd,one_mul,show (2:ZMod 2)=0 by decide,zero_mul,zero_add] at hh
  have hp : ∀ x y : ZMod 2, x^2+y^2=1 → (x≠0 ∧ y=0 ∨ x=0 ∧ y≠0) := by decide
  have ha := hp _ _ hh
  simp only [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat] at ha
  rw [Int.odd_iff,even_iff_two_dvd,even_iff_two_dvd,Int.odd_iff]
  omega

variable [hp : Fact q.Prime]

theorem primitive_norm (he : B^2+(d:ℤ)*C^2=(q:ℤ)^h)
    (hc : (C:ZMod q)≠0) : IsCoprime B C := by
  obtain ⟨u,hu⟩ := ZMod.intCast_surjective (C:ZMod q)⁻¹
  have hh : (q:ℤ)∣u*C-1 := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,hu,
      Int.cast_one,inv_mul_cancel₀ hc,sub_self]
  obtain ⟨v,hv⟩ := hh
  have hi : IsCoprime (q:ℤ) C := ⟨-v,u,by linear_combination hv⟩
  obtain ⟨s,t,hs⟩ : IsCoprime ((q:ℤ)^h) C := hi.pow_left
  rw [←he] at hs
  exact ⟨s*B,s*(d:ℤ)*C+t,by linear_combination hs⟩

variable {A : Type*} [CommRing A] {δ x : A} {l u : A →+* ZMod q}

theorem split_pair (hδ : δ^2= -(d:A)) (he : x=(B:A)+(C:A)*δ)
    (hl : l x=0) (hu : u x≠0) :
    (B:ZMod q)≠0 ∧ (C:ZMod q)≠0 ∧ l δ≠0 ∧ u δ= -l δ := by
  have hb := residue_eq he hl
  rw [he,map_add,map_mul,map_intCast,map_intCast] at hu
  have hne : u δ≠l δ := fun hh => hu (by rwa [hh])
  have ht : u δ= -l δ := by
    apply Or.resolve_left _ hne
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [←map_pow,←map_pow,hδ,map_neg,map_neg,map_natCast,map_natCast]
  have hdn : l δ≠0 := fun hh => hne (by rw [ht,hh,neg_zero])
  have hcn : (C:ZMod q)≠0 := by
    intro hz
    rw [hz,zero_mul,add_zero] at hb hu
    exact hu hb
  exact ⟨fun hz => mul_ne_zero hcn hdn (by rwa [hz,zero_add] at hb),hcn,hdn,ht⟩

variable [IsDedekindDomain A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem ideal_pair (hd : d.Prime) (hm : d%16=7) (hδ : δ^2= -(d:A)) (hq : q≠2)
    (hx : (RingHom.ker l)^h=span {x}) (hl : l x=0) (hu : u x≠0) :
    ∃ B C : ℤ, IsCoprime B C ∧ B^2+(d:ℤ)*C^2=(q:ℤ)^h ∧ x=(B:A)+(C:A)*δ ∧
      (¬(q:ℤ)∣B) ∧ (¬(q:ℤ)∣C) ∧ (Odd B ∧ Even C ∨ Even B ∧ Odd C) := by
  have hz : Odd ((q:ℤ)^h) := by
    have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two hq)
    have ho' : Odd (q:ℤ) := Int.odd_iff.mpr (by omega)
    exact ho'.pow
  obtain ⟨b,_,he,hn⟩ := coordinates hd hδ x
  rw [generator_norm hd hδ hx] at hn
  obtain ⟨⟨B,hB⟩,⟨C,hC⟩⟩ := odd_norm_even_pair hm hz hn
  rw [hB,hC] at he hn
  push_cast at he
  have hs : x=(B:A)+(C:A)*δ := mul_left_cancel₀ (by norm_num : (2:A)≠0)
    (by linear_combination he)
  have ht : B^2+(d:ℤ)*C^2=(q:ℤ)^h := mul_left_cancel₀ (by norm_num : (4:ℤ)≠0)
    (by linear_combination hn)
  obtain ⟨hB',hC',_⟩ := split_pair hδ hs hl hu
  exact ⟨B,C,primitive_norm ht hC',ht,hs,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mp hB',
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mp hC',opposite_parity hm hz ht⟩

end ReciprocalSums.RayClassGroups
