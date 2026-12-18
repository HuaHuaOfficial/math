import Mathlib

/-! Squaring modulo a dyadic ideal B sends classes modulo B injectively
to classes modulo B², provided an integral multiple of B is (2) near B.
No unramifiedness of the tower is required for this assertion. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Polynomial Ideal
open scoped Classical
variable {L : Type*} [Field L] [CharZero L]

theorem half_integral {x y : 𝓞 L} (h : (4:𝓞 L) ∣ x^2-y^2) :
    (2:𝓞 L) ∣ x-y := by
  obtain ⟨c,hc⟩ := h
  let a := algebraMap (𝓞 L) L
  have he : (a x)^2-(a y)^2=4*a c := by
    simpa only [map_sub,map_pow,map_mul,map_ofNat] using congrArg a hc
  have hi : IsIntegral (𝓞 L) ((a x-a y)/2) := by
    refine ⟨X^2-(C c-C y*X),monic_X_pow_sub ?_,?_⟩
    · apply (degree_sub_le _ _).trans_lt
      apply max_lt
      · exact degree_C_le.trans_lt (by norm_num)
      apply (degree_mul_le _ _).trans_lt
      apply (add_le_add_left degree_C_le _).trans_lt
      rw [degree_X]
      norm_num
    simp only [eval₂_sub,eval₂_X,eval₂_pow,eval₂_C,eval₂_mul]
    change ((a x-a y)/2)^2-(a c-a y*((a x-a y)/2))=0
    field_simp
    linear_combination he
  let z : 𝓞 L := ⟨(a x-a y)/2,isIntegral_trans _ hi⟩
  refine ⟨z,RingOfIntegers.ext ?_⟩
  change a (x-y)=a (2*z)
  rw [map_sub,map_mul,map_ofNat,show a z=(a x-a y)/2 from rfl]
  field_simp

variable {A : Type*} [CommRing A] {B : Ideal A}

theorem same_mod_square {x y : A} (hB : (2:A) ∈ B)
    (h : Ideal.Quotient.mk B x = Ideal.Quotient.mk B y) :
    Ideal.Quotient.mk (B^2) x ^ 2 = Ideal.Quotient.mk (B^2) y ^ 2 := by
  rw [←map_pow,←map_pow,Ideal.Quotient.eq,sq_sub_sq,sq]
  have hm := Ideal.Quotient.eq.mp h
  exact Ideal.mul_mem_mul
    (show x+y ∈ B by
      rw [show x+y=x-y+2*y by ring]
      exact B.add_mem hm (B.mul_mem_right _ hB)) hm

theorem mod_square_one {x : A} (hB : (2:A) ∈ B)
    (h : Ideal.Quotient.mk B x = 1) :
    Ideal.Quotient.mk (B^2) x ^ 2 = 1 := by
  simpa using same_mod_square (y:=1) hB (h.trans (map_one _).symm)

theorem mod_square_inj {B : Ideal (𝓞 L)} {u : 𝓞 L}
    (hB : (2:𝓞 L) ∈ B) (hu : Ideal.Quotient.mk B u=1)
    (hc : ∀ z ∈ B^2, (4:𝓞 L) ∣ u^2*z) {x y : 𝓞 L}
    (h : Ideal.Quotient.mk (B^2) x ^ 2 = Ideal.Quotient.mk (B^2) y ^ 2) :
    Ideal.Quotient.mk B x = Ideal.Quotient.mk B y := by
  rw [←map_pow,←map_pow,Ideal.Quotient.eq] at h
  have hd : (4:𝓞 L) ∣ (u*x)^2-(u*y)^2 := by
    rw [mul_pow,mul_pow,←mul_sub]
    exact hc _ h
  have hh : Ideal.Quotient.mk B (u*x) = Ideal.Quotient.mk B (u*y) :=
    Ideal.Quotient.eq.mpr (B.mem_of_dvd (half_integral hd) hB)
  rwa [map_mul,map_mul,hu,one_mul,one_mul] at hh

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.same_mod_square
#print axioms G5.AstraOnePlace.mod_square_inj

