import ReciprocalSums.ComplexMultiplication.CMNormBits

/-! Reading the square of the chosen principal generator modulo 16.
The norm condition makes the result independent of both orientations. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CMCharacters
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule ReciprocalSums.OnePlace
open scoped Classical

abbrev down8 := ZMod.castHom (by decide : (2:ℕ)^3∣2^4) (ZMod (2^3))

set_option maxHeartbeats 2000000 in
theorem cross_term {x y a t : ZMod (2^4)} (ht : t^2=a^2)
    (h : down8 (x^2-y^2)=1 ∨ down8 (x^2-y^2)= -1) :
    (x+y*t)^2=(x-a*y)^2 := by
  have h₀ : ∀ u v : ZMod (2^4), down8 (u^2-v^2)=1 ∨ down8 (u^2-v^2)= -1 →
      2*u*v=0 ∨ 2*u*v=8 := by decide
  have h₁ : ∀ u v : ZMod (2^4), u^2=v^2 → 8*(u+v)=0 := by decide
  have ha : 2*x*y*(t+a)=0 := by
    rcases h₀ x y h with hv | hv
    · rw [hv,zero_mul]
    rw [hv,h₁ t a ht]
  linear_combination ha + y^2*ht

variable {q h d : ℕ} {A B a b : ℤ} {t : ℤ_[2]}

theorem odd_norm_residue (hm : d%16=7)
    (hx : A^2+(d:ℤ)*B^2=(q:ℤ)^h) (hh : Odd h) (h3 : Signed q 3) :
    down8 ((A:ZMod (2^4))^2-(B:ZMod (2^4))^2)=1 ∨
      down8 ((A:ZMod (2^4))^2-(B:ZMod (2^4))^2)= -1 := by
  have hd : (d:ZMod (2^3))= -1 := by
    rw [show (-1:ZMod (2^3))=(7:ℕ) from by decide,ZMod.natCast_eq_natCast_iff]
    change d%8=7%8
    omega
  have he := congrArg (fun z : ℤ => (z : ZMod (2^3))) hx
  push_cast at he
  rw [hd,neg_one_mul,←sub_eq_add_neg] at he
  rw [map_sub,map_pow,map_pow,map_intCast,map_intCast,he]
  rcases h3 with hs | hs
  · exact Or.inl (by rw [hs,one_pow])
  exact Or.inr (by rw [hs,odd_power (by simp) hh])

theorem root_square (ht : t^2= -(d:ℤ_[2]))
    (ha : a^2-2*b^2= -(d:ℤ)) (hb : b ≡ 0 [ZMOD 4]) :
    (digits 4 t)^2=(a:ZMod (2^4))^2 := by
  have hb' : (4:ℤ)∣b := by simpa using (Int.modEq_zero_iff_dvd.mp hb)
  obtain ⟨k,hk⟩ := hb'
  subst b
  have he := congrArg (fun z : ℤ => (z : ZMod (2^4))) ha
  push_cast at he
  rw [←map_pow,ht,map_neg,map_natCast,←he]
  have hz : (32:ZMod (2^4))=0 := by decide
  linear_combination -((k:ZMod (2^4))^2)*hz

theorem square_generator (hm : d%16=7)
    (hx : A^2+(d:ℤ)*B^2=(q:ℤ)^h) (hh : Odd h) (h3 : Signed q 3)
    (ht : t^2= -(d:ℤ_[2]))
    (ha : a^2-2*b^2= -(d:ℤ)) (hb : b ≡ 0 [ZMOD 4]) :
    (digits 4 ((A:ℤ_[2])+B*t))^2=((A-a*B:ℤ):ZMod 16)^2 := by
  rw [map_add,map_mul,map_intCast,map_intCast,Int.cast_sub,Int.cast_mul]
  exact cross_term (root_square ht ha hb) (odd_norm_residue hm hx hh h3)

end ReciprocalSums.CMCharacters
