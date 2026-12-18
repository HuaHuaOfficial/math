import Mathlib

/-! Integral coordinates B,C in π=B+Cδ, and dyadic primary signs. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraPrimary
variable {r d n : ℕ} {a b B C : ℤ}

theorem eight_cast (hr : r%8=1) : (r:ZMod 8)=1 := by
  apply ZMod.val_injective
  rw [ZMod.val_natCast,hr]
  rfl

theorem eight_seven (hd : d%16=7) : (d:ZMod 8)=7 := by
  apply ZMod.val_injective
  rw [ZMod.val_natCast,show d%8=7 by omega]
  rfl

theorem even_pair (hd : d%16=7) (hr : r%8=1)
    (he : a^2+(d:ℤ)*b^2=4*(r:ℤ)^n) : (2:ℤ)∣a ∧ (2:ℤ)∣b := by
  have hh := congrArg (fun z : ℤ => (z:ZMod 8)) he
  push_cast at hh
  rw [eight_cast hr,eight_seven hd,one_pow,mul_one] at hh
  have h : ∀ x y : ZMod 8, x^2+7*y^2=4 →
      ZMod.castHom (by decide : 2∣8) (ZMod 2) x=0 ∧
      ZMod.castHom (by decide : 2∣8) (ZMod 2) y=0 := by decide
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h _ _ hh

theorem odd_pair (hd : d%16=7) (hr : r%8=1)
    (he : B^2+(d:ℤ)*C^2=(r:ℤ)^n) : ¬(2:ℤ)∣B ∧ (4:ℤ)∣C := by
  have hh := congrArg (fun z : ℤ => (z:ZMod 8)) he
  push_cast at hh
  rw [eight_cast hr,eight_seven hd,one_pow] at hh
  have h : ∀ x y : ZMod 8, x^2+7*y^2=1 →
      ZMod.castHom (by decide : 2∣8) (ZMod 2) x≠0 ∧
      ZMod.castHom (by decide : 4∣8) (ZMod 4) y=0 := by decide
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h _ _ hh

theorem nat_abs_eight (hb : b.natAbs%8=1 ∨ b.natAbs%8=7) :
    (b:ZMod 8)=1 ∨ (b:ZMod 8)= -1 := by
  have he : (b.natAbs:ZMod 8)=1 ∨ (b.natAbs:ZMod 8)= -1 := by
    rcases hb with h|h
    · exact .inl (eight_cast h)
    right
    apply ZMod.val_injective
    rw [ZMod.val_natCast,h]
    rfl
  rw [←Int.cast_natCast,Int.natCast_natAbs] at he
  rcases le_total 0 b with h|h
  · rwa [abs_of_nonneg h] at he
  rw [abs_of_nonpos h,Int.cast_neg] at he
  rcases he with h|h
  · exact .inr (neg_eq_iff_eq_neg.mp h)
  exact .inl (neg_injective h)

theorem det_odd (hb : ¬(2:ℤ)∣b) (hB : ¬(2:ℤ)∣B) (hC : (4:ℤ)∣C) :
    Odd (a*C-b*B) := by
  obtain ⟨u,hu⟩ := hC
  have hh : Even (a*C) := by rw [hu];exact ⟨a*2*u,by ring⟩
  exact hh.sub_odd ((Int.odd_iff.mpr (by omega : b%2=1)).mul
    (Int.odd_iff.mpr (by omega : B%2=1)))

end G5.AstraPrimary
#print axioms G5.AstraPrimary.even_pair
#print axioms G5.AstraPrimary.odd_pair
#print axioms G5.AstraPrimary.det_odd

