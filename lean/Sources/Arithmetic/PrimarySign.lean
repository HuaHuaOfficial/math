import AstraPrimaryModEight

/-! Recover a generator congruent to one modulo eight by choosing
    the sign of an arbitrary generator. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraPrimary
variable {d n r : ℕ} {a b B C : ℤ}
    {A : Type*} [CommRing A] [IsDomain A] [CharZero A] {δ ω x : A}

theorem choose_sign (ha : ¬(2:ℤ)∣a) (hb : b.natAbs%8=1 ∨ b.natAbs%8=7)
    (hc : (4:ℤ)∣C)
    (hD : (a*C-b*B).natAbs%8=1 ∨ (a*C-b*B).natAbs%8=7) :
    (8:ℤ)∣B-C-1 ∨ (8:ℤ)∣B-C+1 := by
  have he : (a:ZMod 8)*C=C := by
    obtain ⟨u,hu⟩ := hc
    obtain ⟨k,hk⟩ := Int.odd_iff.mpr (by omega : a%2=1)
    rw [hu,hk]
    push_cast
    have h8 : (8:ZMod 8)=0 := by decide
    linear_combination (k:ZMod 8)*u*h8
  have hh : (C:ZMod 8)+(C:ZMod 8)=0 := by
    obtain ⟨u,hu⟩ := hc
    rw [hu]
    push_cast
    have h8 : (8:ZMod 8)=0 := by decide
    linear_combination (u:ZMod 8)*h8
  have ht := nat_abs_eight hD
  push_cast at ht
  rw [he] at ht
  have hv : (((B-C-1:ℤ):ZMod 8)=0 ∨ ((B-C+1:ℤ):ZMod 8)=0) := by
    push_cast
    rcases nat_abs_eight hb with h|h
    · rw [h,one_mul] at ht
      rcases ht with u|u
      · right;linear_combination -u
      · left;linear_combination -u
    rw [h,neg_one_mul,sub_neg_eq_add] at ht
    rcases ht with u|u
    · left;linear_combination u-hh
    · right;linear_combination u-hh
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd] at hv
  exact_mod_cast hv

omit [IsDomain A] [CharZero A] in
theorem primary_sign (hw : 2*ω=1+δ) (hx : x=(B:A)+(C:A)*δ)
    (hc : (4:ℤ)∣C) (hb : (8:ℤ)∣B-C-1 ∨ (8:ℤ)∣B-C+1) :
    (8:A)∣x-1 ∨ (8:A)∣-x-1 := by
  obtain ⟨u,hu⟩ := hc
  obtain h|h := hb
  · obtain ⟨k,hk⟩ := h
    left
    have e := congrArg (fun z : ℤ => (z:A)) hk
    have c := congrArg (fun z : ℤ => (z:A)) hu
    push_cast at e c
    exact ⟨(k:A)+(u:A)*ω,by linear_combination hx+e+2*ω*c-(C:A)*hw⟩
  obtain ⟨k,hk⟩ := h
  right
  have e := congrArg (fun z : ℤ => (z:A)) hk
  have c := congrArg (fun z : ℤ => (z:A)) hu
  push_cast at e c
  exact ⟨-(k:A)-(u:A)*ω,by linear_combination -hx-e-2*ω*c+(C:A)*hw⟩

end G5.AstraPrimary
#print axioms G5.AstraPrimary.choose_sign
#print axioms G5.AstraPrimary.primary_sign

