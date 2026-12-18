import AstraOneRealLevel

/-! Squaring removes exactly the sign in the finite real unit level.
The conductor shift is n+2 on units and n+3 after squaring. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical

theorem digit_unity {u : ℤ_[2]} {n : ℕ} :
    digits n u=1 ↔ (2:ℤ_[2])^n ∣ u-1 := by
  rw [←map_one (digits n),digit_equal]

theorem lower_unity {u : ℤ_[2]} {m n : ℕ} (hm : m≤n)
    (hu : digits n u=1) : digits m u=1 :=
  digit_unity.mpr ((pow_dvd_pow _ hm).trans (digit_unity.mp hu))

theorem shifted_unit {u : ℤ_[2]} (hu : digits 2 u=1) :
    ∃ a : ℤ_[2], IsUnit a ∧ u+1=2*a := by
  obtain ⟨b,hb⟩ := digit_unity.mp hu
  refine ⟨1+2*b,unit_digit ?_,by linear_combination hb⟩
  rw [map_add,map_one,map_mul,map_ofNat,show (2:ZMod (2^1))=0 by decide,zero_mul,add_zero]

theorem shifted_iff {u : ℤ_[2]} (hu : digits 2 u=1) (n : ℕ) :
    digits (n+3) (u^2)=1 ↔ digits (n+2) u=1 := by
  obtain ⟨a,ha,he⟩ := shifted_unit hu
  rw [digit_unity,digit_unity,show u^2-1=(u+1)*(u-1) by ring,he,mul_assoc,
    show n+3=n+2+1 by omega,pow_succ',mul_dvd_mul_iff_left (by norm_num : (2:ℤ_[2])≠0)]
  constructor
  · intro h
    obtain ⟨b,rfl⟩ := ha
    simpa only [←mul_assoc,Units.inv_mul,one_mul] using dvd_mul_of_dvd_right h (b⁻¹).val
  exact fun h => dvd_mul_of_dvd_right h _

theorem sign_two (u : ℤ_[2]ˣ) : digits 2 u.val=1 ∨ digits 2 (-u.val)=1 := by
  rw [map_neg]
  have h : ∀ x y : ZMod (2^2), x*y=1 → x=1 ∨ -x=1 := by decide
  exact h _ (digits 2 (u⁻¹).val) (by rw [←map_mul,Units.mul_inv,map_one])

theorem sign_iff (u : ℤ_[2]ˣ) (n : ℕ) :
    digits (n+3) (u.val^2)=1 ↔ digits (n+2) u.val=1 ∨ digits (n+2) u.val= -1 := by
  rw [←neg_eq_iff_eq_neg,←map_neg]
  constructor
  · intro h
    rcases sign_two u with hu|hu
    · exact Or.inl ((shifted_iff hu n).mp h)
    exact Or.inr ((shifted_iff hu n).mp (by rw [neg_sq,h]))
  rintro (h|h)
  · exact (shifted_iff (lower_unity (by omega : 2≤n+2) h) n).mpr h
  rw [←neg_sq]
  exact (shifted_iff (lower_unity (by omega : 2≤n+2) h) n).mpr h

theorem realLevel_sign (g : GI) (n : ℕ) :
    realLevel n g=1 ↔ digits (n+2) (cyc g).val=1 ∨ digits (n+2) (cyc g).val= -1 := by
  rw [←sign_iff,←realLevel_val]
  exact ⟨fun h => by rw [h,Units.val_one],fun h => Units.ext h⟩

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.shifted_iff
#print axioms G5.AstraOnePlace.realLevel_sign
