import AstraOneDisk

/-! Recover a unit from its real coordinate and its residue modulo four. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical Topology

variable {η : ℤ_[2]ˣ →* Dyadic}

theorem digit_ratio (u v : ℤ_[2]ˣ) (n : ℕ) :
    digits n (u/v).val=1 ↔ digits n u.val=digits n v.val := by
  have he : digits n (u/v).val*digits n v.val=digits n u.val := by
    rw [←map_mul,←Units.val_mul,div_mul_cancel]
  exact ⟨fun h => by rw [←he,h,one_mul],fun h => (v.isUnit.map (digits n)).mul_right_cancel
    (by rw [he,h,one_mul])⟩

theorem digit_inverse (u : ℤ_[2]ˣ) : digits 2 (u⁻¹).val=digits 2 u.val := by
  apply (u.isUnit.map (digits 2)).mul_right_cancel
  rw [←map_mul,Units.inv_mul,map_one,←sq,←map_pow]
  exact (lower_unity (by decide : 2≤3) (unital_square u)).symm

theorem UnitDirection.level_iff (h : UnitDirection η) (u v : ℤ_[2]ˣ) (n : ℕ) :
    digits (n+2) u.val=digits (n+2) v.val ↔ digits 2 u.val=digits 2 v.val ∧
      shave n (η u)=shave n (η v) := by
  have hq : shave n (η u)=shave n (η v) ↔ shave n (η (u/v))=1 := by
    rw [map_div,map_div,div_eq_one]
  rw [←digit_ratio,←digit_ratio _ _ 2,hq,h.2.2]
  constructor
  · exact fun h => ⟨lower_unity (by omega) h,Or.inl h⟩
  rintro ⟨ha,hb|hb⟩
  · exact hb
  have hv : digits (n+2) (-(u/v).val)=1 := by rw [map_neg,hb,neg_neg]
  have he := lower_unity (by omega : 2≤n+2) hv
  rw [map_neg,ha] at he
  exact False.elim ((by decide : (-1:ZMod (2^2))≠1) he)

theorem UnitDirection.equal (h : UnitDirection η) {u v : ℤ_[2]ˣ}
    (hd : digits 2 u.val=digits 2 v.val) (he : η u=η v) : u=v := by
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have hk := (h.level_iff u v n).mpr ⟨hd,by rw [he]⟩
  exact (digit_ratio u v n).mp (lower_unity (by omega : n≤n+2)
    ((digit_ratio u v (n+2)).mpr hk))

theorem UnitDirection.neg (h : UnitDirection η) (u : ℤ_[2]ˣ) : η (-u)=η u := by
  have he : η (-1)=1 := by
    apply Multiplicative.toAdd.injective
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    change digits n (η (-1)).toAdd=digits n 0
    rw [map_zero]
    have hk : shave n (η (-1))=1 := (h.2.2 _ n).mpr (Or.inr (by
      rw [Units.val_neg,Units.val_one,map_neg,map_one]))
    exact congrArg Multiplicative.toAdd hk
  rw [←neg_one_mul u,map_mul,he,one_mul]

theorem UnitDirection.signed_unit (h : UnitDirection η) (u : ℤ_[2]ˣ) (y : Dyadic) :
    ∃! v : ℤ_[2]ˣ, digits 2 v.val=digits 2 u.val ∧ η v=y := by
  obtain ⟨w,hw⟩ := h.2.1 y
  have he : digits 2 w.val=digits 2 u.val ∨ digits 2 (-w).val=digits 2 u.val := by
    rw [Units.val_neg,map_neg]
    rcases sign_two w with ha|ha <;> rcases sign_two u with hb|hb
    · exact Or.inl (ha.trans hb.symm)
    · rw [map_neg,neg_eq_iff_eq_neg] at hb
      exact Or.inr (by rw [ha,hb])
    · rw [map_neg] at ha
      exact Or.inr (ha.trans hb.symm)
    rw [map_neg,neg_eq_iff_eq_neg] at ha hb
    exact Or.inl (ha.trans hb.symm)
  rcases he with e|e
  · exact ⟨w,⟨e,hw⟩,fun z hz => h.equal (hz.1.trans e.symm) (hz.2.trans hw.symm)⟩
  have hh := (h.neg w).trans hw
  exact ⟨-w,⟨e,hh⟩,fun z hz => h.equal (hz.1.trans e.symm) (hz.2.trans hh.symm)⟩

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.UnitDirection.level_iff
#print axioms G5.AstraOnePlace.UnitDirection.signed_unit
