import ReciprocalSums.ComplexMultiplication.CMRatio

/-! The two lowest bits of a norm-one ratio. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CMCharacters
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule ReciprocalSums.OnePlace
open scoped Classical

variable {q h : ℕ} {u v : ℤ_[2]ˣ}

theorem signed_mod8 (q : ℕ) : Signed q 3 ↔ q%8=1 ∨ q%8=7 := by
  have hh : (-1:ZMod (2^3))=(7:ℕ) := by decide
  rw [Signed,hh,←Nat.cast_one (R:=ZMod (2^3)),
    ZMod.natCast_eq_natCast_iff,ZMod.natCast_eq_natCast_iff]
  rfl

theorem sq_mod16 (hs : Signed q 3) : (q:ZMod (2^4))^2=1 := by
  let f := ZMod.castHom (by decide : 2^3∣2^4) (ZMod (2^3))
  have he : ∀ x : ZMod (2^4), f x=1 ∨ f x= -1 → x^2=1 := by
    dsimp only [f]
    decide
  apply he
  rw [map_natCast]
  exact hs

theorem odd_power {R : Type*} [Monoid R] {y : R} (hy : y^2=1) (hh : Odd h) :
    y^h=y := by
  obtain ⟨n,hn⟩ := hh
  rw [hn,pow_succ,pow_mul,hy,one_pow,one_mul]

theorem ratio_low (hn : u.val*v.val=(q:ℤ_[2])^h) (hh : Odd h) (hq : Odd q) :
    digits 3 (u/v).val=(q:ZMod (2^3)) := by
  have he : (q:ZMod (2^3))^2=1 := by
    obtain ⟨a,ha⟩ := hq
    rw [ha,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    exact (by decide : ∀ x : ZMod (2^3), (2*x+1)^2=1) _
  have ht : digits 3 (v⁻¹).val=digits 3 v.val := by
    apply (v.isUnit.map (digits 3)).mul_right_cancel
    rw [←map_mul,Units.inv_mul,map_one,←sq,←map_pow,unital_square]
  rw [div_eq_mul_inv,Units.val_mul,map_mul,ht,←map_mul,hn,map_pow,map_natCast,odd_power he hh]

theorem ratio_square16 (hn : u.val*v.val=(q:ℤ_[2])^h) (hh : Odd h)
    (hs : Signed q 3) :
    (digits 4 u.val)^2=digits 4 (u/v).val * (q:ZMod (2^4)) := by
  have he : u.val^2=(u/v).val*(q:ℤ_[2])^h := by
    rw [←hn,←Units.val_mul,←Units.val_mul,←Units.val_pow_eq_pow_val]
    exact congrArg Units.val (by rw [sq,mul_comm u v,←mul_assoc,div_mul_cancel])
  rw [←map_pow,he,map_mul,map_pow,map_natCast,odd_power (sq_mod16 hs) hh]

theorem ratio_high (hn : u.val*v.val=(q:ℤ_[2])^h) (hh : Odd h) (hq : Odd q)
    (hs : Signed q 3 → ((digits 4 u.val)^2=1 ↔ ¬Signed q 4)) :
    ¬(digits 4 (u/v).val=1 ∨ digits 4 (u/v).val= -1) := by
  intro he
  have h3 : Signed q 3 := by
    rw [Signed,←ratio_low hn hh hq]
    rcases he with h|h
    · exact Or.inl (lower_unity (by decide) h)
    have hv : digits 4 (-(u/v).val)=1 := by rw [map_neg,h,neg_neg]
    have ht := lower_unity (by decide : 3≤4) hv
    rw [map_neg,neg_eq_iff_eq_neg] at ht
    exact Or.inr ht
  have heq := ratio_square16 hn hh h3
  have h₄ : (digits 4 u.val)^2=1 ↔ Signed q 4 := by
    have hl : ∀ a b c : ZMod (2^4), a^2=b*c → b=1 ∨ b= -1 →
        (a^2=1 ↔ c=1 ∨ c= -1) := by
      intro a b c h e
      have hne := (by decide : ∀ x : ZMod (2^4), x^2 ≠ -1) a
      rw [h] at hne ⊢
      rcases e with e|e <;> simp only [e,neg_mul,one_mul] at hne ⊢
      · exact ⟨Or.inl,fun ht => ht.resolve_right hne⟩
      rw [neg_eq_iff_eq_neg]
      exact ⟨Or.inr,fun ht => ht.resolve_left (by simpa using hne)⟩
    exact hl _ _ _ heq he
  exact not_iff_self ((hs h3).symm.trans h₄)

end ReciprocalSums.CMCharacters
