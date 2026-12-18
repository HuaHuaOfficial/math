import DotsCrossBall
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
An elementary replacement for a local dimension citation. In the residue
field a nonconstant fractional linear map cannot send every nonsquare to a
nonzero square while missing the square 1. No character sum estimate is
needed, even at the smallest odd prime.
-/
namespace DotsLift.CrossPrime.Residue
set_option autoImplicit false
set_option maxHeartbeats 330000

section Finite
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {x y a b : F}

omit [Fintype F] [DecidableEq F] in
theorem nz (h : ¬ IsSquare x) : x ≠ 0 := fun he => h (he.symm ▸ IsSquare.zero)

theorem two_neg (h : ¬ IsSquare x) (k : ¬ IsSquare y) : IsSquare (x*y) := by
  apply (quadraticChar_one_iff_isSquare (mul_ne_zero (nz h) (nz k))).mp
  rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr h,
    quadraticChar_neg_one_iff_not_isSquare.mpr k]
  norm_num

omit [Fintype F] [DecidableEq F] in
theorem times_pos (h : ¬ IsSquare x) (k : IsSquare y) (hy : y ≠ 0) : ¬ IsSquare (x*y) :=
  fun hh => h (by simpa only [mul_div_cancel_right₀ _ hy] using hh.div k)

theorem mobius (ha : IsSquare a) (hb : IsSquare b) (hab : a ≠ b)
    (hx : ¬ IsSquare x) :
    ∃ z : F, ¬IsSquare z ∧ z ≠ a ∧ z ≠ b ∧ ¬IsSquare ((z-a)/(z-b)) := by
  classical
  by_contra hs
  let U := {z : F // ¬IsSquare z}
  have hl (z : U) : z.val ≠ a := fun h => z.property (h.symm ▸ ha)
  have hr (z : U) : z.val ≠ b := fun h => z.property (h.symm ▸ hb)
  have hh (z : U) : IsSquare ((z.val-a)/(z.val-b)) := by
    by_contra hn
    exact hs ⟨z.val,z.property,hl z,hr z,hn⟩
  let f : U → U := fun z => ⟨x*((z.val-a)/(z.val-b)),times_pos hx (hh z)
    (div_ne_zero (sub_ne_zero.mpr (hl z)) (sub_ne_zero.mpr (hr z)))⟩
  have hi : Function.Injective f := by
    intro z w h
    have he : (z.val-a)/(z.val-b) = (w.val-a)/(w.val-b) :=
      mul_left_cancel₀ (nz hx) (congrArg Subtype.val h)
    have ht := (div_eq_div_iff (sub_ne_zero.mpr (hr z)) (sub_ne_zero.mpr (hr w))).mp he
    apply Subtype.ext
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
    linear_combination ht
  obtain ⟨z,hz⟩ := (Finite.surjective_of_injective hi) (⟨x,hx⟩ : U)
  have he : (z.val-a)/(z.val-b) = 1 :=
    mul_left_cancel₀ (nz hx) ((congrArg Subtype.val hz).trans (mul_one x).symm)
  exact hab (sub_right_inj.mp ((div_eq_one_iff_eq (sub_ne_zero.mpr (hr z))).mp he))

end Finite

variable {p : ℕ} [hp : Fact p.Prime]

theorem shift {a x : ZMod p} (ha : a ≠ 0) (hx : ¬ IsSquare x) :
    ∃ z : ZMod p, ¬IsSquare z ∧ IsSquare (z-a) := by
  by_contra hs
  have h (m : ℕ) : IsSquare ((m:ZMod p)*a) := by
    induction m with
    | zero => simp
    | succ m ih =>
      by_contra hn
      exact hs ⟨_,hn,by rw [Nat.cast_succ,add_mul,one_mul,add_sub_cancel_right]; exact ih⟩
  exact hx (by simpa only [ZMod.natCast_zmod_val,div_mul_cancel₀ _ ha] using h (x/a).val)

theorem shift_right {a : ZMod p} (ha : ¬IsSquare a) :
    ∃ z : ZMod p, z ≠ 0 ∧ IsSquare z ∧ ¬IsSquare (z-a) := by
  by_contra hs
  have h (m : ℕ) : 1-(m:ZMod p)*a ≠ 0 ∧ IsSquare (1-(m:ZMod p)*a) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← sub_sub]
      refine ⟨sub_ne_zero.mpr (fun he => ha (he ▸ ih.2)),?_⟩
      by_contra hn
      exact hs ⟨_,ih.1,ih.2,hn⟩
  have he := (h (a⁻¹).val).1
  rw [ZMod.natCast_zmod_val,inv_mul_cancel₀ (nz ha),sub_self] at he
  exact he rfl

variable {u v : ℤ_[p]}

theorem small_iff (u : ℤ_[p]) : ‖(u:ℚ_[p])‖ < 1 ↔ PadicInt.toZMod u = 0 := by
  change ‖u‖ < 1 ↔ PadicInt.toZMod u = 0
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,← PadicInt.norm_lt_one_iff_dvd]

theorem unit_iff (u : ℤ_[p]) : ‖(u:ℚ_[p])‖ = 1 ↔ PadicInt.toZMod u ≠ 0 := by
  rw [← not_iff_not]
  simp only [ne_eq,not_not,← small_iff]
  exact ⟨fun h => lt_of_le_of_ne u.2 h,fun h => h.ne⟩

theorem square_iff (h2 : p ≠ 2) (hu : ‖(u:ℚ_[p])‖ = 1) :
    IsSquare (u:ℚ_[p]) ↔ IsSquare (PadicInt.toZMod u) := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp h
    have hn : ‖v‖ ≤ 1 := by
      rw [hv,norm_pow] at hu
      nlinarith [norm_nonneg v]
    have hsq : IsSquare u := by
      refine (isSquare_iff_exists_sq _).mpr ⟨⟨v,hn⟩,?_⟩
      apply PadicInt.ext
      exact hv
    exact hsq.map PadicInt.toZMod
  · intro h
    obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp h
    let v := (z.val:ℤ_[p])
    have he : PadicInt.toZMod (v^2-u) = 0 := by
      rw [map_sub,map_pow,hz,show PadicInt.toZMod v = z by
        unfold v
        rw [map_natCast,ZMod.natCast_zmod_val],sub_self]
    have hd : ‖(v:ℚ_[p])^2 - (u:ℚ_[p])‖ < 1 := by
      simpa only [PadicInt.coe_sub,PadicInt.coe_pow] using (small_iff (v^2-u)).mpr he
    have hq := Ball.odd_near (x:=(v:ℚ_[p])^2) (y:=(u:ℚ_[p])) h2 (by rw [hu]; exact hd)
    simpa only [div_div_cancel₀ hq.1] using (IsSquare.sq (v:ℚ_[p])).div hq.2.2

theorem pair {x y : ℚ_[p]} (h2 : p ≠ 2) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : ¬ IsSquare x) (k : ¬ IsSquare y) : IsSquare (x/y) := by
  let u : ℤ_[p] := ⟨x,hx.le⟩
  let v : ℤ_[p] := ⟨y,hy.le⟩
  have hs : IsSquare (x*y) := by
    have hm : ‖((u*v:ℤ_[p]):ℚ_[p])‖ = 1 := by
      rw [PadicInt.coe_mul,norm_mul]
      change ‖x‖*‖y‖ = 1
      rw [hx,hy,one_mul]
    apply (square_iff (u:=u*v) h2 hm).mpr
    rw [map_mul]
    exact two_neg (fun hu => h ((square_iff (u:=u) h2 hx).mpr hu))
      (fun hv => k ((square_iff (u:=v) h2 hy).mpr hv))
  have hy0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero : ‖y‖ ≠ 0)
  convert hs.div (IsSquare.sq y) using 1
  field_simp

#print axioms mobius
#print axioms shift
#print axioms shift_right
#print axioms square_iff
#print axioms pair
end DotsLift.CrossPrime.Residue