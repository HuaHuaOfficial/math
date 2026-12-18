import AstraOneCoordinate

/-! The image of a normalized switch in the real cyclotomic units.
Squaring an odd unit starts in 1+8 Z₂, with equality of valuations
for a unit that is 5 modulo 8. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open AstraTate Ideal
open scoped Classical

theorem digit_equal {x y : ℤ_[2]} {n : ℕ} :
    digits n x=digits n y ↔ (2:ℤ_[2])^n ∣ x-y := by
  rw [←sub_eq_zero,←map_sub,←RingHom.mem_ker,PadicInt.ker_toZModPow,mem_span_singleton]
  norm_num

theorem unital_square (u : ℤ_[2]ˣ) : digits 3 (u.val^2)=1 := by
  have h : ∀ x : ZMod (2^3), ∀ y : ZMod (2^3), x*y=1 → x^2=1 := by decide
  rw [map_pow]
  exact h _ (digits 3 (u⁻¹).val) (by rw [←map_mul,Units.mul_inv,map_one])

theorem step_square {n : ℕ} {x a : ℤ_[2]} (h : x=1+2^(n+3)*a) :
    x^2=1+2^(n+1+3)*(a*(1+2^(n+2)*a)) := by
  rw [h]
  ring

theorem square_power (u : ℤ_[2]ˣ) (n : ℕ) :
    digits (n+3) ((u.val^2)^(2^n:ℕ))=1 := by
  rw [←map_one (digits (n+3)),digit_equal]
  induction n with
  | zero =>
    rw [pow_zero,pow_one]
    exact digit_equal.mp ((unital_square u).trans (map_one _).symm)
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    rw [pow_succ (2:ℕ) n,pow_mul]
    exact ⟨a*(1+2^(n+2)*a),sub_eq_iff_eq_add'.mpr (step_square (sub_eq_iff_eq_add'.mp ha))⟩

theorem switch_factor {u : ℤ_[2]} (h : digits 3 u=5) (n : ℕ) :
    ∃ a : ℤ_[2], IsUnit a ∧ (u^2)^(2^n:ℕ)=1+2^(n+3)*a := by
  induction n with
  | zero =>
    obtain ⟨b,hb⟩ := digit_equal.mp (h.trans (map_ofNat (digits 3) 5).symm)
    refine ⟨1+2*(1+5*b+4*b^2),unit_digit ?_,?_⟩
    · rw [map_add,map_one,map_mul,map_ofNat,show (2:ZMod (2^1))=0 by decide,zero_mul,add_zero]
    have he : u=5+2^3*b := by linear_combination hb
    rw [he,pow_zero,pow_one]
    ring
  | succ n ih =>
    obtain ⟨a,ha,he⟩ := ih
    refine ⟨a*(1+2^(n+2)*a),ha.mul (unit_digit ?_),?_⟩
    · rw [map_add,map_one,map_mul,map_pow,map_ofNat,show (2:ZMod (2^1))=0 by decide,
        zero_pow (by omega),zero_mul,add_zero]
    rw [pow_succ (2:ℕ) n,pow_mul,step_square he]

theorem switch_order_step {u : ℤ_[2]} (h : digits 3 u=5) (n : ℕ) :
    digits (n+1+3) ((u^2)^(2^n:ℕ))≠1 := by
  obtain ⟨a,ha,he⟩ := switch_factor h n
  rw [he]
  intro hh
  have hd := digit_equal.mp (hh.trans (map_one _).symm)
  rw [add_sub_cancel_left,show n+1+3=n+3+1 by omega,pow_succ] at hd
  have ht : (2:ℤ_[2])∣a :=
    (mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num : (2:ℤ_[2])≠0))).mp hd
  have hf : IsUnit (2:ℤ_[2]) := isUnit_of_dvd_unit ht ha
  have hn := hf.map (digits 1)
  rw [map_ofNat,show (2:ZMod (2^1))=0 by decide] at hn
  exact not_isUnit_zero hn

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.square_power
#print axioms G5.AstraOnePlace.switch_order_step

