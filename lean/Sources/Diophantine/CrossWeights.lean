import DotsCrossBall
import DotsCrossPlaces

/-! Norms and unit square classes of products of prime factors. -/
namespace DotsLift.CrossPrime.Ball
open scoped NumberTheorySymbols
set_option autoImplicit false
set_option maxHeartbeats 280000

variable {p : ℕ} [hp : Fact p.Prime]

theorem weighted (L : List ℕ) (hd : L.Nodup) (hl : ∀ j ∈ L, Nat.Prime j) :
    ‖(L.prod:ℚ_[p])‖ = if p ∈ L then ‖(p:ℚ_[p])‖ else 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hL := List.nodup_cons.mp hd
    rw [List.prod_cons,Nat.cast_mul,norm_mul,ih hL.2
      (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
    by_cases h : p = a
    · have hn : p ∉ L := by rw [h]; exact hL.1
      rw [ite_eq_right hn,ite_eq_left (List.mem_cons.mpr (.inl h)),← h,mul_one]
    have hu := (Padic.norm_natCast_eq_one_iff (p:=p) (n:=a)).mpr
      ((Nat.coprime_primes hp.out (hl a (by simp))).mpr h)
    simp only [hu,one_mul,List.mem_cons,h,false_or]

theorem val0 {x : ℚ_[p]} (h : ‖x‖ = 1) : Even x.valuation := by
  rw [val_eq (one_ne_zero : (1:ℚ_[p]) ≠ 0) (by simpa using h),Padic.valuation_one]
  exact Even.zero

theorem val1 {x : ℚ_[p]} (h : ‖x‖ = ‖(p:ℚ_[p])‖) : ¬ Even x.valuation := by
  have h0 : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [val_eq h0 h,Padic.valuation_p]
  norm_num [Int.even_iff]

theorem int_norm {z : ℤ} (h : J(z | p) ≠ 0) : ‖(z:ℚ_[p])‖ = 1 := by
  rw [Padic.norm_intCast_eq_one_iff,Int.isCoprime_iff_gcd_eq_one]
  by_contra hn
  exact h (jacobiSym.eq_zero_iff.mpr ⟨hp.out.ne_zero,hn⟩)

theorem int_nsq {z : ℤ} (h : J(z | p) = -1) : ¬ IsSquare (z:ℚ_[p]) := by
  have hz : z ≠ 0 := fun h0 => by
    rw [h0,jacobiSym.zero_left hp.out.one_lt] at h
    norm_num at h
  intro hs
  have hv : AtSquare p (z:ℚ) := by
    intro hp'
    simpa using hs
  have he := hv.symbol hp.out (by exact_mod_cast hz)
    (z:=1) (a:=z) (by simp) (by rw [h]; decide)
  rw [h] at he
  contradiction

theorem int_dvd {z : ℤ} (h : (p:ℤ) ∣ z) : ‖(z:ℚ_[p])‖ < 1 :=
  Padic.norm_intCast_lt_one_iff.mpr h

theorem int_sq {z : ℤ} (h2 : p ≠ 2) (h : J(z | p) = 1) :
    IsSquare (z:ℚ_[p]) := by
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp (ZMod.isSquare_of_jacobiSym_eq_one h)
  have hm : (p:ℤ) ∣ z - (a.val:ℤ)^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val,ha,sub_self]
  have hu := int_norm (p:=p) (z:=z) (by rw [h]; decide)
  have hs : ‖((a.val:ℚ_[p])^2)-(z:ℚ_[p])‖ < ‖(z:ℚ_[p])‖ := by
    rw [norm_sub_rev,hu]
    simpa using int_dvd hm
  have hsq := (odd_near h2 hs).2.2
  have h0 : (a.val:ℚ_[p])^2 ≠ 0 := (odd_near h2 hs).1
  simpa only [div_div_cancel₀ h0] using (IsSquare.sq (a.val:ℚ_[p])).div hsq

theorem dyad_square {x : ℕ} (h : x%8 = 1) :
    IsSquare (x:ℚ_[2]) ∧ ‖(x:ℚ_[2])‖ = 1 := by
  have hd : (2:ℤ)^3 ∣ (x:ℤ)-1 := by norm_num; omega
  have hx : ‖(x:ℚ_[2])-1‖ < rad 2 := by
    have hm := (Padic.norm_int_le_pow_iff_dvd (p:=2) ((x:ℤ)-1) 3).mpr hd
    push_cast at hm
    rw [two]
    exact hm.trans_lt (by norm_num)
  refine ⟨hensel hx,?_⟩
  simpa using (Padic.norm_eq_of_norm_sub_lt_right (z1:=(x:ℚ_[2])) (z2:=1)
    (by simpa using hx.trans_le (small 2)))

#print axioms weighted
#print axioms int_sq
#print axioms int_nsq
#print axioms dyad_square
end DotsLift.CrossPrime.Ball