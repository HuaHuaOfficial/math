import ReceiverConductor

/-! The quotient of the local ratio modulo 2^(n+2) by signs
is exactly the n-th cyclic layer, with no unspecified index. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical

abbrev red (n : ℕ) : ℤ_[2] →+* ZMod (2^n) := PadicInt.toZModPow n
abbrev redU (n : ℕ) : ℤ_[2]ˣ →* (ZMod (2^n))ˣ := Units.map (red n).toMonoidHom

theorem red_zero (n : ℕ) (x : ℤ_[2]) : red n x = 0 ↔ (2:ℤ_[2])^n ∣ x := by
  rw [red,← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,Nat.cast_ofNat]

theorem red_onto (n : ℕ) : Function.Surjective (red n) := by
  intro u
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective u
  exact ⟨m,map_intCast _ _⟩

theorem red_compat {n m : ℕ} (h : n ≤ m) (x : ℤ_[2]) :
    ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2^n)) (red m x) = red n x := by
  obtain ⟨u,hu⟩ := ZMod.intCast_surjective (red m x)
  rw [← hu,map_intCast,← map_intCast (red n),← sub_eq_zero,← map_sub,red_zero]
  apply dvd_trans (pow_dvd_pow _ h)
  rw [← red_zero,map_sub,map_intCast,hu,sub_self]

theorem unit_at_top {n : ℕ} {x : ℤ_[2]} (hn : 1 ≤ n) (hu : IsUnit (red n x)) : IsUnit x := by
  have h := hu.map (ZMod.castHom (pow_dvd_pow 2 hn) (ZMod (2^1)))
  rw [red_compat hn] at h
  obtain ⟨v,hv⟩ := h.exists_right_inv
  apply odd_unit
  rw [even_iff,map_sub,map_one,sub_eq_zero]
  exact (by decide : ∀ a b : ZMod 2, a*b=1 → a=1) _ _ hv

theorem redU_onto {n : ℕ} (hn : 1≤n) : Function.Surjective (redU n) := by
  intro a
  obtain ⟨v,hv⟩ := red_onto n a
  have hu := unit_at_top hn (x:=v) (hv.symm ▸ a.isUnit)
  exact ⟨hu.unit,Units.ext hv⟩

theorem kernel (n : ℕ) (x : ℤ_[2]ˣ) :
    red n (log4 x) = 0 ↔ redU (n+2) x=1 ∨ redU (n+2) x= -1 := by
  rw [red_zero,log4_layer,← red_zero,← red_zero,map_sub,map_add,map_one,sub_eq_zero,
    ← sub_neg_eq_add,sub_eq_zero]
  apply or_congr <;> constructor <;> intro h
  · exact Units.ext h
  · exact congrArg Units.val h
  · exact Units.ext h
  · exact congrArg Units.val h

def digit (n : ℕ) (t : (ZMod (2^(n+2)))ˣ) : ZMod (2^n) :=
  red n (log4 ((redU_onto (show 1≤n+2 by omega) t).choose))

theorem digit_red (n : ℕ) (x : ℤ_[2]ˣ) : digit n (redU (n+2) x)=red n (log4 x) := by
  let h := redU_onto (show 1≤n+2 by omega) (redU (n+2) x)
  have he : red n (log4 (h.choose*x⁻¹))=0 := by
    rw [kernel,map_mul,map_inv,h.choose_spec,mul_inv_cancel]
    exact Or.inl rfl
  rw [log4_mul,log4_inv,map_add,map_neg,← sub_eq_add_neg,sub_eq_zero] at he
  exact he

theorem digit_mul (n : ℕ) (x y : (ZMod (2^(n+2)))ˣ) :
    digit n (x*y)=digit n x+digit n y := by
  obtain ⟨a,rfl⟩ := redU_onto (by omega : 1≤n+2) x
  obtain ⟨b,rfl⟩ := redU_onto (by omega : 1≤n+2) y
  rw [← map_mul,digit_red,digit_red,digit_red,log4_mul,map_add]

theorem digit_kernel (n : ℕ) (x : (ZMod (2^(n+2)))ˣ) :
    digit n x=0 ↔ x=1 ∨ x= -1 := by
  obtain ⟨a,rfl⟩ := redU_onto (by omega : 1≤n+2) x
  rw [digit_red,kernel]

theorem digit_onto (n : ℕ) : Function.Surjective (digit n) := by
  let u : ℤ_[2]ˣ := (odd_unit (u:=5) ⟨2,by ring⟩).unit
  have hu : IsUnit (log4 u) := by
    apply unit_at_top (n:=1) (by decide)
    apply (show ∀ z : ZMod 2, z ≠ 0 → IsUnit z from fun _ h => isUnit_iff_ne_zero.mpr h)
    rw [Ne,kernel,not_or]
    constructor <;> intro he <;> apply_fun Units.val at he <;>
      change red 3 5 = _ at he <;> rw [map_ofNat] at he
    · exact (by decide : (5:ZMod 8) ≠ 1) he
    · exact (by decide : (5:ZMod 8) ≠ -1) he
  intro t
  obtain ⟨a,ha⟩ := ((hu.map (red n)).dvd : red n (log4 u) ∣ t)
  refine ⟨redU (n+2) (u^a.val),?_⟩
  have hp (j : ℕ) : log4 (u^j) = log4 u*j := by
    induction j with
    | zero => rw [pow_zero,Nat.cast_zero,mul_zero]; exact (log4_spec _).trivial_iff.mpr (by simp)
    | succ j ih => rw [pow_succ,log4_mul,ih,Nat.cast_succ,mul_add,mul_one]
  rw [digit_red,hp,map_mul,map_natCast,ZMod.natCast_zmod_val,← ha]

end DotsCurve.Center.Receiver.CM.Dyadic
#print axioms DotsCurve.Center.Receiver.CM.Dyadic.digit_kernel
#print axioms DotsCurve.Center.Receiver.CM.Dyadic.digit_mul
#print axioms DotsCurve.Center.Receiver.CM.Dyadic.digit_onto