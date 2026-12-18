import Mathlib

/-! A root of unity in the unit residue class modulo four in ℤ₂
    is one. The odd part follows by the geometric sum. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraTame
open scoped Classical
variable {x : ℤ_[2]} {n : ℕ}

theorem unit_odd (hx : PadicInt.toZModPow 2 x=1)
    (hn : Odd n) (he : x^n=1) : x=1 := by
  have hs : ∑ i ∈ Finset.range n, x^i ≠ 0 := by
    intro hh
    have hf := congrArg (PadicInt.toZModPow 2) hh
    simp only [map_sum,map_pow,hx,one_pow,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_one,map_zero,ZMod.natCast_eq_zero_iff] at hf
    obtain ⟨b,hb⟩ := hn
    norm_num at hf
    omega
  have h := geom_sum_mul x n
  rw [he,sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hs)

theorem unit_torsion (hx : PadicInt.toZModPow 2 x=1)
    (hn : 0<n) (he : x^n=1) : x=1 := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases Nat.even_or_odd n with h|h
    · obtain ⟨b,hb⟩ := h
      have e : (x^2)^b=1 := by rw [←pow_mul,two_mul,←hb,he]
      have eq := ih b (by omega) (by rw [map_pow,hx,one_pow]) (by omega) e
      rcases sq_eq_one_iff.mp eq with h'|h'
      · exact h'
      rw [h',map_neg,map_one] at hx
      exact False.elim ((by decide : (-1:ZMod (2^2))≠1) hx)
    exact unit_odd hx h he

end G5.AstraTame
#print axioms G5.AstraTame.unit_torsion

