import Mathlib

/-! Algebra behind the two reciprocal-symbol computations.
    The odd exponents can both equal the order of the ideal class group. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraPrimary
variable {k : Type*} [Field k] {r a b B C d : k} {n : ℕ}

theorem odd_square (hn : Odd n) (h : IsSquare (r^n)) : IsSquare r := by
  by_cases hr : r=0
  · rw [hr];exact ⟨0,by ring⟩
  obtain ⟨m,rfl⟩ := hn
  obtain ⟨x,hx⟩ := h
  refine ⟨x/r^m,?_⟩
  rw [div_mul_div_comm,←hx,pow_succ,pow_mul',sq,mul_comm, mul_div_cancel_right₀ _
    (mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ hr))]

theorem mixed_square (hn : Odd n) (h2 : (2:k)≠0) (hx : B≠0)
    (h : (2:k)^(n+2)*B^2=a^2*r^n) : IsSquare (2*r) := by
  apply odd_square hn
  refine ⟨a*r^n/(2*B),?_⟩
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero (mul_ne_zero h2 hx) (mul_ne_zero h2 hx)),
    mul_pow]
  rw [pow_add] at h
  linear_combination r^n*h

theorem determinant_square (hn : Odd n) (h2 : (2:k)≠0)
    (ha : a^2+d*b^2=2^(n+2)) (hB : B^2+d*C^2=r^n)
    (hr : r≠0) (hz : a*C-b*B=0) : IsSquare (2*r) := by
  by_cases hx : B=0
  · have hc : C≠0 := by
      intro hh
      apply pow_ne_zero n hr
      rw [← hB,hx,hh]
      ring
    apply mixed_square (a:=b) hn h2 hc
    rw [←ha,←hB]
    linear_combination (a*C+b*B)*hz
  apply mixed_square (a:=a) hn h2 hx
  rw [←ha,←hB]
  linear_combination -d*(a*C+b*B)*hz

end G5.AstraPrimary
#print axioms G5.AstraPrimary.odd_square
#print axioms G5.AstraPrimary.determinant_square

