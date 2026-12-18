import Mathlib

/-! A dimension-two argument for trace variation. In a group of
    unipotent two-by-two matrices all pairs commute. -/
set_option autoImplicit false
namespace G5.AstraTate
open Matrix
abbrev Two (k : Type*) := Matrix (Fin 2) (Fin 2) k
variable {k : Type*} [Field k] {a b c d e f : k}

theorem nil_pair (ha : a^2+b*c=0) (hb : d^2+e*f=0) (hc : 2*a*d+b*f+c*e=0) :
    b*f=c*e ∧ a*e=b*d ∧ c*d=a*f := by
  have h : (b*f-c*e)^2=0 := by
    linear_combination (b*f+c*e-2*a*d)*hc + 4*d^2*ha - 4*b*c*hb
  have h' : (a*e-b*d)^2=0 := by
    linear_combination e^2*ha + b^2*hb - b*e*hc
  have h'' : (c*d-a*f)^2=0 := by
    linear_combination f^2*ha + c^2*hb - c*f*hc
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h),sub_eq_zero.mp (sq_eq_zero_iff.mp h'),
    sub_eq_zero.mp (sq_eq_zero_iff.mp h'')⟩

theorem two_trace (A : Two k) : A.trace=A 0 0+A 1 1 := by
  simp [Matrix.trace,Fin.sum_univ_two]

theorem nil_det {A : Two k} (ha : A.det=1) (hta : A.trace=2) :
    A 1 1 = 2-A 0 0 ∧ (A 0 0 - 1)^2 + A 0 1 * A 1 0=0 := by
  rw [two_trace] at hta
  rw [Matrix.det_fin_two] at ha
  exact ⟨by linear_combination hta,by linear_combination A 0 0*hta-ha⟩

theorem unipotents_commute (A B : Two k) (ha : A.det=1) (hb : B.det=1)
    (hta : A.trace=2) (htb : B.trace=2) (ht : (A*B).trace=2) : A*B=B*A := by
  obtain ⟨a₁,a₂⟩ := nil_det ha hta
  obtain ⟨b₁,b₂⟩ := nil_det hb htb
  have h : 2*(A 0 0-1)*(B 0 0-1)+A 0 1*B 1 0+A 1 0*B 0 1=0 := by
    simp only [two_trace,Matrix.mul_apply,Fin.sum_univ_two,a₁,b₁] at ht
    linear_combination ht
  obtain ⟨h₀,h₁,h₂⟩ := nil_pair a₂ b₂ h
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,a₁,b₁]
  · linear_combination h₀
  · linear_combination 2*h₁
  · linear_combination 2*h₂
  · linear_combination -h₀

end G5.AstraTate
#print axioms G5.AstraTate.unipotents_commute

