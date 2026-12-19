import ReciprocalSums.ComplexMultiplication.CMGenerator

/-! Choose either sign of the second coefficient so that the
ordinary Jacobi comparison has a nonzero denominator and numerator. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CMCharacters
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule ReciprocalSums.OnePlace
open scoped Classical

variable {q h d : ℕ} {A B a b : ℤ} {t : ℤ_[2]} [hq : Fact q.Prime]

theorem allow_sign (ho : ¬q∣2) (hA : ¬(q:ℤ)∣A) (a B : ℤ) :
    ¬(q:ℤ)∣A-a*B ∨ ¬(q:ℤ)∣A-a*(-B) := by
  by_cases ht : (q:ℤ)∣A-a*B
  · right
    intro ht'
    have he : (q:ℤ)∣2*A := by
      rw [show 2*A=(A-a*B)+(A-a*(-B)) by ring]
      exact dvd_add ht ht'
    have h₂ : (q:ℤ)∣2 := ((Nat.prime_iff_prime_int.mp hq.out).dvd_or_dvd he).resolve_right hA
    exact ho (Int.natCast_dvd_natCast.mp h₂)
  exact Or.inl ht

theorem choose_sign (ho : ¬q∣2) (hA : ¬(q:ℤ)∣A) (hB : ¬(q:ℤ)∣B)
    (hc : IsCoprime A B)
    (hx : A^2+(d:ℤ)*B^2=(q:ℤ)^h) (ht : t^2= -(d:ℤ_[2])) (a : ℤ) :
    ∃ (C : ℤ) (t' : ℤ_[2]), A+B*t=(A:ℤ_[2])+C*t' ∧
      t'^2= -(d:ℤ_[2]) ∧ IsCoprime A C ∧ A^2+(d:ℤ)*C^2=(q:ℤ)^h ∧
      ¬(q:ℤ)∣C ∧ ¬(q:ℤ)∣A-a*C := by
  rcases allow_sign ho hA a B with h₁|h₂
  · exact ⟨B,t,rfl,ht,hc,hx,hB,h₁⟩
  refine ⟨-B,-t,by rw [Int.cast_neg,neg_mul_neg],by rw [neg_sq,ht],?_,
    by rw [neg_sq,hx],by simpa using hB,h₂⟩
  obtain ⟨e,f,he⟩ := hc
  exact ⟨e,-f,by rw [neg_mul_neg,he]⟩

end ReciprocalSums.CMCharacters
