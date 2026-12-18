import Mathlib

/-! CP141. Elementary horizontal division, I.  A transversal modulo
(π,t) makes π regular modulo (L,Pₙ), even if 2 is ramified and Pₙ is
not itself Eisenstein over the chosen coefficient DVR.  No division
inside a rationalized coefficient ring occurs in this argument. -/
namespace DotsCurve.Horizontal
variable {R : Type*} [CommRing R] {π t L P x : R}

def test (t : R) (n : ℕ) := (1+t)^(2^n) + 1

def belongs (P L x : R) : Prop := ∃ a b, x = P*a + L*b

structure Transverse (π t L : R) : Prop where
  prime : Prime π
  above : π ∣ 2
  ram : ∃ e : ℕ, (2:R) ∣ π^e
  param : ¬π ∣ t
  divisor : ¬π ∣ L
  regular : ∀ y, belongs π t (L*y) → belongs π t y

theorem succ_test (t : R) (n : ℕ) :
    test t (n+1) = test t n * (test t n - 2) + 2 := by
  unfold test
  rw [pow_succ,pow_mul]
  ring

theorem test_nested (t : R) {i j : ℕ} (h : i < j) :
    ∃ c, test t j = test t i * c + 2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [succ_test]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|h'
    · exact ⟨_,rfl⟩
    obtain ⟨c,hc⟩ := ih h'
    refine ⟨test t j * c,?_⟩
    rw [hc]
    ring

theorem test_residue (h : π ∣ 2) (t : R) (n : ℕ) :
    ∃ c, test t n = t^(2^n) + π*c := by
  obtain ⟨a,ha⟩ := h
  induction n with
  | zero =>
    refine ⟨a,?_⟩
    rw [←ha]
    simp only [test,pow_zero,pow_one]
    ring
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c * test t n + t^(2^n) * c - a * test t n + a,?_⟩
    rw [succ_test,pow_succ,pow_mul,hc,ha]
    ring

namespace Transverse
variable (h : Transverse π t L)
include h

theorem regularParam (h₁ : belongs π L (t*x)) : belongs π L x := by
  obtain ⟨a,b,hab⟩ := h₁
  obtain ⟨u,v,hb⟩ := h.regular b ⟨-a,x,by linear_combination -hab⟩
  have hdiv : π ∣ t*(x-L*v) :=
    ⟨a+L*u,by linear_combination hab + L*hb⟩
  obtain ⟨w,hw⟩ := (h.prime.dvd_mul.mp hdiv).resolve_left h.param
  exact ⟨w,v,by linear_combination hw⟩

theorem regularPow {n : ℕ} (h₁ : belongs π L (t^n*x)) : belongs π L x := by
  induction n with
  | zero => simpa using h₁
  | succ n ih =>
    rw [pow_succ',mul_assoc] at h₁
    exact ih (h.regularParam h₁)

theorem regularTest {n : ℕ} (h₁ : belongs π L (test t n * x)) : belongs π L x := by
  obtain ⟨c,hc⟩ := test_residue h.above t n
  obtain ⟨a,b,hab⟩ := h₁
  apply h.regularPow (n:=2^n)
  exact ⟨a-c*x,b,by linear_combination hab - x*hc⟩

variable [IsDomain R]

theorem satPrime {n : ℕ} (h₁ : belongs (test t n) L (π*x)) : belongs (test t n) L x := by
  obtain ⟨a,b,hab⟩ := h₁
  obtain ⟨u,v,ha⟩ := h.regularTest (n:=n) (x:=a) ⟨x,-b,by linear_combination -hab⟩
  have hdiv : π ∣ L*(b+test t n*v) :=
    ⟨x-test t n*u,by linear_combination -hab - test t n*ha⟩
  obtain ⟨w,hw⟩ := (h.prime.dvd_mul.mp hdiv).resolve_left h.divisor
  refine ⟨u,w,mul_left_cancel₀ h.prime.ne_zero ?_⟩
  linear_combination hab + test t n*ha + L*hw

theorem satPrimePow {n k : ℕ} (h₁ : belongs (test t n) L (π^k*x)) : belongs (test t n) L x := by
  induction k with
  | zero => simpa using h₁
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h₁
    exact ih (h.satPrime h₁)

theorem satTwo {n : ℕ} (h₁ : belongs (test t n) L (2*x)) : belongs (test t n) L x := by
  obtain ⟨e,b,hb⟩ := h.ram
  obtain ⟨a,c,hac⟩ := h₁
  apply h.satPrimePow (k:=e)
  exact ⟨b*a,b*c,by linear_combination x*hb + b*hac⟩

theorem satTwoPow {n k : ℕ} (h₁ : belongs (test t n) L (2^k*x)) : belongs (test t n) L x := by
  induction k with
  | zero => simpa using h₁
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h₁
    exact ih (h.satTwo h₁)

end Transverse
end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.test_residue
#print axioms DotsCurve.Horizontal.Transverse.satTwoPow
