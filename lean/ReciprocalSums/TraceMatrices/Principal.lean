import ReciprocalSums.TraceMatrices.Product
import ReciprocalSums.TraceMatrices.Defect

/-! The failed determinant annihilates the square of the actual ideal class. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

lemma squarefree_cubic (h₀ : m≠0) (h₁ : m≠1) : Squarefree (cubic m) := by
  have hi {a b : k} (h : a ≠ b) : IsCoprime (X-C a) (X-C b) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit
  unfold cubic
  have hxy : IsCoprime (X : k[X]) (X-C 1) := by simpa using hi (zero_ne_one : (0:k) ≠ 1)
  have hxm : IsCoprime (X : k[X]) (X-C m) := by simpa using hi h₀.symm
  exact squarefree_mul_iff.mpr ⟨(hxm.mul_left (hi h₁.symm)).isRelPrime,
    squarefree_mul_iff.mpr ⟨hxy.isRelPrime,(by simpa using (prime_X_sub_C (0:k)).squarefree),
      (prime_X_sub_C (1:k)).squarefree⟩,(prime_X_sub_C m).squarefree⟩

variable {R : Type*} [CommRing R] [IsDomain R]
theorem principal_square (φ : k[X] →+* R) {y : R} (hφ : Function.Injective φ)
    (hy : y^2=φ (cubic m)) (h₀ : m≠0) (h₁ : m≠1)
    (hf : f.natDegree = 2*r+2) (hf' : f.Monic)
    (hd : f ∣ B^2-cubic m) (hu : IsCoprime f (cubic m))
    (h : ¬ Checks m r f B) :
    ∃ a b : R, a≠0 ∧ b≠0 ∧ Ideal.span {a} * (hole (φ f) (φ B) y)^2 = Ideal.span {b} := by
  obtain ⟨P,Q,L,hh,-⟩ := bad_to_defect hf hf' hd hu h
  have hc : IsCoprime f L := by
    obtain ⟨c,hc⟩ := hh.v₁
    rw [hc] at hu
    exact hu.of_mul_right_left
  have he : (φ P)^2 - φ (cubic m)*(φ Q)^2 = φ f*φ L := by
    simpa only [map_mul,map_sub,map_pow] using congrArg φ hh.eigen
  have hn : φ f * φ L ≠ 0 := by
    rw [←map_mul]
    exact (map_ne_zero_iff φ hφ).mpr hh.nonzero
  have ha : φ f ∣ (φ B)^2 - φ (cubic m) := by
    simpa only [map_pow,map_sub] using map_dvd φ hd
  have hp : φ f ∣ φ B * φ Q - φ P := by
    simpa only [map_mul,map_sub] using map_dvd φ hh.congruence
  have hprod := hole_principal hy ha hp (map_dvd φ hh.v₁) (map_dvd φ hh.v₀)
    (hc.map φ) he hn
  have hne : φ P-φ Q*y≠0 := by
    intro h0
    apply hn
    rw [←he,sub_eq_zero.mp h0,mul_pow,hy,sub_eq_zero,mul_comm]
  obtain ⟨c,hc'⟩ := hh.v₁
  have hs := squarefree_cubic h₀ h₁
  rw [hc'] at hs
  have hlc : IsCoprime L c := isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul hs)
  rw [hc',map_mul] at hy
  refine ⟨φ L,(φ P-φ Q*y)^2,right_ne_zero_of_mul hn,pow_ne_zero _ hne,?_⟩
  rw [←branch_square hy (hlc.map φ),←pow_two,←mul_pow,mul_comm,hprod,pow_two,
    Ideal.span_singleton_mul_span_singleton,pow_two]

end ReciprocalSums.TraceMatrices
