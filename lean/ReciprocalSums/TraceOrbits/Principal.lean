import ReciprocalSums.TraceOrbits.Join

/-! Products for a nonbranch residual point over a domain. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceOrbits
open ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

variable {R : Type*} [CommRing R] [IsDomain R] {a c B b p q u w y : R}

theorem joined_principal (hu : p-B*q=a*u) (hw : y^2-B^2=a*w) (hb : IsUnit (2*b))
    (h₀ : c ∣ p-b*q) (h₁ : c ∣ (b+B)*u-w*q) (h₂ : c ∣ y^2-b^2)
    (he : p^2-y^2*q^2=a*c) (hn : a*c ≠ 0) :
    ∃ z : R, z ≠ 0 ∧ hole a B y * hole c b y = Ideal.span {z} := by
  have h : p-q*y ∈ hole a B y * hole c b y := join_mem hu hw hb h₀ h₁
  have h' := join_conjugate hu hw hb h₀ h₁
  have he' : (p-q*y)*(p+q*y)=a*c := by linear_combination he
  have hz : (p-q*y)*(p+q*y) ≠ 0 := by rwa [he']
  refine ⟨p-q*y,left_ne_zero_of_mul hz,le_antisymm ?_ (by rw [Ideal.span_singleton_le_iff_mem]; exact h)⟩
  intro t ht
  have hg := Ideal.mul_mem_mul ht h'
  rw [mul_mul_mul_comm (hole a B y) (hole c b y)] at hg
  have hm : hole a B y * hole a (-B) y * (hole c b y * hole c (-b) y) ≤
      Ideal.span {a*c} := by
    rw [←Ideal.span_singleton_mul_span_singleton]
    gcongr
    · exact paired_bound ⟨w,hw⟩
    exact paired_bound h₂
  obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp (hm hg)
  rw [←he',mul_right_comm (p-q*y)] at hs
  exact Ideal.mem_span_singleton.mpr ⟨s,mul_right_cancel₀ (right_ne_zero_of_mul hz) hs⟩

end ReciprocalSums.TraceOrbits
