import ReciprocalSums.TraceMatrices.Gate

/-! The local incidence calculation also handles coincident abscissae. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceOrbits
open ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

variable {R : Type*} [CommRing R] {a c B b p q u w y : R}

lemma join_mem (hu : p-B*q=a*u) (hw : y^2-B^2=a*w) (hb : IsUnit (2*b))
    (h₀ : c ∣ p-b*q) (h₁ : c ∣ (b+B)*u-w*q) :
    p-q*y ∈ hole a B y * hole c b y := by
  obtain ⟨d,h₀⟩ := h₀
  obtain ⟨s,h₁⟩ := h₁
  have hA : (2*b+B-y)*u-w*q ∈ hole c b y := by
    apply Ideal.mem_span_pair.mpr
    exact ⟨s,-u,by linear_combination -h₁⟩
  have hD : (2*b-(y+B))*q-a*u ∈ hole c b y := by
    apply Ideal.mem_span_pair.mpr
    exact ⟨-d,-q,by linear_combination h₀-hu⟩
  have hh := Ideal.sub_mem _ (Ideal.mul_mem_mul (hole_mem_left a B y) hA)
    (Ideal.mul_mem_mul (hole_mem_right a B y) hD)
  have h : 2*b*(p-q*y) ∈ hole a B y * hole c b y := by
    convert hh using 1
    linear_combination 2*b*hu - q*hw
  obtain ⟨z,hz⟩ := hb.exists_left_inv
  have hz' := Ideal.mul_mem_left _ z h
  rwa [←mul_assoc z,hz,one_mul] at hz'

lemma paired_bound (hd : a ∣ y^2-b^2) :
    hole a b y * hole a (-b) y ≤ Ideal.span {a} := by
  rw [Ideal.mul_le]
  rintro x hx z hz
  obtain ⟨i,j,rfl⟩ := Ideal.mem_span_pair.mp hx
  obtain ⟨p,q,rfl⟩ := Ideal.mem_span_pair.mp hz
  obtain ⟨d,hd⟩ := hd
  apply Ideal.mem_span_singleton.mpr
  refine ⟨i*(p*a+q*(y- -b))+j*(p*(y-b)+q*d),?_⟩
  linear_combination j*q*hd

lemma join_conjugate (hu : p-B*q=a*u) (hw : y^2-B^2=a*w) (hb : IsUnit (2*b))
    (h₀ : c ∣ p-b*q) (h₁ : c ∣ (b+B)*u-w*q) :
    p+q*y ∈ hole a (-B) y * hole c (-b) y := by
  have hi : IsUnit (2*(-b)) := by simpa using hb.neg
  have hx : c ∣ (-b + -B)*u-w*(-q) := by
    convert (dvd_neg.mpr h₁) using 1
    ring
  simpa only [neg_mul,sub_neg_eq_add] using
    (join_mem (B:=-B) (q:=-q) (b:=-b) (p:=p) (u:=u)
      (by simpa using hu) (by simpa using hw) hi (by simpa using h₀) hx :
      p- -q*y ∈ hole a (-B) y * hole c (-b) y)

end ReciprocalSums.TraceOrbits
