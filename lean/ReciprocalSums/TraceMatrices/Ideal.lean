import ReciprocalSums.TraceMatrices.Lift

/-! The calculation is intrinsic to a ring with y²=g; no dimension or smoothness hypothesis here. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

variable {R : Type*} [CommRing R] {a b J t c y g p q : R}
def hole (a b y : R) : Ideal R := Ideal.span {a, y-b}

lemma hole_mem_left (a b y : R) : a ∈ hole a b y :=
  Ideal.subset_span (by simp)
lemma hole_mem_right (a b y : R) : y-b ∈ hole a b y :=
  Ideal.subset_span (by simp)

lemma hole_mem (y : R) (h : a ∣ b*q-p) : p-q*y ∈ hole a b y := by
  obtain ⟨u,hu⟩ := h
  apply Ideal.mem_span_pair.mpr
  refine ⟨-u,-q,?_⟩
  linear_combination hu

lemma hole_dvd (hy : y^2=g) (ha : a ∣ b^2-g) (hp : a ∣ b*q-p)
    (hu : t ∈ hole a b y) : a ∣ (p+q*y)*t := by
  obtain ⟨M,hM⟩ := ha
  obtain ⟨Q,hQ⟩ := hp
  obtain ⟨u,v,rfl⟩ := Ideal.mem_span_pair.mp hu
  refine ⟨(p+q*y)*u-v*(Q*(y-b)+q*M),?_⟩
  linear_combination v*q*hy - v*q*hM - v*(y-b)*hQ

lemma hole_mul (hc : IsCoprime a c) (b J y : R) :
    hole a b y * hole c J y = hole a b y ⊓ hole c J y := by
  apply Ideal.mul_eq_inf_of_isCoprime
  rw [Ideal.isCoprime_iff_sup_eq]
  obtain ⟨u,v,hu⟩ := hc
  rw [Ideal.eq_top_iff_one]
  rw [←hu]
  exact Submodule.mem_sup.mpr ⟨_,Ideal.mul_mem_left _ u (hole_mem_left a b y),
    _,Ideal.mul_mem_left _ v (hole_mem_left c J y),rfl⟩

lemma hole_principal [IsDomain R] (hy : y^2=g)
    (ha : a ∣ b^2-g) (hp : a ∣ b*q-p) (hc : c ∣ g)
    (hpc : c ∣ p) (hu : IsCoprime a c) (he : p^2-g*q^2=a*c) (hne : a*c≠0) :
    hole a b y * hole c 0 y = Ideal.span {p-q*y} := by
  have hp' : c ∣ (0:R)*q-p := by simpa using hpc
  have hc' : c ∣ (0:R)^2-g := by simpa using hc
  have hev : (p+q*y)*(p-q*y)=a*c := by linear_combination he - q^2*hy
  rw [hole_mul hu]
  refine le_antisymm ?_ ?_
  case refine_2 =>
    rw [Ideal.span_singleton_le_iff_mem]
    exact ⟨hole_mem y hp,hole_mem y hp'⟩
  intro t ht
  obtain ⟨u,h⟩ := hu.mul_dvd (hole_dvd hy ha hp ht.1) (hole_dvd hy hc' hp' ht.2)
  rw [←hev,mul_assoc] at h
  exact Ideal.mem_span_singleton.mpr ⟨u,mul_left_cancel₀ (left_ne_zero_of_mul
    (hev.trans_ne hne)) h⟩

end ReciprocalSums.TraceMatrices
