import DotsBTraceIdeal

/-! An explicit product formula, also valid at repeated roots away from fixed points of inversion. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace DotsBTrace
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

variable {R : Type*} [CommRing R] {a b c y g : R}

lemma combine (hd : a*c ∣ b^2-y^2) (hu : IsCoprime (a*c) (2*b)) :
    hole (a*c) b y = hole a b y * hole c b y := by
  have hj := Ideal.mul_mem_mul (hole_mem_left a b y) (hole_mem_left c b y)
  have hs := Ideal.mul_mem_mul (hole_mem_right a b y) (hole_mem_right c b y)
  obtain ⟨u,v,he⟩ := hu
  obtain ⟨d,hd⟩ := hd
  have hh : y-b ∈ hole a b y * hole c b y := by
    have hz := Ideal.add_mem _ (Ideal.mul_mem_left _ (u*(y-b)-v*d) hj)
      (Ideal.mul_mem_left _ (-v) hs)
    convert hz using 1
    linear_combination -(y-b)*he - v*hd
  refine le_antisymm ?_ ?_
  · intro z hz
    obtain ⟨x,t,rfl⟩ := Ideal.mem_span_pair.mp hz
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ x hj) (Ideal.mul_mem_left _ t hh)
  rw [Ideal.mul_le]
  rintro s hs t ht
  obtain ⟨p,q,rfl⟩ := Ideal.mem_span_pair.mp hs
  obtain ⟨z,w,rfl⟩ := Ideal.mem_span_pair.mp ht
  apply Ideal.mem_span_pair.mpr
  refine ⟨p*z, q*(z*c+w*(y-b))+p*a*w,?_⟩
  ring

lemma branch_square (hy : y^2=a*c) (hc : IsCoprime a c) :
    hole a 0 y * hole a 0 y = Ideal.span {a} := by
  rw [hole,sub_zero]
  apply le_antisymm
  · rw [Ideal.mul_le]
    rintro s hs t ht
    obtain ⟨p,q,rfl⟩ := Ideal.mem_span_pair.mp hs
    obtain ⟨z,w,rfl⟩ := Ideal.mem_span_pair.mp ht
    apply Ideal.mem_span_singleton.mpr
    refine ⟨p*(z*a+w*y)+q*(y*z+w*c),?_⟩
    linear_combination q*w*hy
  rw [Ideal.span_singleton_le_iff_mem]
  obtain ⟨u,v,hu⟩ := hc
  have ha : a ∈ Ideal.span ({a,y} : Set R) := Ideal.subset_span (by simp)
  have hb : y ∈ Ideal.span ({a,y} : Set R) := Ideal.subset_span (by simp)
  have he := Ideal.add_mem _ (Ideal.mul_mem_left _ u (Ideal.mul_mem_mul ha ha))
    (Ideal.mul_mem_left _ v (Ideal.mul_mem_mul hb hb))
  convert he using 1
  linear_combination -a*hu - v*hy

lemma hole_const {s : R} (h : a ∣ b-s) (y : R) : hole a b y = hole a s y := by
  obtain ⟨z,hz⟩ := h
  apply le_antisymm
  · intro x hx
    obtain ⟨p,q,rfl⟩ := Ideal.mem_span_pair.mp hx
    apply Ideal.mem_span_pair.mpr
    refine ⟨p-q*z,q,?_⟩
    linear_combination q*hz
  intro x hx
  obtain ⟨p,q,rfl⟩ := Ideal.mem_span_pair.mp hx
  apply Ideal.mem_span_pair.mpr
  refine ⟨p+q*z,q,?_⟩
  linear_combination -q*hz

end DotsBTrace
#print axioms DotsBTrace.combine
#print axioms DotsBTrace.branch_square
