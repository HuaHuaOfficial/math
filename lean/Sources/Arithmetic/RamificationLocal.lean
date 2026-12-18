import Mathlib

/-! Local comparability of two algebraic integers in a Dedekind
    domain, using cancellation of the two-generated ideal. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraTame
open Ideal
variable {A k : Type*} [CommRing A] [Field k] {ρ : A →+* k} {x y z : A}

def LocalDiv (ρ : A →+* k) (x y : A) : Prop :=
  ∃ u v : A, ρ u≠0 ∧ u*y=v*x

theorem LocalDiv.refl (x : A) : LocalDiv ρ x x :=
  ⟨1,1,by simp,rfl⟩

theorem LocalDiv.trans (h : LocalDiv ρ x y) (g : LocalDiv ρ y z) :
    LocalDiv ρ x z := by
  obtain ⟨u,v,hu,he⟩ := h
  obtain ⟨a,b,ha,hf⟩ := g
  refine ⟨u*a,v*b,by rw [map_mul];exact mul_ne_zero hu ha,?_⟩
  linear_combination u*hf+b*he

theorem LocalDiv.map {f : A →+* A} (hf : ∀ u, ρ u≠0 → ρ (f u)≠0)
    (h : LocalDiv ρ x y) : LocalDiv ρ (f x) (f y) := by
  obtain ⟨u,v,hu,he⟩ := h
  exact ⟨f u,f v,hf u hu,by rw [←map_mul,←map_mul,he]⟩

theorem local_div_of_factor {I J : Ideal A} (hx : span {x}=I*J)
    (hy : y ∈ I) (hj : ¬J ≤ RingHom.ker ρ) : LocalDiv ρ x y := by
  obtain ⟨u,hu,hn⟩ := Set.not_subset.mp (show ¬(J:Set A) ⊆ RingHom.ker ρ from hj)
  have hm : u*y ∈ span {x} := by rw [hx,mul_comm];exact Ideal.mul_mem_mul hu hy
  obtain ⟨v,hv⟩ := mem_span_singleton.mp hm
  exact ⟨u,v,hn,by rw [hv,mul_comm]⟩

theorem local_div_total [IsDedekindDomain A] (ρ : A →+* k) (x y : A) :
    LocalDiv ρ x y ∨ LocalDiv ρ y x := by
  by_cases hz : x=0
  · exact .inr ⟨1,0,by simp,by simp [hz]⟩
  let I := span {x} ⊔ span {y}
  have hx : span {x} ≤ I := le_sup_left
  have hy : span {y} ≤ I := le_sup_right
  have hi : I≠0 := by
    intro e
    have hh := hx (mem_span_singleton_self x)
    rw [e] at hh
    exact hz hh
  obtain ⟨U,hU⟩ := Ideal.dvd_iff_le.mpr hx
  obtain ⟨V,hV⟩ := Ideal.dvd_iff_le.mpr hy
  have hs : U ⊔ V = 1 := by
    apply mul_left_cancel₀ hi
    rw [Ideal.mul_sup,←hU,←hV,mul_one]
  by_cases hu : U ≤ RingHom.ker ρ
  · right
    apply local_div_of_factor hV (hx (mem_span_singleton_self x))
    intro hv
    have ht := sup_le hu hv
    rw [hs,Ideal.one_eq_top] at ht
    exact (RingHom.ker_isPrime ρ).ne_top (top_unique ht)
  exact .inl (local_div_of_factor hU (hy (mem_span_singleton_self y)) hu)

end G5.AstraTame
#print axioms G5.AstraTame.local_div_total

