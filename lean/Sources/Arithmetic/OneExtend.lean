import AstraOneFinite

/-! Extending a conjugation-invariant character across a subgroup
of index two, killing a prescribed outside element. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open scoped Classical Topology
variable {G B : Type*} [Group G] [Group B] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace B] [IsTopologicalGroup B] [DiscreteTopology B]
    {H : Subgroup G} [H.Normal] {s : G}

theorem extend_killing (hs : s ∉ H) (hout : ∀ g ∉ H, g*s ∈ H)
    (ho : IsOpen (H : Set G)) (φ : H →* B) (hc : Continuous φ)
    (hf : ∀ (y : H) (hy : s⁻¹*y.val*s ∈ H), φ ⟨_,hy⟩=φ y)
    (hss : φ ⟨_,hout s hs⟩=1) :
    ∃ ψ : G →* B, Continuous ψ ∧ ψ s=1 ∧ ∀ y : H, ψ y.val=φ y := by
  let F := fun x : G => if hx : x ∈ H then φ ⟨_,hx⟩ else φ ⟨_,hout x hx⟩
  have onH (x : G) (hx : x ∈ H) : F x=φ ⟨_,hx⟩ := dite_eq_left hx
  have offH (x : G) (hx : x ∉ H) : F x=φ ⟨_,hout x hx⟩ := dite_eq_right hx
  have shift (x : G) : F (x*s)=F x := by
    by_cases hx : x ∈ H
    · have he : x*s ∉ H := fun h => hs ((H.mul_mem_cancel_left hx).mp h)
      rw [offH _ he,onH _ hx]
      have hv : (⟨_,hout _ he⟩ : H) = ⟨_,hx⟩ * ⟨_,hout s hs⟩ := Subtype.ext (mul_assoc _ _ _)
      rw [hv,map_mul,hss,mul_one]
    rw [onH _ (hout x hx),offH _ hx]
  have onRight (x : G) (y : H) : F (x*y.val)=F x * φ y := by
    by_cases hx : x ∈ H
    · rw [onH _ (H.mul_mem hx y.property),onH _ hx]
      exact map_mul φ (⟨_,hx⟩ : H) y
    have hy : s⁻¹*y.val*s ∈ H := by
      simpa using (inferInstance : H.Normal).conj_mem _ y.property s⁻¹
    have hh : x*y.val ∉ H := fun h => hx ((H.mul_mem_cancel_right y.property).mp h)
    have hv : (⟨_,hout _ hh⟩ : H) = ⟨_,hout _ hx⟩ * ⟨_,hy⟩ := by
      apply Subtype.ext
      change x*y.val*s=x*s*(s⁻¹*y.val*s)
      group
    rw [offH _ hh,offH _ hx,hv,map_mul,hf y hy]
  have hm (x y : G) : F (x*y)=F x*F y := by
    by_cases hy : y ∈ H
    · rw [onH y hy]
      exact onRight x ⟨y,hy⟩
    rw [←shift (x*y),mul_assoc,offH y hy]
    exact onRight x ⟨_,hout y hy⟩
  have h1 : F 1=1 := (onH 1 H.one_mem).trans (map_one φ)
  let ψ : G →* B := ⟨⟨F,h1⟩,hm⟩
  refine ⟨ψ,?_,(offH s hs).trans hss,fun y => onH _ y.property⟩
  have hk : IsOpen (φ.ker : Set H) := (isOpen_discrete ({1} : Set B)).preimage hc
  have hu : IsOpen (φ.ker.map H.subtype : Set G) := ho.isOpenMap_subtype_val _ hk
  apply continuous_of_open_subgroup _ hu
  rintro _ ⟨x,hx,rfl⟩
  exact (onH _ x.property).trans hx

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.extend_killing

