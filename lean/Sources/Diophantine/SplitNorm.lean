import DotsEigenProduct

/-! Passing from a splitting of the scalar cup product to an actual
norm equation in the fixed field, also in the split quadratic case. -/
noncomputable section
namespace DotsCurve.Tower
open AstraSelmer Filter
open scoped Classical Topology
variable {k : Type} [Field k] [CharZero k] {H : Subgroup (Γ k)}
    {q r : Γ k → Scalar} {s : Γ k} {x y z : Ω k}

omit [CharZero k] in
theorem root_fixed (hx : Eigen H q x) (hq : CharOn H q) : Fixed (cutOver hq) x := by
  intro σ hσ
  rw [hx.2 _ hσ.1,hσ.2]
  simp [sgnB]

omit [CharZero k] in
theorem fixed_conjugate (hq : CharOn H q) (hs : s∈H)
    (hz : Fixed (cutOver hq) z) : Fixed (cutOver hq) (s z) := by
  intro σ hσ
  have ht : s⁻¹*σ*s∈cutOver hq := by
    have hu := H.mul_mem (H.inv_mem hs) hσ.1
    refine ⟨H.mul_mem hu hs,?_⟩
    rw [hq.2 _ hu _ hs,hq.2 _ (H.inv_mem hs) _ hσ.1,hq.inv hs,hσ.2,add_zero,neg_add_cancel]
  rw [←AlgEquiv.mul_apply,show σ*s=s*(s⁻¹*σ*s) by group,AlgEquiv.mul_apply,hz _ ht]

theorem norm_extract (hq : CharOn H q) (hs : s∈H) (hq1 : q s=1)
    (hx : Eigen H q x) (hz : Fixed (cutOver hq) z) (h : z*s z=y^2) :
    NormPoint H x y := by
  have hs2 : s (s z)=z := by
    rw [←AlgEquiv.mul_apply]
    exact hz _ ⟨H.mul_mem hs hs,by rw [hq.2 _ hs _ hs,twice_bit]⟩
  have hsx : s x= -x := by rw [hx.2 _ hs,hq1];simp [sgnB]
  have ht := fixed_conjugate hq hs hz
  refine ⟨(z+s z)/2,(z-s z)/(2*x),?_,?_,?_⟩
  · apply fixed_generate hq hs hq1
    · intro σ hσ
      rw [map_div₀,map_add,map_ofNat,hz _ hσ,ht _ hσ]
    rw [map_div₀,map_add,map_ofNat,hs2,add_comm]
  · apply fixed_generate hq hs hq1
    · intro σ hσ
      rw [map_div₀,map_sub,map_mul,map_ofNat,hz _ hσ,ht _ hσ,root_fixed hx hq _ hσ]
    rw [map_div₀,map_sub,map_mul,map_ofNat,hs2,hsx,mul_neg,←neg_sub z,neg_div_neg_eq]
  rw [←h]
  have hn := hx.1
  field_simp
  ring

theorem norm_of_split (ho : IsOpen (H : Set (Γ k))) (hq : CharOn H q) (hr : CharOn H r)
    (hx : Eigen H q x) (hy : Eigen H r y)
    (hc : SplitOn H (fun σ τ => q σ*r τ)) : NormPoint H x y := by
  by_cases hn : ∀ σ ∈ H, q σ=0
  · refine ⟨(y^2+1)/2,(y^2-1)/(2*x),?_,?_,?_⟩
    · intro σ hσ
      rw [map_div₀,map_add,map_one,map_ofNat,eigen_square hy _ hσ]
    · intro σ hσ
      rw [map_div₀,map_sub,map_one,map_mul,map_ofNat,eigen_square hy _ hσ,hx.2 _ hσ,hn _ hσ]
      simp [sgnB]
    have hx0 := hx.1
    field_simp
    ring
  push Not at hn
  obtain ⟨s,hs,hne⟩ := hn
  have hq1 := (bit_dichotomy _).resolve_left hne
  obtain ⟨b,hb,he⟩ := hc
  have hχ : CharOn (cutOver hq) b := by
    refine ⟨hb,?_⟩
    intro σ hσ τ hτ
    have h : q σ*r τ=b σ+b τ-b (σ*τ) := he σ hσ.1 τ hτ.1
    rw [hσ.2,zero_mul] at h
    exact (sub_eq_zero.mp h.symm).symm
  obtain ⟨z,hz⟩ := char_eigen (cutOver_open ho hq) hχ
  have ht := eigen_product hq hr hs hq1 hy he hz
  let w := z*s z/y
  apply norm_extract (z:=z^2/w) hq hs hq1 hx
  · intro σ hσ
    unfold w
    rw [map_div₀,eigen_square hz _ hσ,ht _ hσ.1]
  unfold w
  rw [map_div₀,map_pow,ht _ hs]
  have hz0 := hz.1
  have hs0 := (map_ne_zero_iff s s.injective).mpr hz0
  have hy0 := hy.1
  field_simp

end DotsCurve.Tower
#print axioms DotsCurve.Tower.norm_extract
#print axioms DotsCurve.Tower.norm_of_split
