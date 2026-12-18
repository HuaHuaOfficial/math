import DotsRelativeKummer

/-! The coefficient on the kernel of the first character is an
eigencharacter. The product of its eigenvector and its conjugate,
divided by the second square root, lies in the base fixed field. -/
noncomputable section
namespace DotsCurve.Tower
open AstraSelmer Filter
open scoped Classical Topology
variable {k : Type} [Field k] [CharZero k] {H : Subgroup (Γ k)}
    {q r b : Γ k → Scalar} {s : Γ k} {x y z : Ω k}

theorem twice_bit (a : Scalar) : a+a=0 := by
  rcases bit_dichotomy a with rfl | rfl <;> rfl

omit [CharZero k] in
theorem fixed_generate (hq : CharOn H q) (hs : s∈H) (hq1 : q s=1)
    (hz : Fixed (cutOver hq) z) (he : s z=z) : Fixed H z := by
  intro σ hσ
  rcases bit_dichotomy (q σ) with h|h
  · exact hz σ ⟨hσ,h⟩
  have eq := hz _ (char_coset hq hs hq1 hσ h)
  rw [←show σ*s⁻¹*s=σ by group,AlgEquiv.mul_apply,he,eq]

omit [CharZero k] in
theorem conj_bit (hq : CharOn H q) (hr : CharOn H r)
    (hs : s∈H) (hq1 : q s=1)
    (he : ∀ σ ∈ H, ∀ τ ∈ H, q σ*r τ=b σ+b τ-b (σ*τ))
    {σ : Γ k} (hσ : σ∈cutOver hq) :
    s⁻¹*σ*s∈cutOver hq ∧ b (s⁻¹*σ*s)=b σ+r σ := by
  let t := s⁻¹*σ*s
  have ht : t∈H := H.mul_mem (H.mul_mem (H.inv_mem hs) hσ.1) hs
  have hst : s*t=σ*s := by unfold t;group
  have hq0 : q t=0 := by
    have h := hq.2 s hs _ ht
    rw [hst,hq.2 _ hσ.1 _ hs,hσ.2,zero_add] at h
    exact add_left_cancel (show q s+q t=q s+0 by rw [add_zero];exact h.symm)
  have hrt : r t=r σ := by
    have h := hr.2 s hs _ ht
    rw [hst,hr.2 _ hσ.1 _ hs] at h
    exact add_left_cancel (show r s+r t=r s+r σ by rw [←h,add_comm])
  have hu := he s hs t ht
  have hv := he _ hσ.1 _ hs
  rw [hq1,one_mul,hrt,hst] at hu
  rw [hσ.2,zero_mul] at hv
  refine ⟨⟨ht,hq0⟩,?_⟩
  change b t=_
  linear_combination hv-hu

omit [CharZero k] in
theorem eigen_product (hq : CharOn H q) (hr : CharOn H r)
    (hs : s∈H) (hq1 : q s=1) (hy : Eigen H r y)
    (he : ∀ σ ∈ H, ∀ τ ∈ H, q σ*r τ=b σ+b τ-b (σ*τ))
    (hz : Eigen (cutOver hq) b z) : Fixed H (z * s z / y) := by
  apply fixed_generate hq hs hq1
  · intro σ hσ
    obtain ⟨ht,he'⟩ := conj_bit hq hr hs hq1 he hσ
    have hs' : σ (s z)=sgnB k (b σ+r σ)*s z := by
      rw [←AlgEquiv.mul_apply,show σ*s=s*(s⁻¹*σ*s) by group,AlgEquiv.mul_apply,hz.2 _ ht,
        he',map_mul,sgnB_map]
    rw [map_div₀,map_mul,hz.2 σ hσ,hy.2 _ hσ.1,hs',sgnB_add]
    have hsn : sgnB k (r σ)≠0 := by
      intro h
      have h0 := sgnB_sq (k:=k) (r σ)
      rw [h,zero_pow (by decide : (2:ℕ)≠0)] at h0
      exact zero_ne_one h0
    rw [show sgnB k (b σ)*z*(sgnB k (b σ)*sgnB k (r σ)*s z)=
      sgnB k (r σ)*(z*s z) by
        linear_combination (z*s z*sgnB k (r σ))*(sgnB_sq (k:=k) (b σ))]
    exact mul_div_mul_left _ _ hsn
  have ht : s*s∈cutOver hq :=
    ⟨H.mul_mem hs hs,by rw [hq.2 _ hs _ hs,twice_bit]⟩
  have he' := he s hs s hs
  rw [hq1,one_mul,twice_bit,zero_sub] at he'
  have hh : b (s*s)=r s := by
    rw [he']
    exact eq_neg_of_add_eq_zero_left (twice_bit _)
  rw [map_div₀,map_mul,←AlgEquiv.mul_apply,hz.2 _ ht,hh,hy.2 s hs]
  rw [show s z*(sgnB k (r s)*z)=sgnB k (r s)*(z*s z) by ring]
  exact mul_div_mul_left _ _ (by unfold sgnB;split <;> simp)

end DotsCurve.Tower
#print axioms DotsCurve.Tower.conj_bit
#print axioms DotsCurve.Tower.eigen_product
