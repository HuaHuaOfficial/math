import ReciprocalSums.RayClassGroups.Closure
import ReciprocalSums.RayClassGroups.Anti
import ReciprocalSums.TameSymbols.Linear

/-!
# Compatibility with finite restrictions and quadratic conjugation
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IntermediateField ReciprocalSums.Selmer ReciprocalSums.TameSymbols
open scoped Classical Pointwise

variable {K L : IntermediateField ℚ AA} {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}
    {n r : ℕ} {χ : K.fixingSubgroup →* Digit n}

theorem Intertwines.factor [Algebra K L] [IsScalarTower K L AA] [Algebra.IsAlgebraic K L]
    (he : Intertwines i ρ) (hf : ∀ g : K.fixingSubgroup, g.val∈L.fixingSubgroup → χ g=1)
    (τ : Γ L) : χ (ρ (resGal (algebraMap K L) τ))=1 := by
  obtain ⟨k⟩ := compare_closures L
  obtain ⟨j,hj,hj'⟩ := compatible (algebraMap K L)
  let f := k.toRingHom.comp i.symm.toRingHom
  have hf' (x : K) : f (ι K x)=ι L (algebraMap K L x) := by
    change k (i.symm (algebraMap K (Ω K) x))=_
    rw [i.symm.commutes,IsScalarTower.algebraMap_apply K L AA,k.commutes]
  obtain ⟨a,ha⟩ := align_embeddings j f hj hf'
  let g := resGal (algebraMap K L) τ
  suffices h : (ρ (a⁻¹*g*a)).val∈L.fixingSubgroup by
    have ht := hf _ h
    simp only [map_mul,map_inv] at ht
    rw [mul_comm (χ (ρ a))⁻¹,mul_assoc,inv_mul_cancel,mul_one] at ht
    exact ht
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  apply i.injective
  rw [he]
  apply a.injective
  rw [←AlgEquiv.mul_apply,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul,AlgEquiv.mul_apply]
  apply j.injective
  have hh : j (a (i x))=ι L ⟨x,hx⟩ := by
    rw [ha]
    change k (i.symm (i x))=_
    rw [i.symm_apply_apply]
    exact k.commutes ⟨x,hx⟩
  exact (hj' τ _).trans ((congrArg τ hh).trans ((τ.commutes _).trans hh.symm))

theorem Intertwines.automorphism (he : Intertwines i ρ)
    (t : K →+* K) : ∃ u : GI,
    (∀ x : K, u x=(t x:AA)) ∧ ∀ σ : Γ K, (ρ (resGal t σ)).val=u⁻¹*(ρ σ).val*u := by
  obtain ⟨j,hj,hj'⟩ := compatible t
  let f := i.symm.toRingHom.comp (j.comp i.toRingHom)
  let F : AA →ₐ[ℚ] AA :=
    { f with commutes' := fun x => map_ratCast f x }
  let u := AlgEquiv.ofBijective F (Algebra.IsAlgebraic.algHom_bijective F)
  have hu (x : AA) : i (u x)=j (i x) := i.apply_symm_apply _
  refine ⟨u,fun x => ?_,fun σ => ?_⟩
  · apply i.injective
    rw [hu]
    exact (congrArg j (i.commutes x)).trans ((hj x).trans (i.commutes (t x)).symm)
  apply mul_left_cancel (a:=u)
  rw [←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul]
  apply AlgEquiv.ext
  intro x
  apply i.injective
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,hu,he,hj',he,hu]

theorem Intertwines.bar [Algebra.IsQuadraticExtension ℤ (𝓞 K)] {d : ℕ}
    {δ : 𝓞 K} {s : K.fixingSubgroup} {t : K →+* K}
    (he : Intertwines i ρ) (hχ : Signed r s χ)
    (hd : d.Prime) (hδ : δ^2= -(d:𝓞 K)) (ht : ExtendsBar (𝓞 K) t)
    (σ : Γ K) : χ (ρ (resGal t σ))=(χ (ρ σ))⁻¹ := by
  obtain ⟨u,hu,hu'⟩ := he.automorphism t
  have hn : u∉K.fixingSubgroup := by
    intro hu₀
    have h := (IntermediateField.mem_fixingSubgroup_iff K _).mp hu₀ _ (δ:K).property
    have h' : t (algebraMap (𝓞 K) K δ)=algebraMap (𝓞 K) K δ :=
      Subtype.ext ((hu (δ:K)).symm.trans h)
    rw [ht δ,bar_root hd hδ] at h'
    have hzero : δ=0 := by
      have hh := RingOfIntegers.coe_injective h'
      apply mul_left_cancel₀ (by norm_num : (2:𝓞 K)≠0)
      linear_combination -hh
    rw [hzero] at hδ
    norm_num at hδ
    exact hd.ne_zero hδ
  exact hχ.2.2.2 u⁻¹ (mt K.fixingSubgroup.inv_mem_iff.mp hn) _ _
    (by rw [hu' σ,inv_inv])

end ReciprocalSums.RayClassGroups
