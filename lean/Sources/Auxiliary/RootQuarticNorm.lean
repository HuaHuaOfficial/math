import AstraRayRestriction

/-! A genuine cyclic quartic quotient supplies an element of quadratic
norm -1. The finite extension is constructed from the open kernel. -/
set_option autoImplicit false
noncomputable section
namespace G5.RootQuartic
open AstraRay AstraFrob AstraOnePlace IntermediateField NumberField
open scoped Classical Topology

theorem quartic_norm {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (h4 : σ^4=1) (h2 : σ^2≠1) :
    ∃ u : L, σ (σ u)=u ∧ u*σ u= -1 := by
  have hn : ∃ w : L, σ (σ w)≠w := by
    by_contra! h
    apply h2
    ext w
    exact h w
  obtain ⟨w,hw⟩ := hn
  have h4w : σ (σ (σ (σ w)))=w := congrArg (fun f : L ≃ₐ[K] L => f w) h4
  let b := w-σ (σ w)
  have hb : b≠0 := sub_ne_zero.mpr (Ne.symm hw)
  have hs : σ b≠0 := (map_ne_zero_iff _ σ.injective).mpr hb
  have hsb : σ (σ b)= -b := by
    dsimp [b]
    simp only [map_sub]
    rw [h4w]
    ring
  let u := σ b/b
  have hu : σ u= -b/σ b := by
    dsimp [u]
    rw [map_div₀,hsb]
  refine ⟨u,?_,?_⟩
  · rw [hu,map_div₀,map_neg,hsb,neg_div_neg_eq]
  rw [hu]
  dsimp [u]
  field_simp

theorem cyclic_norm {K : IntermediateField ℚ AA}
    (ho : IsOpen (K.fixingSubgroup : Set GI))
    (φ : K.fixingSubgroup →* Digit 2) (hc : Continuous φ)
    (g : K.fixingSubgroup) (hg : φ g=Multiplicative.ofAdd 1) :
    ∃ u : AA, g.val (g.val u)=u ∧ u*g.val u= -1 ∧
      ∀ h : K.fixingSubgroup, φ h=1 →
        h.val u=u ∧ h.val (g.val u)=g.val u := by
  obtain ⟨L,hL,hle,hχ⟩ := character_field ho hc
  let : Algebra K L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let : IsScalarTower K L AA := IsScalarTower.of_algebraMap_eq' rfl
  let : IsGalois K L := relative_galois hle hχ
  let σ := finite_res L g
  have h4 : σ^4=1 := by
    change (finite_res L g)^4=1
    rw [←map_pow,finite_res_one,←hχ]
    exact digit_full hg
  have h2 : σ^2≠1 := by
    intro h
    have hf : φ (g^2)=1 := (hχ _).mpr ((finite_res_one (g^2)).mp (by
      simpa only [map_pow] using h))
    have hh := congrArg Multiplicative.toAdd hf
    rw [digit_power hg] at hh
    change (2:ZMod 4)=0 at hh
    exact (by decide : (2:ZMod 4)≠0) hh
  obtain ⟨u,hu,hn⟩ := quartic_norm σ h4 h2
  refine ⟨(u:AA),?_,?_,?_⟩
  · have hh := congrArg (fun x : L => (x:AA)) hu
    change ((finite_res L g (finite_res L g u):L):AA)=(u:AA) at hh
    simpa only [finite_res_apply] using hh
  · have hh := congrArg (fun x : L => (x:AA)) hn
    change (u:AA)*((finite_res L g u:L):AA)= -1 at hh
    simpa only [finite_res_apply] using hh
  intro h hh
  have hf := (IntermediateField.mem_fixingSubgroup_iff L h.val).mp ((hχ h).mp hh)
  exact ⟨hf u u.property,by
    rw [←finite_res_apply g u]
    exact hf (σ u) (σ u).property⟩

end G5.RootQuartic
#print axioms G5.RootQuartic.quartic_norm
#print axioms G5.RootQuartic.cyclic_norm
