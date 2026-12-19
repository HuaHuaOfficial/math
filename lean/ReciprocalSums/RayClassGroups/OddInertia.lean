import ReciprocalSums.RayClassGroups.Closed

/-!
# Odd inertia bits are fixed by Frobenius

This applies both to a continuous character on the inertia subgroup
itself and to any bit on a larger closed subgroup containing the two
tested elements.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower Ideal
open scoped Classical Pointwise

variable {p : ℕ} {Q : Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) p] {f g : GI}

theorem sign_frob (ho : ¬p∣2)
    (hf : ∀ x : ZI, Ideal.Quotient.mk Q (f • x)=(Ideal.Quotient.mk Q x)^p)
    (hg : InQ Q g) {x : AA} (hx : x≠0) {a b : ZMod 2}
    (ha : g x=sgnB ℚ a*x) (hb : (f⁻¹*g*f) x=sgnB ℚ b*x) : a=b := by
  let k := FractionRing (ZI ⧸ Q)
  let : CharP k p := IsFractionRing.charP (ZI ⧸ Q) p
  let κ := algebraMap (ZI ⧸ Q) k
  let ρ := κ.comp (Ideal.Quotient.mk Q)
  have h2 : (2:k)≠0 := by simpa using mt (CharP.cast_eq_zero_iff k p 2).mp ho
  have hF (u : ZI) (hu : ρ u≠0) : ρ (f • u)≠0 := by
    rw [RingHom.comp_apply,hf,map_pow]
    exact pow_ne_zero _ hu
  have hG (u : ZI) : ρ (g • u)=ρ u := congrArg κ (hg u)
  have hb' := congrArg f hb
  rw [←AlgEquiv.mul_apply,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul,AlgEquiv.mul_apply,
    map_mul,sgnB_map] at hb'
  apply zsign_detect ρ h2
  exact equal_signs hF hG hx (by rw [zsign_coe];exact ha) (by rw [zsign_coe];exact hb')

theorem closed_inertia {H : Subgroup GI} (hH : IsClosed (H:Set GI))
    {q : H → ZMod 2} (hc : Continuous q) (hq : ∀ x y, q (x*y)=q x+q y)
    (ho : ¬p∣2)
    (hf : ∀ x : ZI, Ideal.Quotient.mk Q (f • x)=(Ideal.Quotient.mk Q x)^p)
    {x y : H} (hx : InQ Q x.val) (hy : y.val=f⁻¹*x.val*f) : q x=q y := by
  obtain ⟨z,hz,he⟩ := closed_eigen (K:=ℚ) hH hc hq
  exact sign_frob ho hf hx hz (he x) (by rw [←hy];exact he y)

variable {K : IntermediateField ℚ AA} {i : AA ≃ₐ[K] Ω K}
    {ρ : Γ K →* K.fixingSubgroup} {H : Subgroup (Γ K)} {q : Γ K → ZMod 2}

theorem Intertwines.inertia_bit (he : Intertwines i ρ)
    (hH : IsOpen (H:Set (Γ K))) (hq : CharOn H q)
    (ho : ¬p∣2) {σ τ : Γ K}
    (hf : ∀ x : ZI, Ideal.Quotient.mk Q ((ρ σ).val • x)=(Ideal.Quotient.mk Q x)^p)
    (hg : InQ Q (ρ τ).val) (ht : τ∈H) (ht' : σ⁻¹*τ*σ∈H) :
    q τ=q (σ⁻¹*τ*σ) := by
  obtain ⟨z,hz,heig⟩ := char_eigen hH hq
  let x := i.symm z
  have hx : x≠0 := (map_ne_zero_iff i.symm i.symm.injective).mpr hz
  have h (u : Γ K) (hu : u∈H) : (ρ u).val x=sgnB ℚ (q u)*x := by
    apply i.injective
    rw [he,map_mul,show i x=z from i.apply_symm_apply _,heig u hu]
    unfold sgnB
    split <;> simp
  apply sign_frob ho hf hg hx (h τ ht)
  have hh := h _ ht'
  simp only [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv] at hh
  exact hh

end ReciprocalSums.RayClassGroups
