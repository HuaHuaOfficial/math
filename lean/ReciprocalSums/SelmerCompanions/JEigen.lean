import ReciprocalSums.Arithmetic.Quadratic

/-!
# Eigenvector over the stabilizer of a geometric root

The sign is a homomorphism only on the stabilizer. Its kernel there is
an open subgroup of the original absolute Galois group. The fixed field
of that subgroup gives the required vector without a choice of topology
on a newly presented absolute Galois group.
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open IntermediateField InfiniteGalois Filter
open ReciprocalSums.Selmer (Γ Ω ι sign sign_one sign_neg_one sign_mul sign_sq)
open scoped Classical Topology
variable {k : Type} [Field k] [CharZero k] {r : Ω k}

theorem stabilizer_eigen (r : Ω k) (χ : Γ k → ℤˣ) (hχ : ∀ᶠ σ in 𝓝 1, χ σ=1)
    (hMul : ∀ σ τ : Γ k, τ r=r → χ (σ*τ)=χ σ*χ τ) :
    ∃ z : Ω k, z≠0 ∧ ∀ σ : Γ k, σ r=r → σ z=sign (Ω k) (χ σ)*z := by
  by_cases ht : ∀ σ : Γ k, σ r=r → χ σ=1
  · exact ⟨1,one_ne_zero,fun σ hs => by rw [ht σ hs,map_one,sign_one,one_mul]⟩
  push Not at ht
  obtain ⟨τ,hτ,hT⟩ := ht
  have h₁ : χ 1=1 := hχ.self_of_nhds
  have invR (σ : Γ k) (h : σ r=r) : σ⁻¹ r=r := by
    apply σ.injective
    rw [←AlgEquiv.mul_apply,mul_inv_cancel,AlgEquiv.one_apply,h]
  let H : Subgroup (Γ k) := {
    carrier := {σ | σ r=r ∧ χ σ=1}
    one_mem' := ⟨rfl,h₁⟩
    mul_mem' := by
      rintro σ ρ ⟨hs,hS⟩ ⟨hr,hR⟩
      exact ⟨by rw [AlgEquiv.mul_apply,hr,hs],by rw [hMul _ _ hr,hS,hR,mul_one]⟩
    inv_mem' := by
      rintro σ ⟨hs,hS⟩
      have he := hMul σ⁻¹ σ hs
      rw [inv_mul_cancel,h₁,hS,mul_one] at he
      exact ⟨invR σ hs,he.symm⟩ }
  have hH : IsOpen (H:Set (Γ k)) := by
    apply H.isOpen_of_mem_nhds (g:=1)
    have hr : ∀ᶠ σ : Γ k in 𝓝 1, σ r=r :=
      (stabilizer_isOpen_of_isIntegral (K:=k) r).mem_nhds
        (MulAction.stabilizer (Γ k) r).one_mem
    exact hr.and hχ
  let U : ClosedSubgroup (Γ k) := ⟨H,H.isClosed_of_isOpen hH⟩
  have hne : τ ∉ (fixedField U.toSubgroup).fixingSubgroup := by
    rw [InfiniteGalois.fixingSubgroup_fixedField U]
    exact fun h => hT h.2
  rw [IntermediateField.mem_fixingSubgroup_iff] at hne
  push Not at hne
  obtain ⟨z,hz,hz'⟩ := hne
  have fixed (σ : Γ k) (h : σ r=r) (h' : χ σ=1) : σ z=z :=
    (IntermediateField.mem_fixedField_iff H z).mp hz σ ⟨h,h'⟩
  have equal (σ : Γ k) (h : σ r=r) (he : χ σ=χ τ) : σ z=τ z := by
    have hfix := fixed (τ⁻¹*σ) (by rw [AlgEquiv.mul_apply,h,invR τ hτ])
      (by rw [hMul _ _ h,he,←hMul _ _ hτ,inv_mul_cancel,h₁])
    simpa only [←AlgEquiv.mul_apply,mul_inv_cancel_left] using congrArg τ hfix
  have hT' := (Int.units_eq_one_or (χ τ)).resolve_left hT
  refine ⟨τ z-z,sub_ne_zero.mpr hz',?_⟩
  intro σ hσ
  have he : (σ*τ) r=r := by rw [AlgEquiv.mul_apply,hτ,hσ]
  rw [map_sub,←AlgEquiv.mul_apply]
  rcases Int.units_eq_one_or (χ σ) with h|h
  · rw [equal (σ*τ) he (by rw [hMul _ _ hτ,h,one_mul]),fixed σ hσ h,h,sign_one,one_mul]
  rw [fixed (σ*τ) he (by rw [hMul _ _ hτ,h,hT',neg_mul_neg,one_mul]),
    equal σ hσ (h.trans hT'.symm),h,sign_neg_one]
  ring

theorem moving_eigen (r : Ω k) (F : Ω k → Γ k → ℤˣ)
    (h : ∀ᶠ σ in 𝓝 1, F r σ=1)
    (hc : ∀ σ τ : Γ k, F r (σ*τ)=F (τ r) σ*F r τ) :
    ∃ z : Ω k → Ω k, ∀ τ : Γ k, z (τ r)≠0 ∧ ∀ σ : Γ k,
      σ (z (τ r))=sign (Ω k) (F (τ r) σ)*z (σ (τ r)) := by
  obtain ⟨u,hu,he⟩ := stabilizer_eigen r (F r) h (fun σ τ hτ => by rw [hc,hτ])
  let Z (τ : Γ k) := sign (Ω k) (F r τ)*τ u
  have same (σ τ : Γ k) (hστ : σ r=τ r) : Z σ=Z τ := by
    have hs : (τ⁻¹*σ) r=r := by
      rw [AlgEquiv.mul_apply,hστ,←AlgEquiv.mul_apply,inv_mul_cancel,AlgEquiv.one_apply]
    have ht := congrArg τ (he _ hs)
    rw [←AlgEquiv.mul_apply,mul_inv_cancel_left,map_mul] at ht
    have hc' := hc τ (τ⁻¹*σ)
    rw [mul_inv_cancel_left,hs] at hc'
    have hm : τ (sign (Ω k) (F r (τ⁻¹*σ)))=sign (Ω k) (F r (τ⁻¹*σ)) := by
      simp [sign]
    rw [hm] at ht
    unfold Z
    rw [ht,hc',ReciprocalSums.Selmer.sign_mul]
    calc
      _ = sign (Ω k) (F r τ)*sign (Ω k) (F r (τ⁻¹*σ))^2*τ u := by ring
      _ = _ := by rw [sign_sq,mul_one]
  let z (x : Ω k) := if hx : ∃ σ : Γ k, σ r=x then Z hx.choose else 1
  have hz (τ : Γ k) : z (τ r)=Z τ := by
    unfold z
    rw [dite_eq_left (show ∃ σ : Γ k, σ r=τ r from ⟨τ,rfl⟩)]
    exact same _ _ (show ∃ σ : Γ k, σ r=τ r from ⟨τ,rfl⟩).choose_spec
  refine ⟨z,fun τ => ⟨?_,?_⟩⟩
  · rw [hz]
    exact mul_ne_zero (ReciprocalSums.Selmer.sign_ne _ _) ((map_ne_zero_iff _ τ.injective).mpr hu)
  intro σ
  rw [hz,←AlgEquiv.mul_apply,hz]
  unfold Z
  rw [map_mul,hc,ReciprocalSums.Selmer.sign_mul,AlgEquiv.mul_apply,show σ (sign (Ω k) (F r τ))=
    sign (Ω k) (F r τ) by simp [sign]]
  calc
    _ = sign (Ω k) (F (τ r) σ)^2*(sign (Ω k) (F r τ)*σ (τ u)) := by rw [sign_sq,one_mul]
    _ = _ := by ring

end ReciprocalSums.SelmerCompanions
