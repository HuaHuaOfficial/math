import ReciprocalSums.Arithmetic.CycloQuartic

/-! The original cyclotomic/quartic choice retains all positive rational radicals. -/
set_option autoImplicit false
noncomputable section
namespace G5.RootJoint
open ReciprocalSums.Selmer

def FixPositive (σ : Γ ℚ) : Prop :=
  ∀ (a : ℚ) (r : Ω ℚ), 0<a → r^2=ι ℚ a → σ r=r

theorem base {K M : ℕ} {ε m : ℚ} (h : ReciprocalSums.EllipticCurves.Sample K ε m) (hM : 0<M) :
    ∃ (σ : Γ ℚ) (r s w ζ : Ω ℚ),
      r^2=ι ℚ m ∧ s^2=ι ℚ (1-m) ∧ w^2=2*(1+r) ∧ IsPrimitiveRoot ζ (16*M) ∧
      σ r=r ∧ σ s=s ∧ σ w= -w ∧ σ ζ=ζ^(8*M-1) ∧ FixPositive σ := by
  have hn : 0<16*M := by omega
  have : NeZero (16*M) := ⟨hn.ne'⟩
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (ι ℚ m) (show 0<2 by decide)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (ι ℚ (1-m)) (show 0<2 by decide)
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (2*(1+r)) (show 0<2 by decide)
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (Ω ℚ) (16*M)
  obtain ⟨γ,hγ,gγ⟩ := cyclo_lift hM hζ
  have h₁ := hγ m r h.gates.1 hr
  have h₂ := hγ (1-m) s (sub_pos.mpr h.gates.2.1) hs
  have hw' : (γ w)^2=w^2 := by rw [←map_pow,hw,map_mul,map_add,map_one,map_ofNat,h₁]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw' with he|he
  · obtain ⟨ρ,hρ,gρ,fρ⟩ := sample_quartic_sign_change h hr
    refine ⟨γ*ρ,r,s,w,ζ,hr,hs,hw,hζ,?_,?_,?_,?_,?_⟩
    · rw [AlgEquiv.mul_apply,gρ m r hr,h₁]
    · rw [AlgEquiv.mul_apply,gρ _ _ hs,h₂]
    · rw [AlgEquiv.mul_apply,hρ _ hw,map_neg,he]
    · rw [AlgEquiv.mul_apply,fρ _ (hζ.isOfFinOrder hn.ne'),gγ]
    · intro a x ha hx
      rw [AlgEquiv.mul_apply,gρ _ _ hx,hγ a x ha hx]
  exact ⟨γ,r,s,w,ζ,hr,hs,hw,hζ,h₁,h₂,he,gγ,hγ⟩

end G5.RootJoint
