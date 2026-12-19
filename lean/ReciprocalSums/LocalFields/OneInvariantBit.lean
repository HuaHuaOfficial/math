import ReciprocalSums.LocalFields.OneSmall

/-! Among continuous invariant binary characters trivial at every
odd inertia, killing the chosen element leaves at most the sign of i. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule
open scoped Classical

namespace OneSide
variable {d : ℕ} {δ ω : ZI} [hn : (base δ).Normal]
  (A : OneSide δ ω) {φ : base δ →* Bit}

theorem fixed_pair (hd : d.Prime) (hr : δ^2= -(d:ZI))
    (hc : Continuous φ)
    (ho : ∀ x : base δ, x.val∈OddInertia (base δ) → φ x=1)
    (ha : ∀ u ∉ base δ, ∀ x y : base δ, y.val=u*x.val*u⁻¹ → φ y=φ x)
    (x : base δ) (hx : x.val • A.i=A.i) (hz : x.val • A.z=A.z) : φ x=1 := by
  have h₁ (y : base δ) (h : A.c⁻¹*y.val*A.c ∈ base δ) :
      φ ⟨_,h⟩=φ y :=
    ha A.c⁻¹ (mt (base δ).inv_mem_iff.mp A.outside) y _ (by simp)
  have h₂ : φ ⟨_,outside_mul hr A.outside A.outside⟩=1 := by
    have h : (⟨_,outside_mul hr A.outside A.outside⟩ : base δ) = 1 := by
      apply Subtype.ext
      change A.c*A.c=1
      rw [←sq,A.involution]
    rw [h,map_one]
  obtain ⟨ψ,hψ,_,he⟩ := extend_killing A.outside
    (fun _ h => outside_mul hr h A.outside) (base_open δ) φ hc h₁ h₂
  rw [←he]
  apply odd_rational_fixed hd hr A.i_sq A.z_sq hψ _ x hx hz
  intro p hp h₂' hne g hg
  have hg' : g ∈ base δ := by
    apply hg.root h₂' (mt (Nat.prime_dvd_prime_iff_eq hp hd).mp hne)
    · exact ⟨-δ,by rw [mul_neg,←sq,hr,neg_neg]⟩
    rw [hr,smul_neg,i_nat]
  exact (he ⟨g,hg'⟩).trans (ho _ ⟨hg',p,hp,h₂',hg⟩)

theorem trivial_or_gaussian (hd : d.Prime) (hr : δ^2= -(d:ZI))
    (hc : Continuous φ)
    (ho : ∀ x : base δ, x.val∈OddInertia (base δ) → φ x=1)
    (ha : ∀ u ∉ base δ, ∀ x y : base δ, y.val=u*x.val*u⁻¹ → φ y=φ x)
    (hφ : φ A.g=1) :
    φ=1 ∨ ∀ x : base δ, φ x=1 ↔ x.val • A.i=A.i := by
  have hh (x : base δ) (hx : x.val • A.i=A.i) : φ x=1 := by
    rcases root_sign (p:=2) A.z_sq x.val with h|h
    · exact A.fixed_pair hd hr hc ho ha x hx h
    have he := A.fixed_pair hd hr hc ho ha (x*A.g)
      (by rw [Subgroup.coe_mul,mul_smul,A.gi,hx])
      (by rw [Subgroup.coe_mul,mul_smul,A.gz,smul_neg,h,neg_neg])
    rwa [map_mul,hφ,mul_one] at he
  by_cases h : ∀ x : base δ, φ x=1
  · exact Or.inl (MonoidHom.ext h)
  push Not at h
  obtain ⟨t,ht⟩ := h
  have hi : A.i^2= -((1:ℕ):ZI) := by simpa using A.i_sq
  have ht' := (neg_sign hi t.val).resolve_left (mt (hh t) ht)
  refine Or.inr (fun x => ⟨fun hx => ?_,hh x⟩)
  rcases neg_sign hi x.val with e|e
  · exact e
  have h' := hh (x*t) (by rw [Subgroup.coe_mul,mul_smul,ht',smul_neg,e,neg_neg])
  rw [map_mul,hx,one_mul] at h'
  exact False.elim (ht h')

end OneSide
end ReciprocalSums.OnePlace
