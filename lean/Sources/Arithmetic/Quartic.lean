import AstraQuadratic
import AstraIndependence

/-!
# A quartic character test on the selected Legendre family

A commutator fixing every quadratic radical and every root of unity
changes the sign of a square root of 2(1+√m). Thus the desired quartic
condition is independent of the abelian congruence data. No prime
distribution statement is used here.
-/
noncomputable section
namespace AstraSelmer
open IntermediateField InfiniteGalois

variable {k : Type*} [Field k] [CharZero k] {a b : k} {r s : Ω k}

omit [CharZero k] in
theorem quadratic_sign (hr : r^2=ι k a) (σ : Γ k) : σ r=r ∨ σ r= -r :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [←map_pow,hr,AlgEquiv.commutes])

theorem quadratic_flip (ha : ¬IsSquare a) (hr : r^2=ι k a) :
    ∃ σ : Γ k, σ r= -r := by
  by_contra! h
  obtain ⟨c,hc⟩ := (mem_range_algebraMap_iff_fixed (k:=k) r).mpr
    (fun σ => (quadratic_sign hr σ).resolve_right (h σ))
  exact ha ⟨c,(ι k).injective (by rw [map_mul,show ι k c=r from hc,←pow_two,hr])⟩

theorem independent_flip (hb : ¬IsSquare b) (hab : ¬IsSquare (a*b))
    (hr : r^2=ι k a) (hs : s^2=ι k b) :
    ∃ τ : Γ k, τ r=r ∧ τ s= -s := by
  have ha : a≠0 := by rintro rfl; simp [IsSquare.zero] at hab
  have h₀ : r≠0 := fun h => ha ((ι k).injective (by rw [map_zero,←hr,h];ring))
  obtain ⟨τ,ht⟩ := quadratic_flip hb hs
  rcases quadratic_sign hr τ with h|h
  · exact ⟨τ,h,ht⟩
  obtain ⟨ρ,hρ⟩ := quadratic_flip hab (show (r*s)^2=ι k (a*b) by rw [mul_pow,hr,hs,map_mul])
  rw [map_mul] at hρ
  rcases quadratic_sign hr ρ with g|g
  · rw [g,←mul_neg] at hρ
    exact ⟨ρ,g,mul_left_cancel₀ h₀ hρ⟩
  rw [g,neg_mul,neg_inj] at hρ
  have hf := mul_left_cancel₀ h₀ hρ
  exact ⟨τ*ρ,by rw [AlgEquiv.mul_apply,g,map_neg,h,neg_neg],
    by rw [AlgEquiv.mul_apply,hf,ht]⟩

def switch (σ τ : Γ k) : Γ k := (τ*σ)⁻¹*(σ*τ)

omit [CharZero k] in
theorem switch_apply (σ τ : Γ k) (x : Ω k) :
    τ (σ (switch σ τ x))=σ (τ x) := by
  rw [←AlgEquiv.mul_apply,←AlgEquiv.mul_apply,switch,mul_inv_cancel_left,AlgEquiv.mul_apply]

omit [CharZero k] in
theorem switch_radical (σ τ : Γ k) (hr : r^2=ι k a) : switch σ τ r=r := by
  apply σ.injective
  apply τ.injective
  rw [switch_apply]
  rcases quadratic_sign hr σ with h|h <;> rcases quadratic_sign hr τ with g|g <;>
    simp [h,g]

omit [CharZero k] in
theorem switch_root_of_unity (σ τ : Γ k) {ζ : Ω k} (hζ : IsOfFinOrder ζ) :
    switch σ τ ζ=ζ := by
  have hn : NeZero (orderOf ζ) := ⟨(orderOf_pos_iff.mpr hζ).ne'⟩
  have pow_repr (ρ : Γ k) : ∃ i : ℕ, i<orderOf ζ ∧ ζ^i=ρ ζ :=
    (IsPrimitiveRoot.orderOf ζ).eq_pow_of_pow_eq_one
      (by rw [←map_pow,pow_orderOf_eq_one,map_one])
  obtain ⟨i,_,hi⟩ := pow_repr σ
  obtain ⟨j,_,hj⟩ := pow_repr τ
  apply σ.injective
  apply τ.injective
  rw [switch_apply,←hi,←hj,map_pow,map_pow,←hi,←hj,←pow_mul,←pow_mul,mul_comm]

theorem switch_quartic (σ τ : Γ k) (hr : r^2=ι k a) (hs : s^2=ι k (1-a))
    (h₁ : σ r= -r) (h₂ : τ r=r) (h₃ : τ s= -s) (hn : a≠1)
    {w : Ω k} (hw : w^2=2*(1+r)) : switch σ τ w= -w := by
  have h₀ : w≠0 := by
    intro hw₀
    have he : r= -1 := by linear_combination -hw/2 + w*hw₀/2
    apply hn
    apply (ι k).injective
    rw [←hr,he,map_one]; ring
  have hh : (w*σ w)^2 = (2*s)^2 := by
    rw [mul_pow,←map_pow,hw,map_mul,map_add,map_one,map_ofNat,h₁,
      mul_pow,hs,map_sub,map_one,←hr]
    ring
  have he : τ (w*σ w)= -(w*σ w) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h <;>
      rw [h] <;> simp [h₃,map_ofNat]
  have htw : (τ w)^2=w^2 := by rw [←map_pow,hw,map_mul,map_add,map_one,map_ofNat,h₂]
  rw [map_mul] at he
  apply σ.injective
  apply τ.injective
  rw [switch_apply,map_neg,map_neg]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp htw with h|h
  · rw [h] at he
    rw [h]
    apply mul_left_cancel₀ h₀
    rw [mul_neg,he,neg_neg]
  rw [h,neg_mul,neg_inj] at he
  rw [h,map_neg,mul_left_cancel₀ h₀ he]

theorem quartic_sign_change (ha : ¬IsSquare a) (hb : ¬IsSquare (1-a))
    (hab : ¬IsSquare (a*(1-a))) (hr : r^2=ι k a) :
    ∃ ρ : Γ k, (∀ w : Ω k, w^2=2*(1+r) → ρ w= -w) ∧
      (∀ (b : k) (x : Ω k), x^2=ι k b → ρ x=x) ∧
      (∀ ζ : Ω k, IsOfFinOrder ζ → ρ ζ=ζ) := by
  have hn : a≠1 := fun h => ha (h ▸ IsSquare.one)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (ι k (1-a)) (show 0<2 by decide)
  obtain ⟨σ,hσ⟩ := quadratic_flip ha hr
  obtain ⟨τ,hτ,gτ⟩ := independent_flip hb hab hr hs
  exact ⟨switch σ τ,fun _ => switch_quartic σ τ hr hs hσ hτ gτ hn,
    fun _ _ => switch_radical σ τ,fun _ => switch_root_of_unity σ τ⟩

theorem sample_quartic_sign_change {m : ℚ} {K : ℕ} {ε : ℚ}
    (h : DotsCurve.Sample K ε m) {r : Ω ℚ} (hr : r^2=ι ℚ m) :
    ∃ ρ : Γ ℚ, (∀ w : Ω ℚ, w^2=2*(1+r) → ρ w= -w) ∧
      (∀ (b : ℚ) (x : Ω ℚ), x^2=ι ℚ b → ρ x=x) ∧
      (∀ ζ : Ω ℚ, IsOfFinOrder ζ → ρ ζ=ζ) := by
  obtain ⟨ha,hb,hab⟩ := G5.AstraOrdinary.sample_independent h
  exact quartic_sign_change ha hb hab hr

end AstraSelmer
#print axioms AstraSelmer.quartic_sign_change
#print axioms AstraSelmer.sample_quartic_sign_change
