import ReciprocalSums.Frobenius.FrobAtPrime

/-! A residue identity on the fixed integral subring lifts to the entire
    absolute inertia group. This uses no finiteness of the top extension. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Ideal MulAction
open scoped Classical Pointwise

theorem inertia_adjust (H : Subgroup GI) [CompactSpace H] (Q : Ideal ZI) [Q.IsPrime]
    (τ : GI) (hτ : ∀ x : ZI, (∀ h : H, h.val • x=x) →
      Ideal.Quotient.mk Q (τ • x)=Ideal.Quotient.mk Q x) :
    ∃ u : H, ∀ x : ZI, Ideal.Quotient.mk Q ((τ*u.val) • x)=Ideal.Quotient.mk Q x := by
  let : TopologicalSpace ZI := ⊥
  let : DiscreteTopology ZI := ⟨rfl⟩
  let : ContinuousSMul GI ZI := integer_continuous
  let A := FixedPoints.subalgebra ℤ ZI H
  let P := Q.under A
  let : Q.LiesOver P := ⟨rfl⟩
  have he : Q.under A = (τ⁻¹ • Q).under A := by
    ext a
    rw [mem_under,mem_under,mem_pointwise_smul_iff_inv_smul_mem,inv_inv]
    change a.val ∈ Q ↔ τ • a.val ∈ Q
    rw [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem,hτ _ a.property]
  obtain ⟨h,hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G:=H) Q (τ⁻¹ • Q) he
  have hs : τ*h.val ∈ stabilizer GI Q := by
    rw [mem_stabilizer_iff,mul_smul]
    change τ • (h • Q) = Q
    exact (congrArg (fun I : Ideal ZI => τ • I) hh.symm).trans (smul_inv_smul τ Q)
  let g : stabilizer GI Q := ⟨_,hs⟩
  let φ : (ZI ⧸ Q) ≃ₐ[A ⧸ P] (ZI ⧸ Q) :=
    { __ := Ideal.Quotient.stabilizerHom Q (Q.under ℤ) GI g
      commutes' := by
        intro y
        obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk Q ((τ*h.val) • a.val) = Ideal.Quotient.mk Q a.val
        rw [mul_smul,show h.val • a.val=a.val from a.property h]
        exact hτ _ a.property }
  obtain ⟨v,hv⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G:=H) P Q φ
  refine ⟨h*v.val⁻¹,fun x => ?_⟩
  have e := DFunLike.congr_fun hv (Ideal.Quotient.mk Q (v.val.val⁻¹ • x))
  change Ideal.Quotient.mk Q (v.val.val • (v.val.val⁻¹ • x)) =
    Ideal.Quotient.mk Q ((τ*h.val) • (v.val.val⁻¹ • x)) at e
  rw [smul_inv_smul,← mul_smul,mul_assoc] at e
  exact e.symm

end ReciprocalSums.Frobenius
