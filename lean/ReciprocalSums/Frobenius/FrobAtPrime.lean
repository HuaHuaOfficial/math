import ReciprocalSums.Frobenius.FrobAbsolute

/-! Absolute Frobenius elements at an arbitrary prime of the ring
    of algebraic integers, by profinite decomposition-group surjectivity. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Ideal
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]

include hp in
theorem ZI_pow (x : ZI) : ∃ y : ZI, y^p=x := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x:AA) hp.out.pos
  have hi : IsIntegral ℤ y := IsIntegral.of_pow hp.out.pos (hy.symm ▸ x.property)
  exact ⟨⟨y,hi⟩,RingOfIntegers.ext hy⟩

theorem abs_frob_at (Q : Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) p] :
    ∃ σ : GI, ∀ x : ZI, Ideal.Quotient.mk Q (σ • x)=(Ideal.Quotient.mk Q x)^p := by
  let : TopologicalSpace ZI := ⊥
  let : DiscreteTopology ZI := ⟨rfl⟩
  let : ContinuousSMul GI ZI := integer_continuous
  let : Algebra.IsInvariant ℤ ZI GI := integer_invariant
  let P := Q.under ℤ
  let : Q.LiesOver P := ⟨rfl⟩
  have hb : Function.Bijective (frobenius (ZI ⧸ Q) p) := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      exact eq_zero_of_pow_eq_zero (show x^p=0 from hx)
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := ZI_pow (p:=p) a
    exact ⟨Ideal.Quotient.mk Q y,(map_pow _ _ _).symm⟩
  let e := RingEquiv.ofBijective _ hb
  have he : ∀ a : ℤ ⧸ P, e (algebraMap _ (ZI ⧸ Q) a) = algebraMap _ (ZI ⧸ Q) a := by
    intro a
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← (Int.cast_id : (↑z:ℤ)=z),map_intCast,map_intCast,map_intCast]
  obtain ⟨σ,hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G:=GI) P Q (AlgEquiv.ofRingEquiv he)
  refine ⟨σ.val,fun x => ?_⟩
  exact DFunLike.congr_fun hσ (Ideal.Quotient.mk Q x)

end ReciprocalSums.Frobenius
