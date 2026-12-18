import DotsPrimitiveTest
import DotsTameTransfer

/-! CP151. Character test in bounded series over the actual finite
cyclotomic algebra. The specialization sends 1+t to the primitive
2^(n+1)-st root of CP150. The quotient identification uses Mathlib's
Weierstrass theorem over the *coefficient* DVR, not a completeness
assumption about an unknown arithmetic family. -/
noncomputable section
namespace DotsCurve.Horizontal
open IsLocalRing PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
  [IsAdicComplete (maximalIdeal O) O]
  (h₂ : (2:O) ∈ maximalIdeal O)

def specialize (n : ℕ) : PowerSeries O →+* RootRing O n :=
  (distinguished O h₂ n).algEquivQuotient.symm.toRingHom.comp (Ideal.Quotient.mk _)

theorem specialize_polynomial (n : ℕ) (f : Polynomial O) :
    specialize h₂ n (f : PowerSeries O) = AdjoinRoot.mk (shift O n) f := by
  exact (distinguished O h₂ n).algEquivQuotient.symm_apply_apply
    (AdjoinRoot.mk (shift O n) f)

theorem specialize_generator (n : ℕ) : specialize h₂ n (1+X) = character O n := by
  have hx := specialize_polynomial h₂ n Polynomial.X
  rw [Polynomial.coe_X,AdjoinRoot.mk_X] at hx
  rw [map_add,map_one,hx,character]

theorem specialize_surj (n : ℕ) : Function.Surjective (specialize h₂ n) := by
  intro x
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨_,specialize_polynomial h₂ n f⟩

theorem specialize_kernel (n : ℕ) (z : PowerSeries O) :
    specialize h₂ n z = 0 ↔ test X n ∣ z := by
  let e := (distinguished O h₂ n).algEquivQuotient
  change e.symm (Ideal.Quotient.mk _ z) = 0 ↔ _
  rw [map_eq_zero_iff _ e.symm.injective,Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton,shift_coe]

def HorizontalDivisibility (L B : Sheet O) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, bounded _ (tame (specialize h₂ n) L) ∣
    bounded _ (tame (specialize h₂ n) B)

theorem high_of_characters {L B : Sheet O} (h : HorizontalDivisibility h₂ L B) :
    HighTests L B := by
  intro N
  obtain ⟨n,hn,he⟩ := h N
  exact ⟨n,hn,test_of_tame _ (specialize_surj h₂ n) (specialize_kernel h₂ n) he⟩

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.specialize_generator
#print axioms DotsCurve.Horizontal.specialize_kernel
#print axioms DotsCurve.Horizontal.high_of_characters
