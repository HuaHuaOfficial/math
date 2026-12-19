import ReciprocalSums.Diophantine.PrimitiveTest

/-! When and only when needed here, impose the *extra*
unramified condition: 2 itself is a uniformizer. Then the character
algebra in the primitive polynomial construction is a domain. No such claim is used in the horizontal division arguments. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Horizontal
open Polynomial IsLocalRing
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem two_mem (h : Irreducible (2:O)) : (2:O) ∈ maximalIdeal O :=
  h.not_isUnit

theorem shifted_eisenstein (h : Irreducible (2:O)) (n : ℕ) :
    (shift O n).IsEisensteinAt (maximalIdeal O) := by
  have h0 : (shift O n).coeff 0 = 2 := by
    rw [←Polynomial.constantCoeff_apply,shift,test,map_add,map_pow,map_add,map_one,
      Polynomial.constantCoeff_apply,Polynomial.coeff_X_zero,add_zero,one_pow,one_add_one_eq_two]
  refine (shift_monic O n).isEisensteinAt_of_mem_of_notMem Ideal.IsPrime.ne_top'
    (distinguished O (two_mem h) n).mem ?_
  rw [h0,h.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  rintro ⟨c,hc⟩
  apply h.not_isUnit
  apply isUnit_of_dvd_one
  exact ⟨c,mul_left_cancel₀ h.ne_zero (by simpa only [pow_two,mul_assoc,mul_one] using hc)⟩

theorem shifted_irreducible (h : Irreducible (2:O)) (n : ℕ) :
    Irreducible (shift O n) :=
  (shifted_eisenstein h n).irreducible inferInstance (shift_monic O n).isPrimitive
    (by rw [shift_degree]; positivity)

theorem character_domain (h : Irreducible (2:O)) (n : ℕ) :
    IsDomain (RootRing O n) :=
  AdjoinRoot.isDomain_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp (shifted_irreducible h n))

end ReciprocalSums.EllipticCurves.Horizontal
