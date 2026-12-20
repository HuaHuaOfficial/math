import ReciprocalSums.ScalarActions.Support
import ReciprocalSums.ScalarActions.Kernel

/-!
# An upper bound of eight for Mathlib's scalar Selmer group
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Scalar
open Ideal IsDedekindDomain HeightOneSpectrum
open scoped Classical

theorem group_count {G H : Type*} [Group G] [Group H] (f : G →* H)
    [Finite H] [Finite f.ker] :
    Finite G ∧ Nat.card G ≤ Nat.card H * Nat.card f.ker := by
  let e : G ≃ f.range × f.ker :=
    Subgroup.groupEquivQuotientProdSubgroup.trans
      (Equiv.prodCongr (QuotientGroup.quotientKerEquivRange f).toEquiv (Equiv.refl _))
  refine ⟨Finite.of_injective e e.injective,?_⟩
  rw [Nat.card_congr e,Nat.card_prod]
  exact Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] {p : ℕ} {r ω : A}

abbrev Dyadic (A K : Type*) [CommRing A] [IsDedekindDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] := supported K (dyadicPlaces A)

theorem scalar_bound (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (hp : p.Prime) (hm : p%8=7) (hr : r^2=-(p:A)) (hw : 2*ω=1+r) :
    Finite (Dyadic A K) ∧ Nat.card (Dyadic A K) ≤ 8 := by
  obtain ⟨hs,hs'⟩ := places_two hp hm hr hw
  obtain ⟨hk,hk'⟩ := small_kernel K (dyadicPlaces A) hp (by omega) hr hw
  obtain ⟨hf,hf'⟩ := group_count (valuationMap K (dyadicPlaces A))
  refine ⟨hf,hf'.trans ?_⟩
  rw [Nat.card_fun,show Nat.card (Multiplicative (ZMod 2))=2 by
    rw [Nat.card_eq_fintype_card];decide]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) hs') hk').trans_eq (by decide)

end ReciprocalSums.Arithmetic.Scalar
