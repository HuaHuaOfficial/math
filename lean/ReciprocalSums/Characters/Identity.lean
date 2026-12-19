import ReciprocalSums.Characters.Test
import ReciprocalSums.Diophantine.HorizontalUnit

/-! High finite characters detect equality of bounded
one-variable series. No analytic continuation and no relative
primality at the integral model are assumed. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Horizontal
open PowerSeries IsLocalRing

variable {O : Type*} [CommRing O]

theorem edge_transpose (f : PowerSeries O) :
    edge ((swapVars O).symm (C f)) = f := by
  apply PowerSeries.ext
  intro i
  rw [edge,coeff_map]
  change constantCoeff (coeff i (flip (C f))) = coeff i f
  rw [←coeff_zero_eq_constantCoeff_apply,coeff_flip,coeff_zero_eq_constantCoeff_apply,
    constantCoeff_C]

theorem test_transpose (n : ℕ) :
    (swapVars O).symm (C (test X n)) = test X n :=
  (swapVars O).symm_apply_eq.mpr (swap_test n).symm

variable [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (maximalIdeal O) O]

def SameCharacters (h₂ : (2:O) ∈ maximalIdeal O) (f g : PowerSeries O) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, bounded _ (specialize h₂ n f) = bounded _ (specialize h₂ n g)

theorem same_of_characters (h₂ : (2:O) ∈ maximalIdeal O) {f g : PowerSeries O}
    (h : SameCharacters h₂ f g) : f = g := by
  have hX : PowerSeries.map (residue O) (constantCoeff (C X : Sheet O)) ≠ 0 := by
    rw [constantCoeff_C,map_X]
    exact X_ne_zero
  have hd : C X ∣ (swapVars O).symm (C (f-g)) := by
    apply sheet_division h₂ hX
    intro N
    obtain ⟨n,hn,he⟩ := h N
    obtain ⟨k,hk⟩ := IsLocalization.Away.exists_of_eq (2:RootRing O n) he
    have hv : test X n ∣ (2:PowerSeries O)^k * (f - g) := by
      rw [←specialize_kernel h₂ n,map_mul,map_sub,map_pow,map_ofNat,mul_sub,sub_eq_zero]
      exact hk
    have ht := map_dvd (swapVars O).symm (map_dvd C hv)
    rw [test_transpose,map_mul,map_pow,map_ofNat,map_mul,map_pow,map_ofNat] at ht
    obtain ⟨a,ha⟩ := ht
    exact ⟨n,hn,k,a,0,by rw [mul_zero,add_zero,ha]⟩
  have hz := map_dvd edge hd
  rw [edge_transpose,show edge (C X : Sheet O) = 0 by rw [edge,map_C,constantCoeff_X,map_zero],
    zero_dvd_iff] at hz
  exact sub_eq_zero.mp hz

end ReciprocalSums.EllipticCurves.Horizontal
