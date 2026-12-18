import DotsArithmeticFiber

/-! CP162. A nonvanishing reduction on the t=0 edge implies
nonvanishing at every bounded primitive specialization. -/
noncomputable section
namespace DotsCurve.Horizontal
open PowerSeries IsLocalRing

variable {O : Type*} [CommRing O]

theorem swap_edge_coeff (L : Sheet O) (i : ℕ) :
    constantCoeff (coeff i (swapVars O L)) = coeff i (constantCoeff L) := by
  change constantCoeff (coeff i (flip L)) = _
  rw [←coeff_zero_eq_constantCoeff_apply,coeff_flip,coeff_zero_eq_constantCoeff_apply]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]

def sampleAt (h₂ : (2:O) ∈ maximalIdeal O) (n : ℕ) (L : Sheet O) : Fiber O n :=
  bounded _ (tame (specialize h₂ n) L)

theorem tame_ne (h₂ : (2:O) ∈ maximalIdeal O) (n : ℕ) {L : Sheet O}
    (hL : PowerSeries.map (residue O) (constantCoeff L) ≠ 0) :
    tame (specialize h₂ n) L ≠ 0 := by
  intro hz
  apply hL
  apply PowerSeries.ext
  intro i
  have he : specialize h₂ n (coeff i (swapVars O L)) = 0 := by
    rw [←coeff_map]
    exact (congrArg (coeff i) hz).trans (map_zero _)
  obtain ⟨y,hy⟩ := (specialize_kernel h₂ n _).mp he
  have hr : residue O 2 = 0 := (residue_eq_zero_iff _).mpr h₂
  rw [coeff_map,map_zero,←swap_edge_coeff,hy,map_mul,test,map_add,map_pow,
    map_add,map_one,constantCoeff_X,add_zero,one_pow,one_add_one_eq_two,map_mul,hr,zero_mul]

theorem sample_ne (h : Irreducible (2:O)) (n : ℕ) {L : Sheet O}
    (hL : PowerSeries.map (residue O) (constantCoeff L) ≠ 0) :
    sampleAt (two_mem h) n L ≠ 0 := by
  let _ := character_domain h n
  have h₂ : (2:PowerSeries (RootRing O n)) ≠ 0 := by
    intro hz
    apply root_ne_two_zero h n
    simpa only [map_ofNat,map_zero] using congrArg constantCoeff hz
  exact fun hz => tame_ne (two_mem h) n hL
    (IsLocalization.injective (Fiber O n) (powers_le_nonZeroDivisors_of_noZeroDivisors h₂)
      (hz.trans (map_zero _).symm))

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.tame_ne
#print axioms DotsCurve.Horizontal.sample_ne