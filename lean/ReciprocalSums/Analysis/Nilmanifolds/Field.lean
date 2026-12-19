import ReciprocalSums.Analysis.Nilmanifolds.Quartic
open Polynomial IntermediateField Module
open scoped IntermediateField
noncomputable section
namespace ReciprocalSums.Analysis.Nilmanifolds
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem odd_square {K E : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (hodd : Odd (finrank K E)) (a : K) (ha : IsSquare (algebraMap K E a)) : IsSquare a := by
  by_cases hz : a = 0
  · rw [hz]
    exact ⟨0,by simp⟩
  obtain ⟨n,hn⟩ := hodd
  obtain ⟨b,hb⟩ := ha
  have hh := congrArg (Algebra.norm K) hb
  rw [Algebra.norm_algebraMap,map_mul,hn,pow_succ,pow_mul] at hh
  refine ⟨Algebra.norm K b / a^n,?_⟩
  rw [div_mul_div_comm,←hh,←sq,←pow_mul,mul_comm 2 n]
  field_simp
  rw [pow_mul]

theorem odd_point {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (hodd : Odd (finrank ℚ E)) (F : ℚ[X]) (hd : F.natDegree ≤ 4)
    (hn : F.eval 0 < 0) (ht : F.coeff 4 < 0) (x : E) (hs : IsSquare (aeval x F)) :
    ∃ a b : ℚ, b^2 = F.eval a := by
  let L := ℚ⟮x⟯
  have hx := IsIntegral.of_finite ℚ x
  have hm := finrank_mul_finrank ℚ L E
  have heo := Nat.odd_mul.mp (hm.symm ▸ hodd : Odd (finrank ℚ L * finrank L E))
  have ho : Odd (minpoly ℚ x).natDegree := by
    rw [←IntermediateField.adjoin.finrank hx]
    exact heo.1
  have hmem : aeval x F ∈ L := by
    change aeval x F ∈ (ℚ⟮x⟯).toSubalgebra
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hx.isAlgebraic]
    exact aeval_mem_adjoin_singleton _ _
  let u : L := ⟨aeval x F,hmem⟩
  obtain ⟨v,hv⟩ := odd_square heo.2 u (show IsSquare (algebraMap L E u) from hs)
  have hv' : (v:E) ∈ (aeval (R:=ℚ) x).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval,
      ←adjoin_simple_toSubalgebra_of_isAlgebraic hx.isAlgebraic]
    exact v.property
  obtain ⟨w,hw⟩ := hv'
  change aeval x w = (v:E) at hw
  apply quartic_descent F hd hn ht (minpoly ℚ x) w ho
  apply minpoly.dvd
  rw [map_sub,map_pow,hw,sq]
  exact sub_eq_zero.mpr (congrArg (fun z : L => (z:E)) hv)

end ReciprocalSums.Analysis.Nilmanifolds
