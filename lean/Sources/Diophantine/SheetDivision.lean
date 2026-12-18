import DotsPowerTransverse

/-! CP144. The actual two-variable shape O[[u]][[t]] over any
mixed-characteristic DVR with residue characteristic two. Completeness
is not needed to deduce integral divisibility from quotient tests. -/
noncomputable section
namespace DotsCurve.Horizontal
open PowerSeries IsLocalRing IsDiscreteValuationRing

abbrev Sheet (O : Type*) [CommRing O] := PowerSeries (PowerSeries O)
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable [CharZero O]

omit [CharZero O] in
theorem residue_kernel {π : O} (hπ : Irreducible π) (a : O) :
    residue O a = 0 ↔ π ∣ a := by
  rw [residue_eq_zero_iff,hπ.maximalIdeal_eq,Ideal.mem_span_singleton]

theorem ramification {π : O} (hπ : Irreducible π) (h₂ : (2:O) ∈ IsLocalRing.maximalIdeal O) :
    π ∣ (2:O) ∧ ∃ e : ℕ, (2:O) ∣ π^e := by
  obtain ⟨e,he⟩ := associated_pow_irreducible (show (2:O) ≠ 0 by norm_num) hπ
  exact ⟨(residue_kernel hπ _).mp ((residue_eq_zero_iff _).mpr h₂),e,he.dvd⟩

theorem sheet_division (h₂ : (2:O) ∈ IsLocalRing.maximalIdeal O) {L B : Sheet O}
    (hL : PowerSeries.map (residue O) (constantCoeff L) ≠ 0)
    (hB : ∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ, belongs (test X n) L (2^k*B)) :
    L ∣ B := by
  obtain ⟨π,hπ⟩ := exists_irreducible O
  obtain ⟨ht,e,he⟩ := ramification hπ h₂
  exact power_division (PowerSeries.map (residue O)) (lift_kernel _ (residue_kernel hπ))
    (fun h => hπ.ne_zero (C_injective (h.trans (map_zero C).symm)))
    (by simpa only [map_ofNat] using map_dvd C ht)
    ⟨e,by simpa only [map_ofNat,map_pow] using map_dvd C he⟩ hL hB

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.ramification
#print axioms DotsCurve.Horizontal.sheet_division
