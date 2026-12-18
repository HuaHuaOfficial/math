import AstraLogScale

/-! Integer threshold selection without real-power rounding. -/
open Filter Finset
open scoped Classical
noncomputable section
namespace AstraMean.Lattice

theorem upperCut_exists {X u q : ℕ} (hq : 3 ≤ q) (hu : 1 < u) (hs : (2*u)^q ≤ X) :
    ∃ z : ℕ, u ≤ z ∧ z ≤ X ∧ (u*z)^q * X ≤ X^q ∧ X^(q-2) < z^q := by
  have hu0 : 0 < u := by omega
  have hX : 0 < X := (pow_pos (by positivity) q).trans_le hs
  have hp : 0 < q := by omega
  have huq : u^q ≤ X := (Nat.pow_le_pow_left (by omega : u ≤ 2*u) q).trans hs
  have huX : u ≤ X := (Nat.le_self_pow hp.ne' _).trans huq
  let P := fun z : ℕ => (u*z)^q ≤ X^(q-1)
  let S := (range (X+1)).filter P
  have huS : u ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    change (u*u)^q ≤ _
    rw [mul_pow]
    exact (Nat.mul_le_mul huq huq).trans (by rw [← sq]; exact Nat.pow_le_pow_right hX (by omega))
  let hS : S.Nonempty := ⟨u,huS⟩
  let z := S.max' hS
  have huz : u ≤ z := le_max' _ _ huS
  obtain ⟨h1,h2⟩ := mem_filter.mp (show z ∈ S from max'_mem _ _)
  have hz := Nat.le_of_lt_succ (mem_range.mp h1)
  have hcut {w : ℕ} (hw : P w) : (u*w)^q * X ≤ X^q :=
    (Nat.mul_le_mul_right _ hw).trans_eq (by rw [← pow_succ,Nat.sub_add_cancel hp])
  have hmax : X^(q-1) < (u*(z+1))^q := by
    by_contra! he
    have hl : z+1 ≤ X := by
      apply (Nat.pow_le_pow_iff_left hp.ne').mp
      exact ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hu0) _).trans
        (Nat.le_mul_of_pos_right _ hX)).trans (hcut he)
    have hmem : z+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩
    exact Nat.not_succ_le_self z (le_max' _ _ hmem)
  refine ⟨z,huz,hz,hcut h2,?_⟩
  have hb : u*(z+1) ≤ 2*u*z := by
    rw [mul_comm 2 u,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hh : X^(q-1) < X*z^q := by
    refine (hmax.trans_le (Nat.pow_le_pow_left hb q)).trans_le ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ hs
  rw [show q-1 = q-2+1 by omega,pow_succ'] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

theorem cube_support {C X q z : ℕ} (hq : 7 ≤ q) (hX : 0 < X)
    (hc : C^q ≤ X) (hz : X^(q-2) < z^q) : C*X^2 < z^3 := by
  apply lt_of_not_ge
  intro he
  have h3 : (z^q)^3 ≤ (X^(q-2))^3 := by
    rw [← pow_mul,mul_comm q 3,pow_mul]
    refine (Nat.pow_le_pow_left he q).trans ?_
    rw [mul_pow]
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [← pow_mul,← pow_succ',← pow_mul]
    exact Nat.pow_le_pow_right hX (by omega)
  exact (not_le.mpr hz) ((Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp h3)

end AstraMean.Lattice
#check AstraMean.Lattice.upperCut_exists
#check AstraMean.Lattice.cube_support
#print axioms AstraMean.Lattice.upperCut_exists
#print axioms AstraMean.Lattice.cube_support
