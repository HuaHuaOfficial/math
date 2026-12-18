import DotsMordell

/-! For the actual split rational curve, #E(ℚ)/2 = 4⋅2^rank.
The factor four is computed on the actual three finite branches and O.
This is independent of any no-four-torsion or nonsquareness condition. -/
namespace DotsCurve
open DotsCover WeierstrassCurve
variable {m : ℚ}

private abbrev labels (m : ℚ) := ↥({0,1,m} : Finset ℚ)

private theorem label_smooth (hm : m≠0) (hl : m≠1) (x : labels m) :
    (E m).Nonsingular x.val 0 := by
  rw [smooth hm hl,zero_pow (by decide : 2≠0),eq_comm]
  have h := x.property
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc,Finset.mem_insert,Finset.mem_singleton] using h

private def branch (hm : m≠0) (hl : m≠1) :
    Option (labels m) → (byTwo (Points m)).ker
  | none => ⟨0,map_zero _⟩
  | some x => ⟨.some x.val 0 (label_smooth hm hl x), by
      change (2:ℕ) • (_ : Points m) = 0
      rw [two_smul]
      exact Affine.Point.add_self_of_Y_eq (by rw [neg_y,neg_zero])⟩

private theorem branch_inj (hm : m≠0) (hl : m≠1) :
    Function.Injective (branch hm hl) := by
  intro i j h
  have hh := congrArg (fun z : (byTwo (Points m)).ker => z.val) h
  cases i <;> cases j
  · rfl
  · exact (Affine.Point.some_ne_zero _ hh.symm).elim
  · exact (Affine.Point.some_ne_zero _ hh).elim
  · simp only [branch,Affine.Point.some.injEq] at hh
    exact congrArg some (Subtype.ext hh.1)

private theorem branch_surj (hm : m≠0) (hl : m≠1) :
    Function.Surjective (branch hm hl) := by
  rintro ⟨P,hP⟩
  change (2:ℕ) • P=0 at hP
  rw [two_smul] at hP
  cases P with
  | zero => exact ⟨none,rfl⟩
  | some x y h =>
    have he := eq_neg_of_add_eq_zero_left hP
    rw [Affine.Point.neg_some,Affine.Point.some.injEq,neg_y] at he
    have hy : y=0 := by linear_combination he.2 / 2
    subst y
    have hx := (equation.mp h.1).symm
    have hmem : x∈({0,1,m}:Finset ℚ) := by
      simpa [mul_eq_zero,sub_eq_zero,or_assoc] using hx
    exact ⟨some ⟨x,hmem⟩,rfl⟩

theorem kernel_card (hm : m≠0) (hl : m≠1) :
    Nat.card (byTwo (Points m)).ker = 4 := by
  rw [← Nat.card_eq_of_bijective _ ⟨branch_inj hm hl,branch_surj hm hl⟩]
  have h0 : (0:ℚ)∉({1,m}:Finset ℚ) := by simp [hm.symm]
  have h1 : (1:ℚ)∉({m}:Finset ℚ) := by simp [hl.symm]
  unfold labels
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_coe,
    Finset.card_insert_of_notMem h0,Finset.card_insert_of_notMem h1,Finset.card_singleton]

theorem quotient_card (hm : m≠0) (hl : m≠1) [Finite (Classes m)] :
    Nat.card (ModTwo m) = 4*2^Module.finrank ℤ (Points m) := by
  let _ : (E m).IsElliptic := elliptic hm hl
  let _ := mordell_weil hm hl
  let _ : Finite (AddCommGroup.torsion (Points m)) := Affine.finite_torsion
  exact (two_index (G := Points m)).trans (by rw [kernel_card hm hl])

theorem rank_positive_iff (hm : m≠0) (hl : m≠1) [Finite (Classes m)] :
    0 < Module.finrank ℤ (Points m) ↔ ∃ P : Points m, ¬IsOfFinAddOrder P := by
  let _ := mordell_weil hm hl
  rw [← free_rank,Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective p
    exact ⟨P,fun he => hp ((QuotientAddGroup.eq_zero_iff P).mpr ((AddCommGroup.mem_torsion P).mpr he))⟩
  rintro ⟨P,hP⟩
  exact ⟨QuotientAddGroup.mk P,fun he =>
    hP ((AddCommGroup.mem_torsion P).mp ((QuotientAddGroup.eq_zero_iff P).mp he))⟩

theorem rank_or_card (hm : m≠0) (hl : m≠1) [Finite (Classes m)] :
    8 ≤ Nat.card (ModTwo m) ↔ 0 < Module.finrank ℤ (Points m) := by
  rw [quotient_card hm hl]
  constructor
  · intro h
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at h
    norm_num at h
  intro h
  have hx : (2:ℕ)^1 ≤ 2^Module.finrank ℤ (Points m) :=
    Nat.pow_le_pow_right (by decide) h
  omega

theorem rank_at_most_one (hm : m≠0) (hl : m≠1) [Finite (Classes m)]
    (h8 : Nat.card (Classes m) ≤ 8) :
    Module.finrank ℤ (Points m) ≤ 1 := by
  by_contra! h
  have hi := (card_le hm hl).trans h8
  rw [quotient_card hm hl] at hi
  have hx : (2:ℕ)^2 ≤ 2^Module.finrank ℤ (Points m) :=
    Nat.pow_le_pow_right (by decide) h
  omega

end DotsCurve
#print axioms DotsCurve.kernel_card
#print axioms DotsCurve.quotient_card
#print axioms DotsCurve.rank_positive_iff
#print axioms DotsCurve.rank_or_card
#print axioms DotsCurve.rank_at_most_one
