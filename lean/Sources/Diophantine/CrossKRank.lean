import DotsCrossKKummer
import DotsCrossKSel
import DotsMordell

/-! Exact rank alternatives for the given, unnormalized three-root curve.
Finite generation uses the canonical height descent on this curve. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open DotsCurve (byTwo two_index freePart free_rank)
open WeierstrassCurve Height G5.CTSk
open scoped Classical

variable {α β x y : ℚ} (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)

abbrev reduced (α β : ℚ) := Points α β ⧸ (byTwo (Points α β)).range

def weakEquiv (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) :
    reduced α β ≃+ (defect α β).ker := by
  change (Points α β ⧸ (nsmulAddMonoidHom 2 : Points α β →+ Points α β).range) ≃+ _
  rw [←kummer_kernel ha hb hab,←kummer_image ha hb hab]
  exact QuotientAddGroup.quotientKerEquivRange _

include ha hb hab

theorem finite_reduced [Finite (Sel α β)] : Finite (reduced α β) :=
  Finite.of_injective _ (weakEquiv ha hb hab).injective

theorem finite_generation [Finite (Sel α β)] : AddGroup.FG (Points α β) := by
  let _ : (E α β).IsElliptic := elliptic ha hb hab
  let _ := finite_reduced ha hb hab
  have hi : (byTwo (Points α β)).range.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨C,h⟩ := Affine.approx_parallelogram_law (E α β)
  refine AddCommGroup.fg_of_descent' hi (fun P => ?_) h
  rw [Affine.Point.naiveHeight_eq_logHeight]
  exact logHeight_nonneg _

theorem ker_size [Finite (Sel α β)] :
    Nat.card (defect α β).ker = 4 * 2^Module.finrank ℤ (Points α β) := by
  let _ : (E α β).IsElliptic := elliptic ha hb hab
  let _ := finite_generation ha hb hab
  let _ : Finite (AddCommGroup.torsion (Points α β)) := Affine.finite_torsion
  have ht : Nat.card (byTwo (Points α β)).ker = 4 := rational_torsion ha hb hab
  have he := two_index (G:=Points α β)
  rw [ht] at he
  exact (Nat.card_congr (weakEquiv ha hb hab).symm.toEquiv).trans he

theorem full_count [Finite (Sel α β)] :
    Nat.card (Sel α β) = Nat.card (Sha α β) * (4 * 2^Module.finrank ℤ (Points α β)) := by
  rw [card_exact ha hb hab,ker_size ha hb hab]

theorem binary_count (h8 : Nat.card (Sel α β) = 8) :
    Nat.card (Sha α β) * 2^Module.finrank ℤ (Points α β) = 2 := by
  let _ := Nat.finite_of_card_ne_zero (h8.trans_ne (by decide))
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
  rw [mul_left_comm,← full_count ha hb hab]
  exact h8

theorem small (h8 : Nat.card (Sel α β) = 8) :
    Module.finrank ℤ (Points α β) ≤ 1 ∧ Nat.card (Sha α β) ≤ 2 := by
  have he := binary_count ha hb hab h8
  have hl : Nat.card (Sha α β) ∣ 2 := ⟨_,he.symm⟩
  have hr : 2^Module.finrank ℤ (Points α β) ∣ 2 := ⟨_,he.symm.trans (mul_comm _ _)⟩
  refine ⟨?_,Nat.le_of_dvd (by decide) hl⟩
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^Module.finrank ℤ (Points α β) ≤ 2^1 from Nat.le_of_dvd (by decide) hr)

theorem zero_iff (h8 : Nat.card (Sel α β) = 8) :
    Module.finrank ℤ (Points α β) = 0 ↔ Nat.card (Sha α β) = 2 := by
  have he := binary_count ha hb hab h8
  constructor
  · intro h
    rwa [h,pow_zero,mul_one] at he
  intro h
  rw [h] at he
  have ht : 2^Module.finrank ℤ (Points α β) = 2^0 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp ht

theorem positive_iff (h8 : Nat.card (Sel α β) = 8) :
    0 < Module.finrank ℤ (Points α β) ↔ ∃ P : Points α β, ¬IsOfFinAddOrder P := by
  let _ := Nat.finite_of_card_ne_zero (h8.trans_ne (by decide))
  let _ := finite_generation ha hb hab
  rw [← free_rank,Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective p
    exact ⟨P,fun he => hp ((QuotientAddGroup.eq_zero_iff P).mpr ((AddCommGroup.mem_torsion P).mpr he))⟩
  rintro ⟨P,hP⟩
  exact ⟨QuotientAddGroup.mk P,fun he =>
    hP ((AddCommGroup.mem_torsion P).mp ((QuotientAddGroup.eq_zero_iff P).mp he))⟩


theorem all_iff (h8 : Nat.card (Sel α β) = 8) :
    (∀ x y : ℚ, EveryChart α β x y → SplitChart α β x y) ↔
    ∃ P : Points α β, ¬IsOfFinAddOrder P := by
  rw [split_all_iff ha hb hab,← positive_iff ha hb hab h8]
  have he := binary_count ha hb hab h8
  obtain ⟨hr,hs⟩ := small ha hb hab h8
  have hn : Nat.card (Sha α β) ≠ 0 := by
    intro h
    rw [h,zero_mul] at he
    contradiction
  have hz := zero_iff ha hb hab h8
  constructor
  · intro h
    have hu : Nat.card (Sha α β)=1 := Nat.card_of_subsingleton (0 : Sha α β)
    omega
  intro h
  exact (Nat.card_eq_one_iff_unique.mp (by omega : Nat.card (Sha α β)=1)).1

theorem from_point (h8 : Nat.card (Sel α β) = 8)
    (P : Points α β) (hp : ¬IsOfFinAddOrder P) (h : EveryChart α β x y) :
    SplitChart α β x y :=
  (all_iff ha hb hab h8).mpr ⟨P,hp⟩ _ _ h

theorem obstruction (h8 : Nat.card (Sel α β) = 8)
    (h : EveryChart α β x y) (hx : ¬SplitChart α β x y) :
    Module.finrank ℤ (Points α β)=0 ∧ Nat.card (Sha α β)=2 := by
  have hz : Module.finrank ℤ (Points α β)=0 := by
    by_contra hn
    obtain ⟨P,hP⟩ := (positive_iff ha hb hab h8).mp (Nat.pos_of_ne_zero hn)
    exact hx (from_point ha hb hab h8 P hP h)
  exact ⟨hz,(zero_iff ha hb hab h8).mp hz⟩

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.full_count
#print axioms DotsLift.CrossPrime.Triad.all_iff
#print axioms DotsLift.CrossPrime.Triad.from_point
#print axioms DotsLift.CrossPrime.Triad.obstruction
