import DotsLocalGroup

/-! The explicit obstruction is the actual quotient of locally represented
rational squareclass pairs by the image of the rational point group.
No identification with abstract Galois cohomology is assumed. -/
namespace DotsCurve
open DotsCover
variable {m : ℚ}

abbrev Defect (hm : m≠0) (hl : m≠1) :=
  LocalClasses m hm hl ⧸ (descentHom hm hl).range

noncomputable def obstruction (hm : m≠0) (hl : m≠1) (u : PairRep m) : Defect hm hl :=
  QuotientAddGroup.mk (loc hm hl u)

theorem obstruction_zero (hm : m≠0) (hl : m≠1) (u : PairRep m) :
    obstruction hm hl u = 0 ↔ Cover m u.val.1 u.val.2 :=
  (QuotientAddGroup.eq_zero_iff _).trans (loc_in_range u)

theorem obstruction_add (hm : m≠0) (hl : m≠1) (u v : PairRep m) :
    obstruction hm hl (multiply hm hl u v) = obstruction hm hl u + obstruction hm hl v :=
  QuotientAddGroup.mk_add (descentHom hm hl).range (loc hm hl u) (loc hm hl v)

theorem obstruction_surj (hm : m≠0) (hl : m≠1) :
    Function.Surjective (obstruction hm hl) := by
  intro x
  obtain ⟨p,rfl⟩ := QuotientAddGroup.mk_surjective x
  refine Quotient.inductionOn p ?_
  exact fun u => ⟨u,rfl⟩

theorem defect_exponent (hm : m≠0) (hl : m≠1) (z : Defect hm hl) : z+z=0 := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← QuotientAddGroup.mk_add,local_exponent]
  rfl

theorem split_iff_defect_trivial (hm : m≠0) (hl : m≠1) :
    SplitHasse m ↔ Subsingleton (Defect hm hl) := by
  rw [all_iff_surjective hm hl]
  change Function.Surjective (descentHom hm hl) ↔ _
  rw [← AddMonoidHom.range_eq_top,← AddSubgroup.index_eq_one,AddSubgroup.index_eq_card,
    Nat.card_eq_one_iff_unique]
  exact ⟨And.left,fun h => ⟨h,⟨0⟩⟩⟩

theorem class_factorization (hm : m≠0) (hl : m≠1) :
    Nat.card (Classes m) = Nat.card (Defect hm hl) * Nat.card (ModTwo m) := by
  have hi : Nat.card (descentHom hm hl).range=Nat.card (ModTwo m) :=
    Nat.card_range_of_injective (descentHom_injective hm hl)
  rw [← hi]
  exact (descentHom hm hl).range.card_eq_card_quotient_mul_card_addSubgroup

instance localClasses_finite {hm : m≠0} {hl : m≠1} [Finite (Classes m)] :
    Finite (LocalClasses m hm hl) := ‹Finite (Classes m)›

theorem defect_finite (hm : m≠0) (hl : m≠1) [Finite (Classes m)] :
    Finite (Defect hm hl) := inferInstance

theorem defect_card (hm : m≠0) (hl : m≠1) [Finite (Classes m)] :
    Nat.card (Classes m) =
      Nat.card (Defect hm hl) * (4 * 2^Module.finrank ℤ (Points m)) := by
  rw [class_factorization hm hl,quotient_card hm hl]

theorem defect_le_two (hm : m≠0) (hl : m≠1) [Finite (Classes m)]
    (h8 : Nat.card (Classes m)≤8) : Nat.card (Defect hm hl)≤2 := by
  rw [defect_card hm hl] at h8
  have h : (1:ℕ)≤2^Module.finrank ℤ (Points m) := Nat.one_le_pow _ _ (by decide)
  have hi := Nat.mul_le_mul_left (Nat.card (Defect hm hl)) (Nat.mul_le_mul_left 4 h)
  omega

theorem rank_zero_iff_defect_two (hm : m≠0) (hl : m≠1) [Finite (Classes m)]
    (h8 : Nat.card (Classes m)=8) :
    Module.finrank ℤ (Points m)=0 ↔ Nat.card (Defect hm hl)=2 := by
  have hu := rank_at_most_one hm hl h8.le
  rw [defect_card hm hl] at h8
  constructor
  · intro he
    rw [he] at h8
    norm_num at h8
    omega
  intro hd
  by_contra hz
  rw [show Module.finrank ℤ (Points m)=1 by omega,hd] at h8
  norm_num at h8

end DotsCurve
#print axioms DotsCurve.obstruction_zero
#print axioms DotsCurve.obstruction_add
#print axioms DotsCurve.obstruction_surj
#print axioms DotsCurve.defect_exponent
#print axioms DotsCurve.split_iff_defect_trivial
#print axioms DotsCurve.class_factorization
#print axioms DotsCurve.defect_card
#print axioms DotsCurve.defect_le_two
#print axioms DotsCurve.rank_zero_iff_defect_two
