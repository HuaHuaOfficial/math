import DotsSample

/-! The rational 2-primary torsion on the selected curve is exactly the
four branch points. Quotient by their Kummer image gives two elements.
This quotient removes torsion, not all rational points. -/
namespace DotsCurve
open WeierstrassCurve DotsCover
variable {m : ℚ} {hm : m≠0} {hl : m≠1}

theorem not_half_torsion (hm : m≠0) (hl : m≠1)
    (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m))
    (P : Points m) (ht : P∈(byTwo (Points m)).ker) (hd : P∈doubled m) : P=0 := by
  change (2:ℕ) • P=0 at ht
  rw [two_smul] at ht
  obtain ⟨ha,hb⟩ := (doubled_iff hm hl P).mp hd
  cases P with
  | zero => rfl
  | some x y h =>
    have he := eq_neg_of_add_eq_zero_left ht
    rw [Affine.Point.neg_some,Affine.Point.some.injEq,neg_y] at he
    have hy : y=0 := by linear_combination he.2/2
    have hx : x=0 ∨ x=1 ∨ x=m := by
      simpa [hy,mul_eq_zero,sub_eq_zero,or_assoc] using (equation.mp h.1).symm
    rcases hx with hx|hx|hx
    · exact (hms (by simpa [adjusted,hx] using ha)).elim
    · exact (hls (by simpa [adjusted,hx] using hb)).elim
    · exact (hms (by simpa [adjusted,hx,hm] using ha)).elim

theorem primary_torsion (hm : m≠0) (hl : m≠1)
    (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m))
    (P : Points m) : (∃ n : ℕ, (2:ℕ)^n • P=0) ↔ (2:ℕ) • P=0 := by
  refine ⟨?_,fun h => ⟨1,by rwa [pow_one]⟩⟩
  rintro ⟨n,h⟩
  induction n with
  | zero =>
    rw [pow_zero,one_smul] at h
    rw [h,smul_zero]
  | succ n ih =>
    rw [pow_succ',mul_smul] at h
    by_cases hn : n=0
    · simpa only [hn,pow_zero,one_smul] using h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    apply ih
    exact not_half_torsion hm hl hms hls _ h
      ⟨(2:ℕ)^k • P,(by rw [pow_succ',mul_smul];rfl)⟩

noncomputable def torsionKummer (hm : m≠0) (hl : m≠1) :
    (byTwo (Points m)).ker →+ LocalClasses m hm hl :=
  (descentHom hm hl).comp ((QuotientAddGroup.mk' (doubled m)).comp (byTwo (Points m)).ker.subtype)

theorem torsionKummer_injective (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m)) :
    Function.Injective (torsionKummer hm hl) := by
  intro P Q hp
  have hq : (P.val : ModTwo m)=(Q.val : ModTwo m) := descentHom_injective hm hl hp
  have ht := (byTwo (Points m)).ker.add_mem
    ((byTwo (Points m)).ker.neg_mem P.property) Q.property
  exact Subtype.ext (neg_add_eq_zero.mp
    (not_half_torsion hm hl hms hls _ ht (QuotientAddGroup.eq.mp hq)))

theorem torsion_image_card (hm : m≠0) (hl : m≠1)
    (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m)) :
    Nat.card (torsionKummer hm hl).range=4 := by
  have h : Nat.card (torsionKummer hm hl).range=Nat.card (byTwo (Points m)).ker :=
    Nat.card_range_of_injective (torsionKummer_injective hms hls)
  exact h.trans (kernel_card hm hl)

abbrev ModBranch (hm : m≠0) (hl : m≠1) :=
  LocalClasses m hm hl ⧸ (torsionKummer hm hl).range

theorem mod_branch_card (hm : m≠0) (hl : m≠1)
    (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m)) (h8 : Nat.card (Classes m)=8) :
    Nat.card (ModBranch hm hl)=2 := by
  have h : Nat.card (Classes m)=Nat.card (ModBranch hm hl)*Nat.card (torsionKummer hm hl).range :=
    (torsionKummer hm hl).range.card_eq_card_quotient_mul_card_addSubgroup
  rw [h8,torsion_image_card hm hl hms hls] at h
  omega

end DotsCurve
#print axioms DotsCurve.not_half_torsion
#print axioms DotsCurve.primary_torsion
#print axioms DotsCurve.torsionKummer_injective
#print axioms DotsCurve.torsion_image_card
#print axioms DotsCurve.mod_branch_card
