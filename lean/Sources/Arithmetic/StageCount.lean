import DotsNegativeStage

/-!
# First-level Selmer groups for the selected Legendre curves

Both cardinalities refer to E m : y² = x(x−1)(x−m), the curve J′.
SelStage m 1 is the everywhere locally trivial preimage inside
continuous H¹ with coefficients in E m [2], not the two-torsion
of the infinite-level Selmer group.
-/
set_option autoImplicit false
noncomputable section
namespace AstraSelmer
open DotsCurve DotsCover
open scoped Classical
variable {K : ℕ} {ε m : ℚ}

theorem first_stage_card (hm : m≠0) (hl : m≠1) :
    Nat.card (SelStage m 1)=Nat.card (Classes m) :=
  Nat.card_congr (firstEquiv hm hl).symm.toEquiv

theorem stage_two_killed (x : SelStage m 1) : (2:ℕ) • x=0 := by
  obtain ⟨f,hf⟩ := finiteClass_surjective x.val
  have hz : (2:ℕ)^1 • f=0 := Subtype.ext f.property
  rw [pow_one] at hz
  apply Subtype.ext
  change (2:ℕ) • x.val=0
  rw [←hf,←map_nsmul,hz,map_zero]

theorem sample_stage_count (s : Sample K ε m) :
    Finite (SelStage m 1) ∧ Nat.card (SelStage m 1)=8 ∧
    Finite (byTwo (Points m)).ker ∧ Nat.card (byTwo (Points m)).ker=4 := by
  obtain ⟨hp,hq,-,-,-,-,-,-,h8,h4,-⟩ := s.gates
  have hs := (first_stage_card hp.ne' hq.ne).trans h8
  exact ⟨Nat.finite_of_card_ne_zero (hs.trans_ne (by decide)),hs,
    Nat.finite_of_card_ne_zero (h4.trans_ne (by decide)),h4⟩

end AstraSelmer
#print axioms AstraSelmer.first_stage_card
#print axioms AstraSelmer.stage_two_killed
#print axioms AstraSelmer.sample_stage_count
