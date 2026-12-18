import DotsCrossKSel

/-! Explicit conditional specialization, kept out of the unconditional
height and Kummer chain.  The literature statement is an argument. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open G5.CTSk
open scoped Classical
variable {α β x y : ℚ} (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
private theorem at_model (ct : Corollary13ii) (p : ℕ) [Fact p.Prime]
    {W : WeierstrassCurve.Affine ℚ} (P : Presentation W) (he : W.IsElliptic) :
    Module.rank (ZMod p) (sel P p) ≤ Module.rank (ZMod p) (rationalTorsion W p) + 1 →
    Subsingleton (shaP P p) ∧
      Module.rank ℤ W.Point + Module.rank (ZMod p) (rationalTorsion W p) =
        Module.rank (ZMod p) (sel P p) := by
  have h : P = canonical W := (canonical_eq P).symm
  subst P
  exact ct p W he

include ha hb hab

theorem of_corollary (ct : Corollary13ii) (h8 : Nat.card (Sel α β)=8) :
    Subsingleton (Sha α β) ∧ Module.rank ℤ (Points α β) + 2 = 3 := by
  obtain ⟨hs,ht⟩ := dimensions ha hb hab h8
  have h := at_model ct 2 (tri α β) (elliptic ha hb hab)
  erw [hs,ht] at h
  exact h (by norm_num)

theorem split_of_corollary (ct : Corollary13ii) (h8 : Nat.card (Sel α β)=8)
    (h : EveryChart α β x y) : SplitChart α β x y :=
  (split_all_iff ha hb hab).mpr (of_corollary ha hb hab ct h8).1 _ _ h

end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.of_corollary
#print axioms DotsLift.CrossPrime.Triad.split_of_corollary
