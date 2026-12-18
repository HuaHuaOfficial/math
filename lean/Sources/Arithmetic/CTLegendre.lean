import AstraCTSelmer

/-! Dimensions in the hypothesis of Corollary 1.3(ii) on the selected J′. -/
noncomputable section
namespace G5.CTSk
open DotsCurve
open scoped Classical
variable (m : ℚ)

theorem legendre_torsion : rationalTorsion (E m) 2 = (byTwo (Points m)).ker := rfl

private theorem binary_rank {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    {n : ℕ} (h : Nat.card V = 2^n) : Module.rank (ZMod 2) V = n := by
  have hfin := Nat.finite_of_card_ne_zero (h.trans_ne (pow_ne_zero n (by decide)))
  have he := Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=V)
  rw [h,Nat.card_eq_fintype_card,ZMod.card] at he
  have hf := (Nat.pow_right_inj (by decide : 1<2)).mp he.symm
  rw [← Module.finrank_eq_rank, hf]

theorem sample_dimensions {K : ℕ} {ε : ℚ} (s : Sample K ε m) :
    Module.rank (ZMod 2) (sel (legendre m) 2) = 3 ∧
    Module.rank (ZMod 2) (rationalTorsion (E m) 2) = 2 := by
  obtain ⟨_,h8,_,h4⟩ := AstraSelmer.sample_stage_count s
  constructor
  · have h : Nat.card (sel (legendre m) 2) = 2^3 := by
      rw [Nat.card_congr (legendre_selmer m).toEquiv]
      exact h8
    exact_mod_cast binary_rank h
  · have h : Nat.card (rationalTorsion (E m) 2) = 2^2 := h4
    exact_mod_cast binary_rank h

end G5.CTSk
#print axioms G5.CTSk.legendre_torsion
#print axioms G5.CTSk.sample_dimensions
