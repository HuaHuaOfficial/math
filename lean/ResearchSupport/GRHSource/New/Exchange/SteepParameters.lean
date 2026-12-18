import ResearchSupport.GRHSource.New.DiscreteSeries.RestrictionLemma
import ResearchSupport.GRHSource.New.Trace.GoodIdempotent

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: The chosen parameters satisfy the steepness hypothesis of the Laplace-method lemma. -/

local grind_pattern Data.w_add_gap_le => D.w a τ, D.w b τ

/-- For either grid z, one ordering e of the indices gives the signs and parameter of the node
(0, 0), offset 0, the shape `IsSteep` with bound w₀(τ) = `Data.w` 0 τ at every
infinite place τ. -/
lemma Data.exists_isSteep {P} (D : Data P) z : ∃ e : D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) ≃
  _, ∀ τ, IsSteep (D.gridParam z 0 0 0 τ) (D.w 0 τ) e := by
  let ν : D.GridIndex z 0 0 ≃ _ := D.gridNumber z
  use finSumFinEquiv.trans ((finCongr (by grind [n])).trans ν.symm), fun τ ↦ ?_
  have p x : D.gridSigns z 0 0 0 x = entrySign 0 0 (ν x + 1 - D.k) ∧ D.gridParam z 0 0 0 τ x =
    2 * D.rowParameter τ (ν x) + z.toNat := by cases z <;> aesop
  have hsq : D.h ^ 2 ≤ D.w 0 τ := by
    have hx : (1000 : ℝ) ≤ D.logX := by
      linarith only [(Data.c_ge (P := P)).1, D.scale.1, D.scale.2.1]
    have hh : (D.h : ℝ) ≤ Real.exp (40 * D.logX + 27) :=
      (le_abs_self _).trans (inferInstance : D.HasLogUpper D.h (40 * D.logX + 27)).out
    have hp : (D.h : ℝ) ^ 2 ≤ Real.exp (80 * D.logX + 54) := by
      rw [show Real.exp (80 * D.logX + 54) = Real.exp (40 * D.logX + 27) ^ (2 : ℕ) by
        rw [← Real.exp_nat_mul]; congr 1; ring]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2
    have hn : Real.exp (D.logB + (-D.logX₁)) ≤ D.nominalWeight τ :=
      (inferInstance : D.HasLogLower (D.nominalWeight τ) (D.logB + (-D.logX₁))).out
    have huv : (D.h : ℝ) ^ 2 ≤ D.nominalWeight τ :=
      hp.trans ((Real.exp_le_exp.mpr (by linarith only [hx, D.scale.2.2.1, D.scale.2.2.2.1])).trans hn)
    exact_mod_cast (show (D.h : ℝ) ^ 2 ≤ (D.w 0 τ : ℝ) from
      by linarith only [huv, D.nominalWeight_le_w_sub 0 τ, Nat.cast_nonneg (α := ℝ) D.h₂])
  have : D.w D.h τ ≤ 2 * D.w 0 τ := by grind
  have g
    y : let L := 2 * D.rowParameter τ (ν y) + z.toNat - 2 * (D.gridParam z 0 0 0 τ).lowestKType y
    let N := D.r + z.toNat; |L| ≤ N ∧
    (ν y + 1 < D.k → L + N = ↑(N + N ⊓ D.k - 1 - 2 * ν y - (N - D.k) % 2)) := by
    simp_rw [two_mul_lowestKType (hasGap_gridParam ..), twoRho, Finset.card_filter,
      reindex_equiv ν.symm, p, ν.apply_symm_apply, entrySign_eq]; generalize (ν y).1 = a
    induction D.r + _ <;> simp [Finset.univ_eq_empty, ↓Fin.sum_univ_castSucc,
      eq_ite_iff] at *; grind (splits:=20) [rowParameter]
  constructor <;> simp [StrictAnti, neg_one_pow_eq_ite] <;> norm_cast <;> grind [rowParameter, Bool,
    entrySign_eq]

-- Adapted from grh-compact for this module tree. See THIRD_PARTY.md and third_party/grh-compact/NOTICE.
