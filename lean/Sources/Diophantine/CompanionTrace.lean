import DotsCompanion

/-! CP139. For the chosen companions the rational trace from the
quadratic-field Selmer Tate module is an actual isomorphism. The
integral composite in the other direction is multiplication by two. -/
noncomputable section
namespace DotsCurve.Center
open AstraSelmer Module
open scoped Classical TensorProduct DotsCurve.Center.System
variable {m ε : ℚ} {K ℓ : ℕ} [Fact ℓ.Prime] {χ : Quad ℚ} {σ : Γ ℚ}

def diagonalSel (m : ℚ) (χ : Quad ℚ) : SelInf m →+ (pairSystem m χ).Sel :=
  ((ordinary m).diag χ).onSel.comp (ordinaryIso m).symm.toAddMonoidHom

theorem trace_diagonal (m : ℚ) (χ : Quad ℚ) (x : SelInf m) :
    traceSel m χ (diagonalSel m χ x) = (2:ℕ) • x := by
  let f := ((ordinary m).diag χ).comp ((ordinary m).tr χ)
  have hf (P) : f.f P = (2:ℕ) • P := (two_nsmul P).symm
  change (ordinaryIso m) (((ordinary m).tr χ).onSel
    (((ordinary m).diag χ).onSel ((ordinaryIso m).symm x))) = _
  rw [←System.Map.onSel_comp,System.Map.multiple f hf,map_nsmul,AddEquiv.apply_symm_apply]

variable (F : Type*) [Field F] [Algebra ℤ_[2] F]

theorem trace_rational_diagonal (m : ℚ) (χ : Quad ℚ) (x : RationalTate F (SelInf m)) :
    rationalMap F (traceSel m χ) (rationalMap F (diagonalSel m χ) x) = (2:ℕ) • x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]
  | tmul t z =>
    have h : (traceSel m χ).comp ((diagonalSel m χ).comp z) = (2:ℕ) • z := by
      apply AddMonoidHom.ext
      intro y
      rw [two_nsmul,AddMonoidHom.add_apply,←two_nsmul]
      exact trace_diagonal m χ (z y)
    rw [rationalMap_tmul,rationalMap_tmul,h,two_nsmul,TensorProduct.tmul_add,two_nsmul]

variable [CharZero F] [Module.Flat ℤ_[2] F]

def quadraticTraceIso (hs : χ σ ≠ 1) (ht : Subsingleton (Tate (twistSystem m χ).Sel)) :
    RationalTate F ((ordinary m).HSel χ) ≃ₗ[F] RationalTate F (SelInf m) :=
  ((ordinary m).shapiroRational χ F hs).symm.trans
    (LinearEquiv.ofBijective (rationalMap F (traceSel m χ)) ⟨trace_rational_injective F ht, by
      intro x
      refine ⟨(2:F)⁻¹ • rationalMap F (diagonalSel m χ) x,?_⟩
      rw [map_smul,trace_rational_diagonal,←Nat.cast_smul_eq_nsmul F,
        Nat.cast_ofNat,inv_smul_smul₀ (by norm_num)]⟩)

theorem companion_corank (s : Sample K ε m) (h : AstraTwisted.Companion (1-m) m ℓ)
    (hχ : Cuts (-(ℓ:ℚ)) χ) (hs : χ σ ≠ 1) :
    FiniteDimensional F (RationalTate F ((ordinary m).HSel χ)) ∧
    finrank F (RationalTate F ((ordinary m).HSel χ)) =
      finrank ℤ_[2] (Characters (SelInf m)) ∧
    finrank F (RationalTate F ((ordinary m).HSel χ)) ≤ 1 := by
  let e := quadraticTraceIso F hs (companion_tate s h hχ)
  obtain ⟨hf,he,hl⟩ := sample_rational_tate F s
  exact ⟨FiniteDimensional.of_injective e.toLinearMap e.injective,
    e.finrank_eq.trans he,e.finrank_eq.le.trans hl⟩

end DotsCurve.Center
#print axioms DotsCurve.Center.trace_diagonal
#print axioms DotsCurve.Center.trace_rational_diagonal
#print axioms DotsCurve.Center.quadraticTraceIso
#print axioms DotsCurve.Center.companion_corank
