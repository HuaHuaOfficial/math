import ReciprocalSums.LevelStructures.CrossKMark

/-! Integral trace comparison for the actual two-root presentation.
The argument takes place in the original System and never identifies
the rational action with that on a normalized Legendre curve. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves (byTwo dyadic_dichotomy layer)
open ReciprocalSums.EllipticCurves.Center Module
open ReciprocalSums.Selmer (Quad Γ DualTwo dual_two_corank)
open scoped Classical TensorProduct ReciprocalSums.EllipticCurves.Center.System
attribute [local instance] ReciprocalSums.EllipticCurves.Center.System.selmerModule ReciprocalSums.EllipticCurves.Center.System.hselmerModule
set_option synthInstance.maxHeartbeats 85000
set_option autoImplicit false
set_option maxHeartbeats 450000

variable {χ : Quad ℚ} {τ : Γ ℚ}

theorem companion_vanish (D : System) (h : ∀ z : (D.twist χ).Sel, (2:ℕ) • z=0) :
    Subsingleton (Tate (D.twist χ).Sel) := by
  have hz (f : Tate (D.twist χ).Sel) : f=0 := by
    ext x
    obtain ⟨y,rfl⟩ := dyadic_div (Nat.cast_ne_zero.mpr (show (2:ℕ)≠0 by decide)) x
    rw [Nat.cast_smul_eq_nsmul,map_nsmul,h]
    rfl
  exact ⟨fun f g => (hz f).trans (hz g).symm⟩

def sent (D : System) (hs : χ τ ≠ 1) : D.Sel →+ D.HSel χ :=
  (D.shapiroIso χ hs).toAddMonoidHom.comp (D.diag χ).onSel

theorem spent (D : System) (hs : χ τ ≠ 1) (x : D.Sel) :
    extracted (χ:=χ) (τ:=τ) D hs (sent (χ:=χ) (τ:=τ) D hs x) = (2:ℕ) • x := by
  let f := (D.diag χ).comp (D.tr χ)
  have hf (P) : f.f P = (2:ℕ) • P := (two_nsmul P).symm
  change (D.tr χ).onSel ((D.shapiroIso χ hs).symm
    ((D.shapiroIso χ hs) ((D.diag χ).onSel x))) = _
  rw [AddEquiv.symm_apply_apply,←System.Map.onSel_comp,System.Map.multiple f hf]

variable (F : Type*) [Field F] [Algebra ℤ_[2] F]

theorem spent_rational (D : System) (hs : χ τ ≠ 1) (x : RationalTate F D.Sel) :
    rationalMap (S:=D.HSel χ) (T:=D.Sel) F (extracted (χ:=χ) (τ:=τ) D hs) (rationalMap (S:=D.Sel) (T:=D.HSel χ) F (sent (χ:=χ) (τ:=τ) D hs) x) = (2:ℕ) • x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]
  | tmul t z =>
    have h : (extracted (χ:=χ) (τ:=τ) D hs).comp ((sent (χ:=χ) (τ:=τ) D hs).comp z) = (2:ℕ) • z := by
      apply AddMonoidHom.ext
      intro y
      rw [two_nsmul,AddMonoidHom.add_apply,←two_nsmul]
      exact spent D hs (z y)
    rw [rationalMap_tmul,rationalMap_tmul,h,two_nsmul,TensorProduct.tmul_add,two_nsmul]

variable [CharZero F] [Module.Flat ℤ_[2] F]

def pairedTraceIso (D : System) (hs : χ τ ≠ 1)
    (h : ∀ z : (D.twist χ).Sel, (2:ℕ) • z=0) :
    RationalTate F (D.HSel χ) ≃ₗ[F] RationalTate F D.Sel :=
  LinearEquiv.ofBijective (rationalMap (S:=D.HSel χ) (T:=D.Sel) F (extracted (χ:=χ) (τ:=τ) D hs))
    ⟨rationalMap_injective (S:=D.HSel χ) (T:=D.Sel) F (extracted (χ:=χ) (τ:=τ) D hs) (by decide : (4:ℕ) ≠ 0)
      (trace_paid D h hs), by
      intro x
      refine ⟨(2:F)⁻¹ • rationalMap (S:=D.Sel) (T:=D.HSel χ) F (sent (χ:=χ) (τ:=τ) D hs) x,?_⟩
      rw [map_smul,spent_rational,←Nat.cast_smul_eq_nsmul F,
        Nat.cast_ofNat,inv_smul_smul₀ (by norm_num)]⟩

structure BinaryCut (D : System) (χ : Quad ℚ) : Prop where
  small : FiniteDimensional F (RationalTate F (D.HSel χ))
  aligned : finrank F (RationalTate F (D.HSel χ)) = finrank ℤ_[2] (DualTwo D.Sel)
  width : finrank F (RationalTate F (D.HSel χ)) ≤ 1

theorem paired_low_system (D : System)
    (h2 : Nat.card (byTwo D.Sel).ker = 2)
    (hb : ∀ n : ℕ, Finite (layer D.Sel n) ∧ Nat.card (layer D.Sel n) ≤ 2^n)
    (hs : χ τ ≠ 1) (h : ∀ z : (D.twist χ).Sel, (2:ℕ) • z=0) :
    BinaryCut F D χ := by
  let e := pairedTraceIso (χ:=χ) (τ:=τ) F D hs h
  let _ := Nat.finite_of_card_ne_zero (h2.trans_ne (by decide))
  obtain ⟨hd,h1⟩ := dual_two_corank D.primary hb
  obtain ⟨hf,hr⟩ := tate_rank (S:=D.Sel) (dyadic_dichotomy D.primary h2.le)
  let _ := tate_regular (S:=D.Sel)
  have he : finrank F (RationalTate F (D.HSel χ)) = finrank ℤ_[2] (DualTwo D.Sel) :=
    e.finrank_eq.trans (finrank_baseChange.trans hr)
  exact ⟨FiniteDimensional.of_injective e.toLinearMap e.injective,he,he.le.trans h1⟩

variable {α β x y : ℚ}
theorem paired_low (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
    (h8 : Nat.card (Sel α β)=8) (hy : EveryChart α β x y) (hx : ¬ SplitChart α β x y)
    (hs : χ τ ≠ 1) (h : ∀ z : ((diagram α β).twist χ).Sel, (2:ℕ) • z=0) :
    BinaryCut F (diagram α β) χ :=
  paired_low_system (χ:=χ) (τ:=τ) F (diagram α β)
    (exact_layer ha hb hab h8 hy hx) (power_control ha hb hab h8 hy hx) hs h

end ReciprocalSums.CrossPrime.Triad
