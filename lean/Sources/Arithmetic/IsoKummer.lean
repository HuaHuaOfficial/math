import AstraIsoTate
import DotsTraceKummer

/-! Genuine Kummer classes from quadratic points on J map to the corresponding
    classes on E at every denominator. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraIso
open DotsCurve DotsCurve.Center AstraSelmer
open scoped Classical DotsCurve.Center.System TensorProduct
variable {m : ℚ} (hm : m≠0) (hl : m≠1) {χ : Quad ℚ} {σ : Γ ℚ}

abbrev overJ (m : ℚ) (χ : Quad ℚ) :=
  {P : AstraJ.Geom m (-1) // ∀ τ, χ τ=1 → AstraJ.act m (-1) τ P=P}

def toE (P : overJ m χ) : overQuadratic m χ :=
  ⟨dual hm hl rfl P.val, fun τ hτ =>
    (dual_action hm hl rfl τ P.val).symm.trans (congrArg (dual hm hl rfl) (P.property τ hτ))⟩

abbrev jPair (m : ℚ) (χ : Quad ℚ) := (nonsplit m (-1)).paired χ

theorem jKummer {P : overJ m χ} {g : Tate (jPair m χ).Sel}
    (hg : (jPair m χ).Kummer (P.val,AstraJ.act m (-1) σ P.val) g) :
    (pairSystem m χ).Kummer ((toE hm hl P).val,act m σ (toE hm hl P).val)
      ((pairMap χ (systemG hm hl)).onSel.comp g) := by
  have h := hg.push (pairMap χ (systemG hm hl))
  have e : (pairMap χ (systemG hm hl)).f (P.val,AstraJ.act m (-1) σ P.val) =
      ((toE hm hl P).val,act m σ (toE hm hl P).val) :=
    Prod.ext rfl (dual_action hm hl rfl σ P.val)
  rw [e] at h
  exact h

theorem paired_J_compat {P : overJ m χ} {g : Tate (jPair m χ).Sel}
    (hg : (jPair m χ).Kummer (P.val,AstraJ.act m (-1) σ P.val) g)
    {f : Tate (pairSystem m χ).Sel}
    (hf : (pairSystem m χ).Kummer ((toE hm hl P).val,act m σ (toE hm hl P).val) f) :
    f=(pairMap χ (systemG hm hl)).onSel.comp g := by
  apply tate_ext
  intro n
  exact (hf n).unique (jKummer hm hl hg n)

end G5.AstraIso
#print axioms G5.AstraIso.jKummer
#print axioms G5.AstraIso.paired_J_compat

