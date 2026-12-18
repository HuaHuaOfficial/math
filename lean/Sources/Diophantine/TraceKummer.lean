import DotsOrdinarySystem
import DotsIntegralProjectors
import DotsSystemKummer
import DotsPointTate
import DotsQuadraticTrace

/-! CP115. Tracing genuine Kummer classes, including the two components
permuted by the quadratic character and the true ordinary Sel∞ target. -/
noncomputable section
namespace DotsCurve.Center
open AstraSelmer
open scoped Classical DotsCurve.Center.System
variable {m : ℚ} {χ : Quad ℚ}

abbrev pairSystem (m : ℚ) (χ : Quad ℚ) := (ordinary m).paired χ
abbrev twistSystem (m : ℚ) (χ : Quad ℚ) := (ordinary m).twist χ

def traceSel (m : ℚ) (χ : Quad ℚ) : (pairSystem m χ).Sel →+ SelInf m :=
  (toOriginal m).comp ((ordinary m).tr χ).onSel

theorem traceSel_kernel [Finite (twistSystem m χ).Sel] {x : (pairSystem m χ).Sel}
    (h : traceSel m χ x = 0) : (Nat.card (twistSystem m χ).Sel * 2) • x = 0 := by
  apply (ordinary m).trace_kernel χ x
  apply (ordinaryIso m).injective
  exact h.trans (map_zero _).symm

theorem paired_fixed {s : Γ ℚ} (hs : χ s ≠ 1) (P : overQuadratic m χ) :
    ∀ σ, (pairSystem m χ).ρ σ (P.val,act m s P.val) = (P.val,act m s P.val) := by
  intro σ
  by_cases h : χ σ = 1
  · change System.pairOp (χ σ) (actHom m σ) (P.val,act m s P.val) = _
    rw [System.pairOp,ite_eq_left h]
    change (act m σ P.val,act m σ (act m s P.val)) = _
    rw [P.property σ h, ←act_mul,
      coset_action P (σ:=σ*s) (τ:=s) (by rw [map_mul,h,one_mul])]
  have hh := (Int.units_eq_one_or (χ σ)).resolve_left h
  have hs' := (Int.units_eq_one_or (χ s)).resolve_left hs
  change System.pairOp (χ σ) (actHom m σ) (P.val,act m s P.val) = _
  rw [System.pairOp,ite_eq_right h]
  change (act m σ (act m s P.val),act m σ P.val) = _
  rw [←act_mul, P.property (σ*s) (by rw [map_mul,hh,hs'];simp),coset_action P (hh.trans hs'.symm)]

theorem pairKummer_exists (hm : m≠0) (hl : m≠1)
    {Q : (pairSystem m χ).A} (hQ : ∀ σ, (pairSystem m χ).ρ σ Q = Q) :
    ∃! g, (pairSystem m χ).Kummer Q g := by
  refine (pairSystem m χ).kummer_exists ?_ Q hQ
  rintro ⟨P,R⟩
  obtain ⟨Y,hY⟩ := geometric_half hm hl P
  obtain ⟨Z,hZ⟩ := geometric_half hm hl R
  exact ⟨(Y,Z),Prod.ext hY hZ⟩

theorem ordinary_level {P : Points m} {n : ℕ} {x : (ordinary m).Sel}
    (hx : (ordinary m).Level (base m P) n x) :
    LevelGraph n P (toOriginal m x).val := by
  obtain ⟨R,f,hR,hf,rfl⟩ := hx
  exact ⟨R,originalCycles m f,hR,Subtype.ext hf,rfl⟩

theorem trace_point {Q : (pairSystem m χ).A} (hQ : ∀ σ, (pairSystem m χ).ρ σ Q = Q) :
    ∃ T : Points m, base m T = ((ordinary m).tr χ).f Q := by
  apply (act_fixed _).mp
  intro σ
  exact (((ordinary m).tr χ).eq σ Q).symm.trans (congrArg _ (hQ σ))

theorem trace_kummer [AddGroup.FG (Points m)] (hm : m≠0) (hl : m≠1)
    {Q : (pairSystem m χ).A} {g : Tate (pairSystem m χ).Sel}
    (hg : (pairSystem m χ).Kummer Q g)
    {T : Points m} (hT : base m T = ((ordinary m).tr χ).f Q) :
    (traceSel m χ).comp g = pointTate hm hl T := by
  have hh := hg.push ((ordinary m).tr χ)
  rw [←hT] at hh
  apply tate_ext
  intro n
  rw [pointTate_apply]
  exact Subtype.ext (tensorKummer_at_fraction hm hl (ordinary_level (hh n))).symm

end DotsCurve.Center
#print axioms DotsCurve.Center.traceSel_kernel
#print axioms DotsCurve.Center.paired_fixed
#print axioms DotsCurve.Center.pairKummer_exists
#print axioms DotsCurve.Center.trace_point
#print axioms DotsCurve.Center.trace_kummer
