import DotsShapiro
import DotsTraceKummer

/-! CP125. The index-two restriction matches every power-level
geometric primitive. It is a genuine comparison of Kummer classes,
not only equality of the ranks of two Selmer groups. -/
noncomputable section
namespace DotsCurve.Center
open AstraSelmer AddCommGroup
open scoped Classical DotsCurve.Center.System
namespace System
variable {D : System} {χ : Quad ℚ} {P : D.A} {n : ℕ} {x y : D.HSel χ}

def HLevel (D : System) (χ : Quad ℚ) (P : D.A) (n : ℕ) (x : D.HSel χ) : Prop :=
  ∃ (R : D.A) (f : D.hcycles χ), (2:ℕ)^n • R = P ∧ f.val = D.hdiff χ R ∧ D.hcls χ f = x

def HKummer (D : System) (χ : Quad ℚ) (P : D.A) (g : Tate (D.HSel χ)) : Prop :=
  ∀ n, D.HLevel χ P n (g (dyadicModuleEquiv (denominator n)))

theorem HLevel.unique (h : D.HLevel χ P n x) (h' : D.HLevel χ P n y) : x = y := by
  obtain ⟨R,f,hr,hf,rfl⟩ := h
  obtain ⟨S,g,hs,hg,rfl⟩ := h'
  rw [←sub_eq_zero,←map_sub]
  refine (D.hcls_zero χ _).mpr ⟨R-S,mem_primaryComponent.mpr ⟨n,?_⟩,?_⟩
  · rw [smul_sub,hr,hs,sub_self]
  change D.hdiff χ (R-S) = f.val-g.val
  rw [hf,hg,map_sub]

theorem Level.restrict {Q : (D.paired χ).A} {u : (D.paired χ).Sel}
    (h : (D.paired χ).Level Q n u) : D.HLevel χ Q.1 n (D.shapiro χ u) := by
  obtain ⟨R,f,hR,hf,rfl⟩ := h
  refine ⟨R.1,D.restrictHalf χ f,congrArg Prod.fst hR,?_,rfl⟩
  funext σ
  rw [D.restrict_apply,hf,D.hdiff_apply]
  by_cases h : χ σ = 1
  · rw [ite_eq_left h,ite_eq_left h]
    change (pairOp (χ σ) (D.ρ σ) R - (show D.A × D.A from R)).1 = _
    rw [pairOp,ite_eq_left h]
    rfl
  rw [ite_eq_right h,ite_eq_right h]

theorem Kummer.restrict {Q : (D.paired χ).A} {g : Tate (D.paired χ).Sel}
    (h : (D.paired χ).Kummer Q g) : D.HKummer χ Q.1 ((D.shapiro χ).comp g) :=
  fun n => (h n).restrict

theorem HKummer.unique {g f : Tate (D.HSel χ)}
    (hg : D.HKummer χ P g) (hf : D.HKummer χ P f) : g=f :=
  tate_ext fun n => (hg n).unique (hf n)
end System

theorem quadratic_kummer {m : ℚ} {χ : Quad ℚ} {s : Γ ℚ} (hs : χ s ≠ 1)
    (hm : m≠0) (hl : m≠1) (P : overQuadratic m χ) :
    ∃! g, (ordinary m).HKummer χ P.val g := by
  obtain ⟨g,hg,-⟩ := pairKummer_exists hm hl (paired_fixed hs P)
  exact ⟨_,System.Kummer.restrict hg,fun _ hf => hf.unique (System.Kummer.restrict hg)⟩

end DotsCurve.Center
#print axioms DotsCurve.Center.System.Level.restrict
#print axioms DotsCurve.Center.System.Kummer.restrict
#print axioms DotsCurve.Center.quadratic_kummer
