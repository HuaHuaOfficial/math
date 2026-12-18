import DotsEvaluationProbe
import DotsSwitchIteration

/-! CP179. A bridge to square switching. The arithmetic realization
must transport both evaluations at the same group element into a
single adapted pair of matrices, with the same local basis. Only
nonzero evaluation of the first class is required to request this
realization; rank two is proved. -/
noncomputable section
namespace DotsCurve.Evaluation
open Matrix Switch IsLocalRing

variable {I R k G : Type*} [Fintype I] [DecidableEq I] [Field k] [Group G]

def Realizes (A : Matrix I I k) (i j : I) (v w : V k) : Prop :=
  ∃ (e : (k × k) ≃ₗ[k] V k) (x y : (Matrix.toLin' A).ker),
    e (plane A i j x) = v ∧ e (plane A i j y) = w

theorem Realizes.surjective {A : Matrix I I k} {i j : I} {v w : V k}
    (h : Realizes A i j v w) (hn : wedge v w ≠ 0) :
    Function.Surjective (plane A i j) := by
  obtain ⟨e,x,y,hx,hy⟩ := h
  rw [←hx,←hy] at hn
  intro u
  obtain ⟨t,ht⟩ := onto_of_wedge (e.toLinearMap.comp (plane A i j)) (x:=x) (y:=y) hn (e u)
  exact ⟨t,e.injective ht⟩

variable [CommRing R] [IsLocalRing R]

def Available (s : Set (Datum I R)) (d : Datum I R) (v w : V (ResidueField R)) : Prop :=
  ∃ (a e : Datum I R) (P Q : Matrix I I R) (i j : I),
    Datum.Change d a P Q ∧ Datum.Match a e i j ∧ e ∈ s ∧
    Realizes (a.M.map (residue R)) i j v w ∧
    Reciprocity (a.M.map (residue R)) (e.M.map (residue R)) i j

theorem Setting.step {ρ : G →* M (ResidueField R)} {H : Subgroup G}
    {z y : G → V (ResidueField R)} {σ : G ≃* G}
    {s : Set (Datum I R)} {d : Datum I R}
    (h : Setting ρ H σ) (hz : Cross ρ z) (hy : Cross ρ y) (hi : Independent ρ z y)
    (ha : ∀ x ∈ H, probe σ z x ≠ 0 → Available s d (probe σ z x) (probe σ y x)) :
    Datum.Step s d := by
  obtain ⟨x,hx,hw⟩ := h.rank hz hy hi
  have hn : probe σ z x ≠ 0 := by
    intro he
    exact hw (by rw [wedge,he]; simp)
  obtain ⟨a,e,P,Q,i,j,hc,hm,he,hr,hg⟩ := ha x hx hn
  exact ⟨a,e,P,Q,i,j,hc,hm,he,hr.surjective hw,hg⟩

end DotsCurve.Evaluation
#print axioms DotsCurve.Evaluation.Realizes.surjective
#print axioms DotsCurve.Evaluation.Setting.step