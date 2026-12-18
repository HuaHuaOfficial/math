import DotsEvaluationCross
import DotsEvaluationSeparation

/-! CP178. The paired test on (τh)² = σ(h)h. We remove the conjugate
term using the degree-two characteristic polynomial, then use the
orbit condition twice. No joint spanning statement is assumed. -/
noncomputable section
namespace DotsCurve.Evaluation
open Matrix
variable {k G : Type*} [Field k] [Group G]

def Orbits (ρ : G →* M k) : Prop :=
  ∀ x : V k, x ≠ 0 → ∀ w : V k, w ≠ 0 → ∃ g, w ⬝ᵥ (ρ g *ᵥ x) ≠ 0

structure Setting (ρ : G →* M k) (H : Subgroup G) (σ : G ≃* G) : Prop where
  kernel : TrivialOn ρ H
  normal : H.Normal
  stable : ∀ h ∈ H, σ h ∈ H
  central : Sah ρ H
  simple : Orbits ρ
  involution : Function.Involutive σ
  distinct : ∃ g, (ρ g).det ≠ (ρ (σ g)).det

variable {ρ : G →* M k} {H : Subgroup G} {z : G → V k} {σ : G ≃* G}

theorem Orbits.through (ho : Orbits ρ) {x : V k} (hx : x ≠ 0)
    {T : M k} (hT : T ≠ 0) : ∃ g, T *ᵥ (ρ g *ᵥ x) ≠ 0 := by
  by_contra! he
  apply hT
  ext i j
  by_cases hi : T i = 0
  · exact congrFun hi j
  obtain ⟨g,hg⟩ := ho _ hx _ hi
  exact (hg (congrFun (he g) i)).elim

theorem Setting.vanish (s : Setting ρ H σ) (hz : Cross ρ z)
    {w : V k} (hw : ∀ h ∈ H, w ⬝ᵥ probe σ z h = 0) (c g : G)
    {h : G} (hh : h ∈ H) :
    w ⬝ᵥ (ρ c *ᵥ (separate (ρ g) (ρ (σ g)) *ᵥ z h)) = 0 := by
  have he (x : G) (hx : x ∈ H) :
      (w ᵥ* ρ c) ⬝ᵥ z x + (w ᵥ* ρ (σ c)) ⬝ᵥ z (σ x) = 0 := by
    have h₁ := s.normal.conj_mem x hx c
    have h₂ := hw _ h₁
    rw [hz.probe_eq s.kernel s.stable h₁,map_mul,map_mul,map_inv,
      hz.conj s.kernel c hx,hz.conj s.kernel (σ c) (s.stable _ hx),
      dotProduct_add,dotProduct_mulVec,dotProduct_mulVec] at h₂
    exact h₂
  have hc (x : G) (hx : x ∈ H) :
      (w ᵥ* ρ c) ⬝ᵥ (ρ g *ᵥ z x) + (w ᵥ* ρ (σ c)) ⬝ᵥ (ρ (σ g) *ᵥ z (σ x)) = 0 := by
    have h₁ := he _ (s.normal.conj_mem x hx g)
    rw [map_mul,map_mul,map_inv,hz.conj s.kernel g hx,
       hz.conj s.kernel (σ g) (s.stable _ hx)] at h₁
    exact h₁
  have hc₂ := hc _ (s.normal.conj_mem h hh g)
  rw [map_mul,map_mul,map_inv,hz.conj s.kernel g hh,
       hz.conj s.kernel (σ g) (s.stable _ hh)] at hc₂
  rw [dotProduct_mulVec]
  exact elimination (he h hh) (hc h hh) hc₂

theorem Setting.detect (s : Setting ρ H σ) (hz : Cross ρ z)
    (hn : ¬Boundary ρ z) : Detects H (probe σ z) := by
  intro w hw
  by_contra! h
  obtain ⟨x,hx,hz'⟩ := hz.detect s.kernel s.central hn
  obtain ⟨g,hg⟩ := separate_exists ρ s.involution s.distinct
  obtain ⟨a,ha⟩ := s.simple.through hz' hg
  obtain ⟨c,hc⟩ := s.simple _ ha w hw
  have he := s.vanish hz h c g (s.normal.conj_mem x hx a)
  rw [hz.conj s.kernel a hx] at he
  exact hc he

theorem Setting.rank {y : G → V k} (s : Setting ρ H σ) (hz : Cross ρ z) (hy : Cross ρ y)
    (hi : Independent ρ z y) :
    ∃ h ∈ H, wedge (probe σ z h) (probe σ y h) ≠ 0 := by
  apply rank_two (hz.probe_add s.kernel s.stable) (hy.probe_add s.kernel s.stable)
  exact fun a b hab => s.detect (hz.combine hy a b) (hi a b hab)

end DotsCurve.Evaluation
#print axioms DotsCurve.Evaluation.Setting.vanish
#print axioms DotsCurve.Evaluation.Setting.rank