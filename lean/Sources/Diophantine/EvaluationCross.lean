import DotsEvaluationPlane

/-! CP176. Twisted crossed cocycles and restriction to the product
kernel. A scalar only has to be central modulo that kernel. -/
noncomputable section
namespace DotsCurve.Evaluation
open Matrix

variable {k G : Type*} [Field k] [Group G]

def Cross (ρ : G →* M k) (z : G → V k) : Prop :=
  ∀ g h, z (g*h) = z g + ρ g *ᵥ z h

def Boundary (ρ : G →* M k) (z : G → V k) : Prop :=
  ∃ v : V k, ∀ g, z g = ρ g *ᵥ v - v

def Independent (ρ : G →* M k) (z w : G → V k) : Prop :=
  ∀ a b : k, a ≠ 0 ∨ b ≠ 0 → ¬Boundary ρ (fun g => a • z g + b • w g)

def TrivialOn (ρ : G →* M k) (H : Subgroup G) : Prop :=
  ∀ h ∈ H, ρ h = 1

def Sah (ρ : G →* M k) (H : Subgroup G) : Prop :=
  ∃ (r : G) (c : k), c ≠ 1 ∧ ρ r = c • 1 ∧ ∀ g, ∃ h ∈ H, r*g = h*(g*r)

def probe (σ : G ≃* G) (z : G → V k) (h : G) := z (σ h*h)

variable {ρ : G →* M k} {H : Subgroup G} {z w : G → V k} {σ : G ≃* G}

theorem Cross.combine (hz : Cross ρ z) (hw : Cross ρ w) (a b : k) :
    Cross ρ (fun g => a • z g + b • w g) := by
  intro g h
  dsimp only
  rw [hz g h,hw g h,smul_add,smul_add,mulVec_add,mulVec_smul,mulVec_smul]
  abel

theorem Cross.add (hz : Cross ρ z) (hk : TrivialOn ρ H) : AdditiveOn H z := by
  intro x hx y _
  rw [hz x y,hk x hx,one_mulVec]

theorem Cross.detect (hz : Cross ρ z) (hk : TrivialOn ρ H)
    (hc : Sah ρ H) (hn : ¬Boundary ρ z) : ∃ h ∈ H, z h ≠ 0 := by
  by_contra! he
  obtain ⟨r,c,hnc,hρ,hr⟩ := hc
  apply hn
  refine ⟨(c-1)⁻¹ • z r,fun g => ?_⟩
  obtain ⟨h,hh,hg⟩ := hr g
  have eq := congrArg z hg
  rw [hz r g,hρ,smul_mulVec,one_mulVec,hz h (g*r),he h hh,hk h hh,one_mulVec,
    zero_add,hz g r] at eq
  rw [mulVec_smul,←smul_sub]
  have hs : ρ g *ᵥ z r - z r = (c-1) • z g := by
    rw [sub_smul,one_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (ρ g *ᵥ z r),add_comm (c • z g)]; exact eq.symm)
  rw [hs,inv_smul_smul₀ (sub_ne_zero.mpr hnc)]

theorem Cross.conj (hz : Cross ρ z) (hk : TrivialOn ρ H) (g : G)
    {h : G} (hh : h ∈ H) : z (g*h*g⁻¹) = ρ g *ᵥ z h := by
  have he := hz (g*h*g⁻¹) g
  have hc : ρ (g*h*g⁻¹) = 1 := by
    rw [map_mul,map_mul,hk _ hh,mul_one,←map_mul,mul_inv_cancel,map_one]
  rw [inv_mul_cancel_right,hc,one_mulVec,hz g h,add_comm (z g)] at he
  exact (add_right_cancel he).symm

theorem Cross.probe_eq (hz : Cross ρ z) (hk : TrivialOn ρ H)
    (hs : ∀ h ∈ H, σ h ∈ H) {h : G} (hh : h ∈ H) :
    probe σ z h = z h + z (σ h) := by
  rw [probe,hz,hk _ (hs h hh),one_mulVec,add_comm]

theorem Cross.probe_add (hz : Cross ρ z) (hk : TrivialOn ρ H)
    (hs : ∀ h ∈ H, σ h ∈ H) : AdditiveOn H (probe σ z) := by
  intro g hg h hh
  rw [hz.probe_eq hk hs (H.mul_mem hg hh),hz.probe_eq hk hs hg,hz.probe_eq hk hs hh,
    map_mul,hz.add hk g hg h hh,hz.add hk _ (hs _ hg) _ (hs _ hh)]
  abel

end DotsCurve.Evaluation
#print axioms DotsCurve.Evaluation.Cross.detect
#print axioms DotsCurve.Evaluation.Cross.probe_add