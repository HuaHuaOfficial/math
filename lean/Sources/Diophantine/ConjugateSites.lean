import DotsRawLift

/-! Conjugates of the decomposition groups matter when passing to
non-normal intermediate fields.  A single continuous global cocycle
which splits at the chosen embeddings splits at all their conjugates,
by an explicit cochain on the whole local Galois group. -/
noncomputable section
namespace DotsCurve.Tower
open AstraSelmer Filter
open scoped Classical Topology
abbrev G := Γ ℚ
abbrev Scalar := ZMod 2
abbrev Function2 := G → G → Scalar

def Loc {X V : Type} [TopologicalSpace X] (b : X → V) : Prop :=
  ∀ σ, ∀ᶠ τ in 𝓝 σ, b τ=b σ

def twistedRes (v : Site) (a : G) : Γ (atSite v) →ₜ* G where
  toFun σ := a * resGal (placeMap v) σ * a⁻¹
  map_one' := by rw [map_one,mul_one,mul_inv_cancel]
  map_mul' σ τ := by rw [map_mul];group
  continuous_toFun := by fun_prop

def SplitOn {X : Type} [Group X] [TopologicalSpace X]
    (H : Subgroup X) (c : X → X → Scalar) : Prop :=
  ∃ b : X → Scalar, Loc b ∧ ∀ σ ∈ H, ∀ τ ∈ H, c σ τ=b σ+b τ-b (σ*τ)

def AllLocal (H : Subgroup G) (c : Function2) : Prop :=
  ∀ v a, SplitOn (H.comap (twistedRes v a).toMonoidHom)
    (fun σ τ => c (twistedRes v a σ) (twistedRes v a τ))

theorem Loc.pre {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {b : X → V} (h : Loc b) {f : Y → X} (hf : Continuous f) :
    Loc (fun x => b (f x)) :=
  fun x => (hf.continuousAt (x:=x)).eventually (h (f x))

theorem central_pre {X : Type} [TopologicalSpace X] {c : Function2}
    (hc : CentralTwo c) {f g : X → G} (hf : Continuous f) (hg : Continuous g) :
    Loc (fun x => c (f x) (g x)) :=
  fun x => ((hf.prodMk hg).continuousAt (x:=x)).eventually (hc.1 (f x,g x))

theorem conjugate_identity {c : Function2} (hc : CentralTwo c) (a σ τ : G) :
    c (a*σ*a⁻¹) (a*τ*a⁻¹)=c σ τ+
      (c (a*σ*a⁻¹) a-c a σ)+(c (a*τ*a⁻¹) a-c a τ)-
      (c (a*(σ*τ)*a⁻¹) a-c a (σ*τ)) := by
  have h₁ := hc.2 a σ τ
  have h₂ := hc.2 (a*σ*a⁻¹) a τ
  have h₃ := hc.2 (a*σ*a⁻¹) (a*τ*a⁻¹) a
  rw [inv_mul_cancel_right] at h₂
  rw [inv_mul_cancel_right,show a*σ*a⁻¹*(a*τ*a⁻¹)=a*(σ*τ)*a⁻¹ by group] at h₃
  linear_combination h₁-h₂+h₃

theorem all_conjugates {c : Function2} (hc : CentralTwo c)
    (h : ∀ v : Site, CentralSplit (fun σ τ =>
      c (resGal (placeMap v) σ) (resGal (placeMap v) τ)))
    (H : Subgroup G) : AllLocal H c := by
  intro v a
  let r := resGal (placeMap v)
  let t := twistedRes v a
  obtain ⟨b,hb,e⟩ := h v
  refine ⟨fun σ => b σ+(c (t σ) a-c a (r σ)),?_,?_⟩
  · intro σ
    filter_upwards [hb σ,central_pre hc t.continuous (continuous_const (y:=a)) σ,
      central_pre hc (continuous_const (y:=a)) r.continuous σ] with τ h₁ h₂ h₃
    exact congrArg₂ (· + ·) h₁ (congrArg₂ (· - ·) h₂ h₃)
  intro σ _ τ _
  have hc' : c (t σ) (t τ)=c (r σ) (r τ)+
      (c (t σ) a-c a (r σ))+(c (t τ) a-c a (r τ))-
      (c (t (σ*τ)) a-c a (r (σ*τ))) := by
    change c (a*r σ*a⁻¹) (a*r τ*a⁻¹)=_+_+_-(c (a*r (σ*τ)*a⁻¹) a-_)
    rw [map_mul]
    exact conjugate_identity hc a (r σ) (r τ)
  have e' : c (r σ) (r τ)=b σ+b τ-b (σ*τ) := e σ τ
  change c (t σ) (t τ)=_
  rw [hc',e']
  ring

end DotsCurve.Tower
#print axioms DotsCurve.Tower.conjugate_identity
#print axioms DotsCurve.Tower.all_conjugates
