import DotsConjugateSites

/-! A two-valued homomorphism on an open subgroup of Γℚ need not
be a homomorphism outside that subgroup.  All cochains are extended
as locally constant functions to Γℚ so that restriction requires
no change of topology. -/
noncomputable section
namespace DotsCurve.Tower
open AstraSelmer Filter
open scoped Classical Topology

def IsBit (H : Subgroup G) (q : G → Scalar) : Prop :=
  Loc q ∧ ∀ σ ∈ H, ∀ τ ∈ H, q (σ*τ)=q σ+q τ

variable {H : Subgroup G} {q : G → Scalar}

theorem IsBit.one (h : IsBit H q) : q 1=0 := by
  have he := h.2 1 H.one_mem 1 H.one_mem
  rw [one_mul] at he
  exact add_left_cancel (show q 1+q 1=q 1+0 by rw [add_zero];exact he.symm)

theorem IsBit.inv (h : IsBit H q) {σ} (hσ : σ∈H) : q σ⁻¹= -q σ := by
  apply eq_neg_of_add_eq_zero_right
  rw [←h.2 σ hσ _ (H.inv_mem hσ),mul_inv_cancel,h.one]

def cut (hq : IsBit H q) : Subgroup G where
  carrier := {x | x∈H ∧ q x=0}
  one_mem' := ⟨H.one_mem,hq.one⟩
  mul_mem' := by
    intro x y a b
    exact ⟨H.mul_mem a.1 b.1,by rw [hq.2 _ a.1 _ b.1,a.2,b.2,add_zero]⟩
  inv_mem' := by
    intro x a
    exact ⟨H.inv_mem a.1,by rw [hq.inv a.1,a.2,neg_zero]⟩

theorem cut_open (ho : IsOpen (H : Set G)) (hq : IsBit H q) :
    IsOpen (cut hq : Set G) :=
  ho.inter (IsLocallyConstant.iff_isOpen_fiber.mp ((IsLocallyConstant.iff_eventually_eq _).mpr hq.1) 0)

def Cup (q r : G → Scalar) : Function2 := fun σ τ => q σ * r τ

def adjust (c : Function2) (b : G → Scalar) : Function2 :=
  fun σ τ => c σ τ-(b σ+b τ-b (σ*τ))

theorem adjust_central {c : Function2} (hc : CentralTwo c)
    {b : G → Scalar} (hb : Loc b) : CentralTwo (adjust c b) := by
  constructor
  · intro p
    filter_upwards [hc.1 p,hb.pre continuous_fst p,hb.pre continuous_snd p,
      hb.pre continuous_mul p] with t e h₁ h₂ h₃
    unfold adjust
    rw [e,h₁,h₂,h₃]
  intro σ τ υ
  unfold adjust
  rw [mul_assoc]
  linear_combination hc.2 σ τ υ

theorem adjust_local {c : Function2} (hc : AllLocal H c)
    {b : G → Scalar} (hb : Loc b) : AllLocal H (adjust c b) := by
  intro v a
  obtain ⟨u,hu,h⟩ := hc v a
  let t := twistedRes v a
  refine ⟨fun σ => u σ-b (t σ),?_,?_⟩
  · intro σ
    filter_upwards [hu σ,hb.pre t.continuous σ] with τ e₁ e₂
    exact congrArg₂ (· - ·) e₁ e₂
  intro σ hσ τ hτ
  change adjust c b (t σ) (t τ)=_
  unfold adjust
  have he : c (t σ) (t τ)=u σ+u τ-u (σ*τ) := h σ hσ τ hτ
  rw [←map_mul,he]
  ring

theorem restore_split {c : Function2} {b : G → Scalar} (hb : Loc b)
    (hs : SplitOn H (adjust c b)) : SplitOn H c := by
  obtain ⟨u,hu,he⟩ := hs
  refine ⟨fun σ => b σ + u σ,?_,?_⟩
  · intro σ
    filter_upwards [hu σ,hb σ] with τ e₁ e₂
    rw [e₁,e₂]
  intro σ hσ τ hτ
  have e := he σ hσ τ hτ
  unfold adjust at e
  rw [sub_eq_iff_eq_add.mp e]
  ring

end DotsCurve.Tower
#print axioms DotsCurve.Tower.cut_open
#print axioms DotsCurve.Tower.adjust_central
#print axioms DotsCurve.Tower.adjust_local
#print axioms DotsCurve.Tower.restore_split
