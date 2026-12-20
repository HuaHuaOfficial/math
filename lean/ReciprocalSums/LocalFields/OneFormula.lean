import ReciprocalSums.LocalFields.OneEta
import ReciprocalSums.LocalFields.OneUnique

/-! The local formula belongs to any generator of the actual
anticyclotomic direction, using one fixed unit character at both places. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule
open scoped Classical

def UnitDirection (η : ℤ_[2]ˣ →* Dyadic) : Prop :=
  Continuous η ∧ Function.Surjective η ∧ ∀ (u : ℤ_[2]ˣ) (n : ℕ),
    shave n (η u)=1 ↔ digits (n+2) u.val=1 ∨ digits (n+2) u.val= -1

def LocalFormula {H : Subgroup GI} (ω : ZI) (θ : H →* Dyadic)
    (η : ℤ_[2]ˣ →* Dyadic) : Prop :=
  UnitDirection η ∧
  ∀ (Q : Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) 2] (x : H),
    x ∈ localInertia Q H → θ x=if ω∈Q then η (cyc x.val) else (η (cyc x.val))⁻¹

variable {H : Subgroup GI} {δ ω : ZI} {θ : H →* Dyadic} {η : ℤ_[2]ˣ →* Dyadic}
  {d : ℕ}

theorem LocalFormula.scaled (h : LocalFormula ω θ η) (u : ℤ_[2]ˣ) :
    LocalFormula ω ((scale u.val).comp θ) ((scale u.val).comp η) := by
  obtain ⟨⟨hc,hs,hk⟩,h⟩ := h
  refine ⟨⟨(scale_cont _).comp hc,(scale_surjective u).comp hs,?_⟩,?_⟩
  · intro v n
    rw [MonoidHom.comp_apply,shave_scale,hk]
  intro Q hQ hc x hx
  rw [MonoidHom.comp_apply,h Q x hx,MonoidHom.comp_apply]
  split
  · rfl
  rw [map_inv]

theorem LocalFormula.level {Q : Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) 2]
    (h : LocalFormula ω θ η) {x : H} (hx : x ∈ localInertia Q H) (n : ℕ) :
    shave n (θ x)=1 ↔ digits (n+2) (cyc x.val).val=1 ∨
      digits (n+2) (cyc x.val).val= -1 := by
  rw [←h.1.2.2,h.2 Q x hx]
  split
  · rfl
  rw [map_inv,inv_eq_one]

theorem OneSide.local_formula [hn : (base δ).Normal] (A : OneSide δ ω)
    (hd : d.Prime) (hm : d%8=7) (hr : δ^2= -(d:ZI)) (hw : 2*ω=1+δ)
    {φ : base δ →* Dyadic} (hc : Reversed φ) (hs : Function.Surjective φ) :
    ∃ η : ℤ_[2]ˣ →* Dyadic, LocalFormula ω φ η := by
  have h : LocalFormula ω A.character (A.eta hr) :=
    ⟨⟨A.eta_cont hr,A.eta_surj hr,A.eta_digit hr⟩,
      fun _ _ _ _ hx => A.eta_on_inertia hr hm hw hx⟩
  obtain ⟨u,rfl⟩ := (A.universal hd hm hr).unit (A.direction hr)
    A.surjective_character hc hs
  exact ⟨_,h.scaled u⟩

end ReciprocalSums.OnePlace
