import AstraOneProportional
import AstraOneVisible

/-! Changing a generator by a two-adic unit preserves all finite
visibility tests and all inertia images, on the same cut group. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical

variable {H : Subgroup GI} {S : Finset ℕ} {φ ψ : H →* Dyadic} {a : ℤ_[2]}

theorem scale_mul (a b : ℤ_[2]) (x : Dyadic) :
    scale a (scale b x)=scale (a*b) x :=
  congrArg Multiplicative.ofAdd (mul_assoc a b x.toAdd).symm

theorem scale_one (x : Dyadic) : scale 1 x=x :=
  congrArg Multiplicative.ofAdd (one_mul x.toAdd)

theorem scale_surjective (u : ℤ_[2]ˣ) : Function.Surjective (scale u.val) := by
  intro x
  exact ⟨scale (u⁻¹).val x,by rw [scale_mul,Units.mul_inv,scale_one]⟩

theorem scale_unit_of_surjective (hs : Function.Surjective ((scale a).comp φ)) :
    IsUnit a := by
  obtain ⟨x,hx⟩ := hs (Multiplicative.ofAdd 1)
  have he : a*(φ x).toAdd=1 := congrArg Multiplicative.toAdd hx
  exact ⟨⟨a,(φ x).toAdd,he,(mul_comm _ _).trans he⟩,rfl⟩

theorem shave_scale (u : ℤ_[2]ˣ) (n : ℕ) (x : Dyadic) :
    shave n (scale u.val x)=1 ↔ shave n x=1 := by
  change digits n (u.val * x.toAdd)=0 ↔ digits n x.toAdd=0
  rw [map_mul]
  exact ⟨fun h => (u.isUnit.map (digits n)).mul_left_cancel
    (h.trans (mul_zero _).symm),fun h => by rw [h,mul_zero]⟩

theorem Visible.reversed (h : Visible H S φ) : Reversed φ :=
  ⟨h.1,h.2.2.2.1,h.2.2.1⟩

theorem Visible.scaled (h : Visible H S φ) (u : ℤ_[2]ˣ) :
    Visible H S ((scale u.val).comp φ) := by
  have hr := h.reversed.scaled u.val
  refine ⟨hr.1,(scale_surjective u).comp h.2.1,hr.2.2,hr.2.1,?_,?_⟩
  · intro Q hQ hc
    exact (scale_surjective u).comp (h.2.2.2.2.1 Q)
  intro q hq
  obtain ⟨hi,hf,⟨g,hg,he⟩⟩ := h.2.2.2.2.2 q hq
  have hn (x : H) (hx : φ x≠1) : ((scale u.val).comp φ) x≠1 :=
    fun e => hx (scale_injective u.ne_zero (e.trans (map_one _).symm))
  refine ⟨hi,fun x hx => ?_,g,hg,hn g he⟩
  obtain ⟨h₁,h₂⟩ := hf x hx
  exact ⟨mt (shave_scale u 2 (φ x)).mp h₁,hn x h₂⟩

def UniversalDirection (H : Subgroup GI) : Prop :=
  ∀ φ ψ : H →* Dyadic, Reversed φ → Function.Surjective φ →
    Reversed ψ → ∃! a : ℤ_[2], ψ=(scale a).comp φ

theorem scale_unique (hs : Function.Surjective φ) {a b : ℤ_[2]}
    (h : (scale a).comp φ=(scale b).comp φ) : a=b := by
  obtain ⟨x,hx⟩ := hs (Multiplicative.ofAdd 1)
  have he := DFunLike.congr_fun h x
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,hx] at he
  have hh : a*1=b*1 := congrArg Multiplicative.toAdd he
  simpa using hh

theorem OneSide.universal_or_lift {δ ω : ZI} [hn : (base δ).Normal]
    (A : OneSide δ ω) {d : ℕ} (hd : d.Prime) (hr : δ^2= -(d:ZI)) :
    UniversalDirection (base δ) ∨ GaussianLift δ A.i := by
  by_cases h : GaussianLift δ A.i
  · exact Or.inr h
  left
  intro φ ψ hc hs hc'
  obtain ⟨u,hu⟩ := (A.unit_or_lift hd hr hc hs).resolve_right h
  obtain ⟨a,ha⟩ := (A.factor_or_lift hd hr hc').resolve_right h
  have hh : ψ=(scale (a*(u⁻¹).val)).comp φ := by
    rw [ha,hu]
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,scale_mul,
      mul_assoc,Units.inv_mul,mul_one]
  exact ⟨_,hh,fun b hb => scale_unique hs (hb.symm.trans hh)⟩

theorem UniversalDirection.unit (h : UniversalDirection H)
    (hc : Reversed φ) (hs : Function.Surjective φ)
    (hc' : Reversed ψ) (hs' : Function.Surjective ψ) :
    ∃ u : ℤ_[2]ˣ, ψ=(scale u.val).comp φ := by
  obtain ⟨a,ha,_⟩ := h φ ψ hc hs hc'
  rw [ha] at hs'
  obtain ⟨u,hu⟩ := scale_unit_of_surjective hs'
  exact ⟨u,by rw [hu,ha]⟩

theorem UniversalDirection.visible (h : UniversalDirection H)
    (hv : Visible H S φ) (hc : Reversed ψ) (hs : Function.Surjective ψ) :
    Visible H S ψ := by
  obtain ⟨u,rfl⟩ := h.unit hv.reversed hv.2.1 hc hs
  exact hv.scaled u

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.OneSide.universal_or_lift
#print axioms G5.AstraOnePlace.UniversalDirection.visible

