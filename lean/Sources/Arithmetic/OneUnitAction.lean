import AstraOneLocalCyc
import AstraOneSigned

/-! Exact signed action on units. The two restrictions to inertia
are the ordinary cyclotomic character and its inverse. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical Topology

variable {H : Subgroup GI} {ω : ZI} {θ : H →* Dyadic} {η : ℤ_[2]ˣ →* Dyadic}
  {Q : Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) 2]

def Anti {B : Type*} [Group B] [TopologicalSpace B] (φ : H →* B) : Prop :=
  Continuous φ ∧ (∀ x : H, x.val∈OddInertia H → φ x=1) ∧
    ∀ u ∉ H, ∀ x y : H, y.val=u*x.val*u⁻¹ → φ y=(φ x)⁻¹

theorem signed_anti (h : UnitDirection η) (hc : Reversed θ) : Anti (h.signed θ) := by
  refine ⟨h.signed_cont θ hc.1,?_,?_⟩
  · intro x hx
    have hy := hc.2.1 x hx
    obtain ⟨_,p,_,hp,hx'⟩ := hx
    apply h.equal
    · rw [h.signed_sign,cyc_trivial hp hx']
    rw [h.signed_eta,hy,map_one]
  intro u hu x y he
  apply h.equal
  · rw [h.signed_sign,digit_inverse,h.signed_sign,he,character_conj]
  rw [h.signed_eta,map_inv,h.signed_eta,hc.2.2 u hu x y he]

theorem LocalFormula.signed_inertia (h : LocalFormula ω θ η)
    {x : H} (hx : x ∈ localInertia Q H) :
    h.1.signed θ x=if ω∈Q then cyc x.val else (cyc x.val)⁻¹ := by
  apply h.1.equal
  · rw [h.1.signed_sign]
    split
    · rfl
    rw [digit_inverse]
  rw [h.1.signed_eta,h.2 Q x hx]
  split
  · rfl
  rw [map_inv]

theorem LocalFormula.signed_onto (h : LocalFormula ω θ η)
    (hi : ∀ x : GI, InQ Q x → x∈H) :
    Function.Surjective ((h.1.signed θ).comp (localInertia Q H).subtype) := by
  intro u
  obtain ⟨g,hg,he⟩ := cyc_at_inertia Q (if ω∈Q then u else u⁻¹)
  let x : H := ⟨g,hi _ hg⟩
  refine ⟨⟨x,hg⟩,?_⟩
  change h.1.signed θ x=u
  rw [h.signed_inertia (Q:=Q) (x:=x) hg,show x.val=g from rfl,he]
  by_cases hq : ω∈Q <;> simp [hq]

theorem local_member {d : ℕ} {δ : ZI} (hm : d%8=7) (hr : δ^2= -(d:ZI)) (he : base δ=H)
    (x : GI) (hx : InQ Q x) : x∈H := by
  rw [←he]
  exact primary_fix (σ:=x) ⟨Q,inferInstance,inferInstance,hx⟩ δ (-(d:ℤ))
    (by simpa using hr) (by omega)

theorem LocalFormula.signed_surj {d : ℕ} {δ : ZI} (h : LocalFormula ω θ η)
    (hm : d%8=7) (hr : δ^2= -(d:ZI)) (he : base δ=H) :
    Function.Surjective (h.1.signed θ) := by
  obtain ⟨P,hP,hc⟩ := prime_above Nat.prime_two
  intro u
  obtain ⟨x,hx⟩ := h.signed_onto (Q:=P) (local_member hm hr he) u
  exact ⟨x.val,hx⟩

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.signed_anti
#print axioms G5.AstraOnePlace.LocalFormula.signed_inertia
#print axioms G5.AstraOnePlace.LocalFormula.signed_onto
#print axioms G5.AstraOnePlace.LocalFormula.signed_surj
