import AstraOneSignLift

/-! The signed anticyclotomic unit-valued character. The sign
comes from the actual action on the fourth roots of unity. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate Filter
open scoped Classical Topology

variable {H : Subgroup GI} {η : ℤ_[2]ˣ →* Dyadic}

namespace UnitDirection
variable (h : UnitDirection η) (θ : H →* Dyadic)

def liftUnit (x : H) : ℤ_[2]ˣ := (h.signed_unit (cyc x.val) (θ x)).choose

theorem liftUnit_spec (x : H) :
    digits 2 (h.liftUnit θ x).val=digits 2 (cyc x.val).val ∧ η (h.liftUnit θ x)=θ x :=
  (h.signed_unit (cyc x.val) (θ x)).choose_spec.1

def signed : H →* ℤ_[2]ˣ where
  toFun := h.liftUnit θ
  map_one' := by
    apply h.equal
    · rw [(h.liftUnit_spec θ _).1,Subgroup.coe_one,map_one]
    rw [(h.liftUnit_spec θ _).2,map_one,map_one]
  map_mul' x y := by
    apply h.equal
    · rw [(h.liftUnit_spec θ _).1,Subgroup.coe_mul,map_mul,Units.val_mul,Units.val_mul,
        map_mul,map_mul,(h.liftUnit_spec θ x).1,(h.liftUnit_spec θ y).1]
    rw [(h.liftUnit_spec θ _).2,map_mul,map_mul,(h.liftUnit_spec θ x).2,
      (h.liftUnit_spec θ y).2]

theorem signed_eta (x : H) : η (h.signed θ x)=θ x := (h.liftUnit_spec θ x).2

theorem signed_sign (x : H) :
    digits 2 (h.signed θ x).val=digits 2 (cyc x.val).val := (h.liftUnit_spec θ x).1

theorem signed_level (x y : H) (n : ℕ) :
    digits (n+2) (h.signed θ x).val=digits (n+2) (h.signed θ y).val ↔
      digits 2 (cyc x.val).val=digits 2 (cyc y.val).val ∧ shave n (θ x)=shave n (θ y) := by
  rw [h.level_iff,h.signed_sign,h.signed_sign,h.signed_eta,h.signed_eta]

theorem signed_cont (hc : Continuous θ) : Continuous (h.signed θ) := by
  apply Continuous.of_coeHom_comp
  apply digit_cont (fun x => (h.signed θ x).val)
  intro n
  apply continuous_iff_continuousAt.mpr
  intro x
  have hp : Continuous (fun y : H => digits 2 (cyc y.val).val) :=
    (show Continuous (digits 2) from shave_cont 2).comp
      (Units.continuous_val.comp (cyc_cont.comp continuous_subtype_val))
  have hq : Continuous (fun y : H => shave n (θ y)) := (shave_cont _).comp hc
  have ha : ∀ᶠ y in 𝓝 x, digits 2 (cyc y.val).val=digits 2 (cyc x.val).val :=
    hp.continuousAt.preimage_mem_nhds ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))
  have hb : ∀ᶠ y in 𝓝 x, shave n (θ y)=shave n (θ x) :=
    hq.continuousAt.preimage_mem_nhds ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))
  apply tendsto_const_nhds.congr'
  filter_upwards [ha,hb] with y h₁ h₂
  have he := (h.signed_level θ y x n).mpr ⟨h₁,h₂⟩
  exact ((digit_ratio _ _ n).mp (lower_unity (by omega : n≤n+2)
    ((digit_ratio _ _ (n+2)).mpr he))).symm

end UnitDirection
end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.UnitDirection.signed_level
#print axioms G5.AstraOnePlace.UnitDirection.signed_cont
