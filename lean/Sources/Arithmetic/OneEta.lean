import AstraOneCycOnto
import AstraOneInertiaLaw

/-! The fixed unit coordinate in the two split disks. Its finite kernels
are the signs modulo the shifted level. No local reciprocity axiom. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical Topology

def pickUnit (u : ℤ_[2]ˣ) : GI := (cyc_surj u).choose

theorem cyc_pickUnit (u : ℤ_[2]ˣ) : cyc (pickUnit u)=u :=
  (cyc_surj u).choose_spec

namespace OneSide
variable {δ ω : ZI} {d : ℕ} [hn : (base δ).Normal] (A : OneSide δ ω)
  (hr : δ^2= -(d:ZI))

theorem realChar_eq (x y : GI) (he : cyc x=cyc y) : A.realChar hr x=A.realChar hr y := by
  apply div_eq_one.mp
  rw [←map_div]
  apply Multiplicative.toAdd.injective
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  change digits n (A.realChar hr (x/y)).toAdd=digits n 0
  rw [map_zero]
  have hf : shave n (A.realChar hr (x/y))=1 := by
    rw [A.realLevel_iff hr,realLevel_sign,map_div,he,div_self',Units.val_one,map_one]
    exact Or.inl rfl
  exact congrArg Multiplicative.toAdd hf

def eta : ℤ_[2]ˣ →* Dyadic where
  toFun u := A.realChar hr (pickUnit u)
  map_one' := (A.realChar_eq hr _ 1 (by rw [cyc_pickUnit,map_one])).trans (map_one _)
  map_mul' u v := (A.realChar_eq hr _ (pickUnit u*pickUnit v) (by
    rw [cyc_pickUnit,map_mul,cyc_pickUnit,cyc_pickUnit])).trans (map_mul _ _ _)

theorem eta_cyc (x : GI) : A.eta hr (cyc x)=A.realChar hr x :=
  A.realChar_eq hr _ x (cyc_pickUnit _)

theorem eta_digit (u : ℤ_[2]ˣ) (n : ℕ) :
    shave n (A.eta hr u)=1 ↔ digits (n+2) u.val=1 ∨ digits (n+2) u.val= -1 := by
  change shave n (A.realChar hr (pickUnit u))=1 ↔ _
  rw [A.realLevel_iff hr,realLevel_sign,cyc_pickUnit]

theorem eta_cont : Continuous (A.eta hr) := by
  apply digit_cont (fun x => (A.eta hr x).toAdd)
  intro n
  suffices hc : Continuous ((shave n).comp (A.eta hr)) from hc
  let V := (Units.map (digits (n+2)).toMonoidHom).ker
  apply continuous_of_open_subgroup _ (V:=V)
  · have hc : Continuous (digits (n+2)) := shave_cont _
    have he : (V : Set ℤ_[2]ˣ)=(fun u : ℤ_[2]ˣ => digits (n+2) u.val) ⁻¹' {1} := by
      ext u
      exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩
    rw [he]
    exact (isOpen_discrete _).preimage (hc.comp Units.continuous_val)
  intro u hu
  exact (A.eta_digit hr u n).mpr (Or.inl (congrArg Units.val hu))

theorem eta_surj : Function.Surjective (A.eta hr) := by
  have hc : Continuous (A.realChar hr) :=
    transfer_continuous _ _ _ _ (base_open δ) A.cont
  have hs := onto_unit (s:=A.g.val) _ hc (by rw [A.realChar_norm];exact isUnit_one)
  intro t
  obtain ⟨g,rfl⟩ := hs t
  exact ⟨cyc g,A.eta_cyc hr g⟩

theorem eta_on_inertia {Q : Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) 2]
    (hm : d%8=7) (hw : 2*ω=1+δ) {x : base δ} (hx : x ∈ localInertia Q (base δ)) :
    A.character x=if ω∈Q then A.eta hr (cyc x.val) else (A.eta hr (cyc x.val))⁻¹ := by
  rw [A.eta_cyc]
  exact A.character_inertia hm hr hw hx

theorem eta_formula (u : ℤ_[2]ˣ) (n : ℕ) :
    digits (n+3) (u.val^2) =
    (realLevel n A.g.val^(shave n (A.eta hr u)).toAdd.val).val := by
  obtain ⟨g,rfl⟩ := cyc_surj u
  rw [←realLevel_val,A.eta_cyc,A.realLevel_formula hr]

end OneSide
end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.OneSide.eta_digit
#print axioms G5.AstraOnePlace.OneSide.eta_cont
#print axioms G5.AstraOnePlace.OneSide.eta_surj
#print axioms G5.AstraOnePlace.OneSide.eta_on_inertia
