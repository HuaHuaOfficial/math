import AstraOneCalibrated

/-! Exact control of every continuous finite abelian anticyclotomic
quotient of exponent dividing 2^n by the signed level n+2. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical Topology

theorem cyc_fixes_i {i : ZI} {x : GI} (hi : i^2= -1)
    (hx : digits 2 (cyc x).val=1) : x • i=i := by
  have hi' : i^(2^2:ℕ)=1 := by
    rw [show (2^2:ℕ)=2*2 by rfl,pow_mul,hi]
    norm_num
  rw [power_of_cyc hi',hx,show (1:ZMod (2^2)).val=1 by decide,pow_one]

variable {d n : ℕ} {δ ω : ZI} {H : Subgroup GI} {η : ℤ_[2]ˣ →* Dyadic}
  {B : Type*} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B] [Finite B]

theorem OneSide.unit_controls [hn : (base δ).Normal] (A : OneSide δ ω)
    (hd : d.Prime) (hm : d%8=7) (hr : δ^2= -(d:ZI))
    {θ : base δ →* Dyadic} (hc : Reversed θ) (hs : Function.Surjective θ)
    (h : UnitDirection η) (hp : ∀ y : B, y^(2^n:ℕ)=1)
    {φ : base δ →* B} (hφ : Anti φ) {x : base δ}
    (hx : digits (n+2) (h.signed θ x).val=1) : φ x=1 := by
  have he := (h.signed_level θ x 1 n).mp (by rw [map_one,Units.val_one,map_one,hx])
  simp only [Subgroup.coe_one,map_one,Units.val_one] at he
  have hu := (A.universal hd hm hr).all_levels hc hs (A.direction hr)
    A.surjective_character n
  have hv : x∈((shave n).comp θ).ker := he.2
  rw [hu] at hv
  exact A.finite_annihilator hd hm hr hφ hp (cyc_fixes_i A.i_sq he.1) hv

def unitLevel (n : ℕ) : ℤ_[2]ˣ →* (ZMod (2^(n+2)))ˣ :=
  Units.map (digits (n+2)).toMonoidHom

theorem unitLevel_onto (n : ℕ) : Function.Surjective (unitLevel n) := by
  intro u
  let k := u.val.val
  have hk : (k:ZMod (2^(n+2)))=u.val := ZMod.natCast_zmod_val _
  let p := ZMod.castHom (pow_dvd_pow (2:ℕ) (by omega : 1≤n+2)) (ZMod (2^1))
  have hh : IsUnit (p u.val) := u.isUnit.map p
  rw [←hk,map_natCast] at hh
  have hd : digits 1 (k:ℤ_[2])=1 := by
    rw [map_natCast]
    exact (by decide : ∀ t : ZMod (2^1), t≠0 → t=1) _ hh.ne_zero
  obtain ⟨v,hv⟩ := unit_digit hd
  refine ⟨v,Units.ext ?_⟩
  change digits (n+2) v.val=u.val
  rw [hv,map_natCast,hk]

omit [TopologicalSpace B] [DiscreteTopology B] [Finite B] in
theorem factor_unique {G C : Type*} [Group G] [Group C]
    (π : G →* C) (hs : Function.Surjective π) (φ : G →* B)
    (hk : ∀ x, π x=1 → φ x=1) : ∃! u : C →* B, φ=u.comp π := by
  choose f hf using hs
  have he (x y : G) (h : π x=π y) : φ x=φ y := by
    apply div_eq_one.mp
    rw [←map_div]
    exact hk _ (by rw [map_div,h,div_self'])
  let ψ : C →* B :=
    { toFun := fun c => φ (f c)
      map_one' := hk _ (hf _)
      map_mul' := fun a b =>
        (he _ (f a*f b) (by rw [hf,map_mul,hf,hf])).trans (map_mul _ _ _) }
  refine ⟨ψ,MonoidHom.ext (fun g => he _ _ (hf _).symm),?_⟩
  intro u hu
  apply MonoidHom.ext
  intro c
  change u c=φ (f c)
  rw [hu,MonoidHom.comp_apply,hf]

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.OneSide.unit_controls
#print axioms G5.AstraOnePlace.unitLevel_onto
#print axioms G5.AstraOnePlace.factor_unique
