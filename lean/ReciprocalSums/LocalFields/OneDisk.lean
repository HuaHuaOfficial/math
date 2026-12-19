import ReciprocalSums.LocalFields.OneConductor

/-! Simultaneous local coordinates, prime selection and uniqueness. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField IntermediateField Ideal ReciprocalSums.Frobenius ReciprocalSums.QuadraticOrders ReciprocalSums.RayClassGroups
open ReciprocalSums.EllipticCurves ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open scoped Classical Topology

variable {d k : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}
  {ω : ZI} {H : Subgroup GI} {θ : H →* Dyadic} {η η' : ℤ_[2]ˣ →* Dyadic}

theorem UnitDirection.ker_same (h : UnitDirection η) (h' : UnitDirection η')
    (x y : ℤ_[2]ˣ) (e : η x=η y) : η' x=η' y := by
  apply div_eq_one.mp
  rw [←map_div]
  apply Multiplicative.toAdd.injective
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  change ReciprocalSums.TateModule.digits n (η' (x/y)).toAdd=ReciprocalSums.TateModule.digits n 0
  rw [map_zero]
  have hk : shave n (η' (x/y))=1 := by
    rw [h'.2.2,←h.2.2,map_div,e,div_self',map_one]
  exact congrArg Multiplicative.toAdd hk

theorem LocalFormula.unique (hv : Visible H S θ) (h : LocalFormula ω θ η)
    (h' : LocalFormula ω θ η') : η=η' := by
  obtain ⟨Q,hQ,hc⟩ := prime_above Nat.prime_two
  apply MonoidHom.ext
  intro u
  obtain ⟨x,hx⟩ := hv.2.2.2.2.1 Q (if ω∈Q then η u else (η u)⁻¹)
  change θ x.val=_ at hx
  have he := h.2 Q x.val x.property
  have he' := h'.2 Q x.val x.property
  have ht : η (cyc x.val.val)=η u ∧ η' (cyc x.val.val)=η u := by
    by_cases hq : ω∈Q <;> simp only [hq,ite_true,ite_false] at hx he he'
    · exact ⟨he.symm.trans hx,he'.symm.trans hx⟩
    exact ⟨inv_injective (he.symm.trans hx),inv_injective (he'.symm.trans hx)⟩
  exact ht.2.symm.trans (h.1.ker_same h'.1 _ _ ht.1)

def HasCoordinates (d : ℕ) (H : Subgroup GI) (S : Finset ℕ) : Prop :=
  ∃ δ ω : ZI, δ^2= -(d:ZI) ∧ 2*ω=1+δ ∧ base δ=H ∧
  ∀ θ : H →* Dyadic, Visible H S θ → ∃! η : ℤ_[2]ˣ →* Dyadic, LocalFormula ω θ η

theorem cut_coordinates (hχ : Cuts (-(d:ℚ)) χ) (hd : d.Prime) (hm : d%8=7)
    (S : Finset ℕ) : HasCoordinates d (cutGroup χ) S := by
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨z,hz⟩ := cut_root hχ
  obtain ⟨r,w,_,hr,hw⟩ := integral_pair (by omega : d%4=3) hz
  let f := algebraMap (𝓞 (cutField χ)) ZI
  have he : (f r)^2= -(d:ZI) := by rw [←map_pow,hr,map_neg,map_natCast]
  have hw' : 2*f w=1+f r := by
    rw [show (2:ZI)=f 2 from (map_ofNat _ _).symm,←map_mul,hw,map_add,map_one]
  have hn := base_normal he
  have hb := cut_base hχ he
  obtain ⟨A⟩ := one_side (δ:=f r) (cut_degree hχ) hd hm hr hw rfl (by
    change cutField χ = fixedField (base (f r))
    rw [hb])
  refine ⟨f r,f w,he,hw',hb,?_⟩
  rw [←hb]
  intro θ hv
  obtain ⟨η,hη⟩ := A.local_formula hd hm he hw' hv.reversed hv.2.1
  exact ⟨η,hη,fun _ hη' => hη'.unique hv hη⟩

theorem sample_coordinates (s : Sample k ε m) (T : ℕ) (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) :
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7<d ∧ (∀ q ∈ S, q<d ∧ q∣d+1) ∧
      CutMatrix s hχ S ∧ UniversalDirection (cutGroup χ) ∧
      (∃ θ : cutGroup χ →* Dyadic, Visible (cutGroup χ) S θ) ∧
      HasCoordinates d (cutGroup χ) S := by
  obtain ⟨d,hd,χ,hc,hχ,h7,hq,hM,hu,hθ,-⟩ := sample_universal s T hS
  have hm : d%16=7 := hc.2.1
  exact ⟨d,hd,χ,hc,hχ,h7,hq,hM,hu,hθ,cut_coordinates hχ hd.out (by omega) S⟩

end ReciprocalSums.OnePlace
