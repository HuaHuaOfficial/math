import AstraOneUniversal
import AstraOneJoint
import RootQuarticLift

/-! Intrinsic uniqueness of the anticyclotomic quotient of the
actual cut group. No character or cyclic lift is assumed to exist. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField IntermediateField Ideal AstraFrob AstraQuadraticOrder AstraRay
open DotsCurve AstraPrimary AstraSelmer
open DotsCurve.Center (cutField cutGroup CompanionData)
open scoped Classical Topology

variable {d k : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}
  {δ ω : ZI} {H : Subgroup GI} {φ ψ : H →* Dyadic}

theorem OneSide.universal [hn : (base δ).Normal] (A : OneSide δ ω)
    (hd : d.Prime) (hm : d%8=7) (hr : δ^2= -(d:ZI)) :
    UniversalDirection (base δ) := by
  apply (A.universal_or_lift hd hr).resolve_right
  rintro ⟨f,hf,he⟩
  exact RootQuartic.no_gaussian_lift hd hm hr A.i_sq f hf he

theorem cut_universal (hχ : Cuts (-(d:ℚ)) χ) (hd : d.Prime) (hm : d%8=7) :
    UniversalDirection (cutGroup χ) := by
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨z,hz⟩ := cut_root hχ
  obtain ⟨r,w,_,hr,hw⟩ := integral_pair (by omega : d%4=3) hz
  let f := algebraMap (𝓞 (cutField χ)) ZI
  have he : (f r)^2= -(d:ZI) := by rw [←map_pow,hr,map_neg,map_natCast]
  have hn := base_normal he
  have hb := cut_base hχ he
  obtain ⟨A⟩ := one_side (δ:=f r) (cut_degree hχ) hd hm hr hw rfl (by
    change cutField χ = fixedField (base (f r))
    rw [hb])
  rw [←hb]
  exact A.universal hd hm he

theorem UniversalDirection.all_levels (h : UniversalDirection H)
    (hc : Reversed φ) (hs : Function.Surjective φ)
    (hc' : Reversed ψ) (hs' : Function.Surjective ψ) (n : ℕ) :
    ((shave n).comp φ).ker=((shave n).comp ψ).ker := by
  obtain ⟨u,rfl⟩ := h.unit hc hs hc' hs'
  ext x
  exact (shave_scale u n (φ x)).symm

theorem sample_universal (s : Sample k ε m) (T : ℕ) (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) :
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7<d ∧ (∀ q ∈ S, q<d ∧ q∣d+1) ∧
      CutMatrix s hχ S ∧ UniversalDirection (cutGroup χ) ∧
      (∃ θ : cutGroup χ →* Dyadic, Visible (cutGroup χ) S θ) ∧
      ∀ θ : cutGroup χ →* Dyadic, Reversed θ → Function.Surjective θ →
        Visible (cutGroup χ) S θ := by
  obtain ⟨d,hd,χ,hc,hχ,h7,hq,hM,θ,hθ⟩ := sample_visible s T hS
  have hm : d%16=7 := hc.2.1
  have hu := cut_universal hχ hd.out (by omega)
  exact ⟨d,hd,χ,hc,hχ,h7,hq,hM,hu,⟨θ,hθ⟩,fun _ h h' => hu.visible hθ h h'⟩

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.OneSide.universal
#print axioms G5.AstraOnePlace.cut_universal
#print axioms G5.AstraOnePlace.UniversalDirection.all_levels
#print axioms G5.AstraOnePlace.sample_universal
