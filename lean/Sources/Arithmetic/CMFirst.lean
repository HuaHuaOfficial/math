import AstraCMFourth

/-! The first digit of a surjective reversed character at any
one Frobenius lift is independent of the orientation. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraCM
open NumberField IntermediateField Ideal AstraFrob AstraRay AstraTate AstraOnePlace
open DotsCurve AstraPrimary AstraSelmer AstraQuadraticOrder
open DotsCurve.Center (cutField cutGroup)
open scoped Classical

variable {q d : ℕ} [hq : Fact q.Prime] {δ ω : ZI}
  [hn : (base δ).Normal] (L : OneSide δ ω)

include L in
theorem low_bit (hd : d.Prime) (hm : d%8=7) (hr : δ^2= -(d:ZI))
    {φ : base δ →* AstraOnePlace.Dyadic} (hc : Reversed φ) (hs : Function.Surjective φ)
    (ho : ¬q∣2) {g : base δ} (hg : AbsoluteFrob q g.val) :
    digits 1 (φ g).toAdd=0 ↔ Signed q 3 := by
  have hc' := L.direction hr
  obtain ⟨u,rfl⟩ := (L.universal hd hm hr).unit hc' L.surjective_character hc hs
  change shave 1 (scale u.val (L.character g))=1 ↔ _
  rw [shave_scale]
  exact (L.first hr g).trans ((L.realChar_first hr g.val).symm.trans
    (signed_switch L hr ho hg 1))

theorem cut_low {χ : Quad ℚ} (hχ : Cuts (-(d:ℚ)) χ)
    (hd : d.Prime) (hm : d%8=7) (ho : ¬q∣2) :
    ∀ φ : cutGroup χ →* AstraOnePlace.Dyadic, Reversed φ → Function.Surjective φ →
      ∀ g : cutGroup χ, AbsoluteFrob q g.val →
        (digits 1 (φ g).toAdd=0 ↔ Signed q 3) := by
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
  intro φ hc hs g hg
  exact low_bit A hd hm he hc hs ho hg

end G5.AstraCM
#print axioms G5.AstraCM.cut_low
