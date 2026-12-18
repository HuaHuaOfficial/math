import AstraOneMaximal

/-! The maximal signed quotient, canonically normalized by the
chosen dyadic prime in the quadratic field. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField IntermediateField Ideal AstraFrob AstraQuadraticOrder AstraRay
open DotsCurve AstraPrimary AstraSelmer
open DotsCurve.Center (cutField cutGroup CompanionData)
open scoped Classical Topology

variable {d k : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}
  {δ ω : ZI} {H : Subgroup GI} {θ : H →* Dyadic} {D : H →* ℤ_[2]ˣ}

def Oriented (ω : ZI) (D : H →* ℤ_[2]ˣ) : Prop :=
  Anti D ∧ ∀ (Q : Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) 2] (x : H),
    x ∈ localInertia Q H → D x=if ω∈Q then cyc x.val else (cyc x.val)⁻¹

def Full (ω : ZI) (D : H →* ℤ_[2]ˣ) : Prop :=
  Oriented ω D ∧ Function.Surjective D ∧ MaximalDirection D ∧
    (∀ Q : Ideal ZI, ∀ [Q.IsPrime] [CharP (ZI ⧸ Q) 2],
      Function.Surjective (D.comp (localInertia Q H).subtype)) ∧
    ∀ F : H →* ℤ_[2]ˣ, Oriented ω F → F=D

theorem OneSide.full [hn : (base δ).Normal] (A : OneSide δ ω)
    (hd : d.Prime) (hm : d%8=7) (hr : δ^2= -(d:ZI)) (hw : 2*ω=1+δ) :
    ∃ D : base δ →* ℤ_[2]ˣ, Full ω D := by
  obtain ⟨η,hη⟩ := A.local_formula hd hm hr hw (A.direction hr) A.surjective_character
  let F := hη.1.signed A.character
  have hf : Oriented ω F := ⟨signed_anti hη.1 (A.direction hr),
    fun _ _ _ _ hx => hη.signed_inertia hx⟩
  have hm' := A.maximal hd hm hr (A.direction hr) A.surjective_character hη
  have hs (Q : Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) 2] :
      Function.Surjective (F.comp (localInertia Q (base δ)).subtype) :=
    hη.signed_onto (local_member hm hr rfl)
  refine ⟨F,hf,hη.signed_surj hm hr rfl,hm',hs,?_⟩
  intro G hG
  obtain ⟨Q,hQ,hc⟩ := prime_above Nat.prime_two
  exact hm'.at_one_prime_units (hs Q) hG.1 hf.1
    (fun x hx => (hG.2 Q x hx).trans (hf.2 Q x hx).symm)

def FullCut (d : ℕ) (H : Subgroup GI) : Prop :=
  ∃ δ ω : ZI, δ^2= -(d:ZI) ∧ 2*ω=1+δ ∧ base δ=H ∧ ∃ D : H →* ℤ_[2]ˣ, Full ω D

theorem cut_full (hχ : Cuts (-(d:ℚ)) χ) (hd : d.Prime) (hm : d%8=7) :
    FullCut d (cutGroup χ) := by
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
  exact A.full hd hm he hw'

theorem Full.postcompose (h : Full ω D) (hu : UniversalDirection H)
    (hv : Visible H S θ) {η : ℤ_[2]ˣ →* Dyadic} (he : UnitDirection η) :
    Visible H S (η.comp D) ∧ LocalFormula ω (η.comp D) η := by
  refine ⟨hu.visible hv (h.1.1.comp η he.1) (he.2.1.comp h.2.1),he,?_⟩
  intro Q _ _ x hx
  rw [MonoidHom.comp_apply,h.1.2 Q x hx]
  split
  · rfl
  rw [map_inv]

theorem sample_full (s : Sample k ε m) (T : ℕ) (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) :
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7<d ∧ (∀ q ∈ S, q<d ∧ q∣d+1) ∧
      CutMatrix s hχ S ∧ UniversalDirection (cutGroup χ) ∧
      (∃ θ : cutGroup χ →* Dyadic, Visible (cutGroup χ) S θ) ∧
      FullCut d (cutGroup χ) := by
  obtain ⟨d,hd,χ,hc,hχ,h7,hq,hM,hu,hθ,-⟩ := sample_universal s T hS
  have hm : d%16=7 := hc.2.1
  exact ⟨d,hd,χ,hc,hχ,h7,hq,hM,hu,hθ,cut_full hχ hd.out (by omega)⟩

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.OneSide.full
#print axioms G5.AstraOnePlace.cut_full
#print axioms G5.AstraOnePlace.Full.postcompose
#print axioms G5.AstraOnePlace.sample_full
