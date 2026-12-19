import ReciprocalSums.ComplexMultiplication.CMFirst

/-! Retain the two integer generators used in choosing the companion,
so that the residue argument can use the very same d and character. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CMCharacters
open NumberField IntermediateField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule ReciprocalSums.OnePlace
open ReciprocalSums.EllipticCurves ReciprocalSums.Primary ReciprocalSums.Selmer ReciprocalSums.QuadraticOrders
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData companion_character
  degree_two companion_tate companion_corank)
open scoped Classical

def Selected (d : ℕ) (S : Finset ℕ) : Prop :=
  ∃ a b : ℤ, a^2-2*b^2= -(d:ℤ) ∧ 0<b ∧ a ≡ 1 [ZMOD 4] ∧ b ≡ 0 [ZMOD 4] ∧
  ∀ q ∈ S, q.Prime ∧ ¬q∣2 ∧ q<d ∧ q∣d+1 ∧ Opposed q a b

variable {d k : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}

theorem sample_selected (s : Sample k ε m) (T : ℕ) (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) :
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7<d ∧ Selected d S ∧
      CutMatrix s hχ S ∧ UniversalDirection (cutGroup χ) ∧
      ∃ θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic, Visible (cutGroup χ) S θ := by
  have ho (q : ℕ) (hq : q∈S) : Odd q := by
    obtain ⟨hp,he⟩ := hS q hq
    apply hp.odd_of_ne_two
    intro h
    exact he (h ▸ dvd_refl _)
  obtain ⟨d,hd,hT,hm,hc,hl,h7,hp,a,b,ha,hb,ha4,hb4,hq⟩ :=
    ReciprocalSums.Joint.sample_all s T S (fun q h => (hS q h).1) ho
  obtain ⟨χ,hχ,σ,hσ⟩ := companion_character d
  have hc' : CompanionData T m d χ :=
    ⟨hT,hm,hc,hl,hχ,⟨σ,hσ⟩,degree_two χ hσ,companion_tate s hc hχ,
      companion_corank ℚ_[2] s hc hχ hσ⟩
  have ht (q : ℕ) (h : q∈S) : q.Prime ∧ ¬q∣2 ∧ q<d ∧ q∣d+1 ∧ Opposed q a b :=
    ⟨(hS q h).1,(hS q h).2,(hp q h).1,(hp q h).2,hq q h⟩
  obtain ⟨hM,hθ⟩ := visible_cut s hχ hd.out hm h7 ha hb ha4 hb4 ht
  exact ⟨d,hd,χ,hc',hχ,h7,⟨a,b,ha,hb,ha4,hb4,ht⟩,hM,
    cut_universal hχ hd.out (by omega),hθ⟩

theorem exists_side (hχ : Cuts (-(d:ℚ)) χ) (hd : d.Prime) (hm : d%8=7) :
    ∃ δ ω : ZI, ∃ hn : (base δ).Normal, δ^2= -(d:ZI) ∧ Nonempty (@OneSide δ ω hn) := by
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
  exact ⟨f r,f w,hn,he,⟨A⟩⟩

end ReciprocalSums.CMCharacters
