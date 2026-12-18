import DotsCrossRadicals
import DotsCTWidth

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace DotsLift.CrossPrime.Triad.Stage
open DotsCT.Artin DotsCT.Wires DotsCT.Relative DotsCT.Geometry
open DotsCT.Nine DotsCT.Dual DotsCT.Limit
open PowerSeries Matrix AstraTame AstraResidual AstraSelmer AstraRay
open G5.AstraFrob G5.AstraPrimary G5.AstraOnePlace G5.AstraTate
open DotsCurve Filter NumberField Ideal IsLocalRing
open DotsCurve.Center (cutField cutGroup CompanionData)
open AstraQuadraticOrder
open DotsCT.First DotsCT.Label DotsCT.Decomposition DotsCT.Tame
open scoped Classical Topology PowerSeries.WithPiTopology

variable {k d N : ℕ} {ε m₀ m₁ : ℚ} {χ : Quad ℚ} {S : Finset ℕ}
variable {K L : IntermediateField ℚ AA} [NumberField L]
    {θ : K.fixingSubgroup →* G5.AstraOnePlace.Dyadic}
    {ρ : Γ K →* K.fixingSubgroup} {i : AA ≃ₐ[K] Ω K}
    
def Anchored (m₀ m₁ : ℚ) (S : Finset ℕ) (ρ : Γ K →* K.fixingSubgroup)
    (θ : K.fixingSubgroup →* G5.AstraOnePlace.Dyadic) : Prop :=
  (m₀:K)≠0 ∧ (m₁:K)≠0 ∧ (m₀:K)≠(m₁:K) ∧ ∃ (hρ : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ)
    (L : IntermediateField ℚ AA) (_ : NumberField L) (z : Γ K),
    Cut ρ (bit ρ θ) L ∧ bit ρ θ z=1 ∧
    ∀ (N : ℕ) (_ : N≠0) (_ : divisors N⊆S) (F : K →+* ℚ_[2]),
      ∃ (_ : Fintype (OddPlaces L N)) (Q : OddPlaces L N → Ideal ZI)
        (g : OddPlaces L N → Γ K) (u : OddPlaces L N → OddPlaces L N),
        Tests ρ (bit ρ θ) N F Q g ∧ Deck z ρ (bit ρ θ) N F Q g u ∧
        (∃ x : Old N → K.fixingSubgroup, ∀ q, AbsoluteFrob q.val (x q).val) ∧
        ∀ (x : Old N → K.fixingSubgroup) (_ : ∀ q, AbsoluteFrob q.val (x q).val),
          let n₀ := 4*∑ q, 2^(θ (x q)).toAdd.valuation
          (DotsCT.Cycle.pencil (DotsCT.Cycle.sheet u)).det=(X:PS)^n₀ ∧ Nat.card (DotsCT.Cycle.Axis L N)=n₀

theorem anchor (s : RadicalFrame m₀ m₁) (hp : d.Prime) (hm : d%16=7)
    (hp7 : 7<d) (hχ : Cuts (-(d:ℚ)) χ)
    {θ : (cutField χ).fixingSubgroup →* G5.AstraOnePlace.Dyadic}
    {ρ : Γ (cutField χ) →* (cutField χ).fixingSubgroup}
    {i : AA ≃ₐ[cutField χ] Ω (cutField χ)}
    (he : Intertwines i ρ) (hρ : Continuous ρ)
    (hθ : Visible (cutField χ).fixingSubgroup S θ) : Anchored m₀ m₁ S ρ θ := by
  let K := cutField χ
  let := cut_number_field hχ
  have ho : IsOpen (K.fixingSubgroup : Set GI) := by
    rw [show K.fixingSubgroup=cutGroup χ from DotsCurve.Center.cut_fixing χ]
    exact DotsCurve.Center.cut_open χ
  have hKN : K.fixingSubgroup.Normal := by
    rw [show K.fixingSubgroup=cutGroup χ from DotsCurve.Center.cut_fixing χ]
    unfold cutGroup
    infer_instance
  have hK : K.fixingSubgroup.index=2 := by
    rw [←IntermediateField.finrank_eq_fixingSubgroup_index]
    exact cut_degree hχ
  obtain ⟨L,hL,hc,hcard⟩ := cut_census hp hm hp7 hχ ho he hρ (first_bit hρ hθ)
    (first_nonzero he.bijective hθ) (first_unram hθ)
  obtain ⟨_,_,_,_,hf⟩ := AstraScalar.cut_localization hp hm hp7 hχ
  obtain ⟨z,hz⟩ := first_nonzero he.bijective hθ
  refine ⟨by exact_mod_cast (s.pos.trans s.lt).ne',by exact_mod_cast s.pos.ne',by exact_mod_cast s.lt.ne',hρ,hθ,L,hL,z,hc,hz,fun N hN hs F => ?_⟩
  have hb : Separated ρ F := fun _ => base_zero ho he hρ (hf F).1
  obtain ⟨hfin,hsize⟩ := hcard N hN F
  obtain ⟨Q,g,h⟩ := tests he hc hb (first_bit hρ hθ) hz (first_unram hθ) hN hsize
  obtain ⟨u,hu⟩ := h.deck hz (first_unram hθ) hN
  let : Finite (OddPlaces L N) := finite_places hN
  let hu' := DotsCT.Cycle.sheet_sq hu.1
  let := Fintype.ofFinite (OddPlaces L N)
  refine ⟨inferInstance,Q,g,u,h,hu,?_,?_⟩
  · choose x hx _hx' using fun q : Old N => (hθ.2.2.2.2.2 q.val (hs q.prop)).2.2
    exact ⟨x,hx⟩
  intro x hx
  have hval : Fintype.card (DotsCT.Cycle.Axis L N) = 4*∑ q, 2^(θ (x q)).toAdd.valuation := by
    change Fintype.card (Bool × OddPlaces L N) = _
    rw [Fintype.card_prod,Fintype.card_bool,←Nat.card_eq_fintype_card,
      DotsCT.Decomposition.count he hc hθ hK hN hs x hx]
    ring
  exact ⟨(DotsCT.Cycle.order _ hu').trans (congrArg (fun n => (X:PS)^n) hval), by rwa [Nat.card_eq_fintype_card]⟩
end DotsLift.CrossPrime.Triad.Stage

#print axioms DotsLift.CrossPrime.Triad.Stage.anchor
