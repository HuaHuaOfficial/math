import ReciprocalSums.ResidualRepresentations.Cohom

/-!
# The vanishing transition for a single auxiliary family

The same companion, maximal tame quotient, and independent dyadic
direction work for all allowable precisions and all dyadic embeddings.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.ResidualRepresentations
open ReciprocalSums.TameSymbols ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open Ideal NumberField ReciprocalSums.Selmer ReciprocalSums.QuadraticOrders Filter PowerSeries
open ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open scoped Classical Topology

variable {K : IntermediateField ℚ AA} {i : AA ≃ₐ[K] Ω K}
    {ρ : Γ K →* K.fixingSubgroup} {r n : ℕ} {ξ : Γ K →* Digit n}
    {d k : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}

def StrictFamily (m : ℚ) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let A := 𝓞 K
  let h := Fintype.card (ClassGroup A)
  ∃ (u : AA ≃ₐ[K] Ω K) (ρ : Γ K →* K.fixingSubgroup),
    Intertwines u ρ ∧ Continuous ρ ∧ Function.Bijective ρ ∧
    ∀ (δ ω α : A), δ^2= -(d:A) → 2*ω=1+δ →
    ∀ (r : ℕ) [Fact r.Prime] (g : GI) (f : A →+* ZMod r) (x : A),
      PrimeAt (algebraMap A ZI) δ α h S g f x →
      ∃ (a : K.fixingSubgroup) (ψ : K.fixingSubgroup →* Digit (height r)),
        ExactTame K.fixingSubgroup r a ∧ Signed r a ψ ∧ Largest r ψ ∧
        ScalarBound f (ψ.comp ρ) ∧
        (∀ θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic, Visible K.fixingSubgroup S θ →
          Function.Surjective (fun σ => (θ σ,ψ σ))) ∧
        Detects m ρ r S (ψ.comp ρ) ∧ StrictControl m ρ r S (ψ.comp ρ)

set_option maxHeartbeats 800000 in
theorem strict_family (hm : 0 < m) (hl : m<1)
    (hs : divisors (m.den*m.num.natAbs) ⊆ S)
    {hχ : Cuts (-(d:ℚ)) χ} (h : DetectionFamily m hχ S) : StrictFamily m hχ S := by
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨u,ρ,he,hρ,hb,hf⟩ := h
  refine ⟨u,ρ,he,hρ,hb,?_⟩
  intro δ ω α hδ hω r hr g f x hp
  obtain ⟨a,ψ,ha,hψ,hM,hB,hθ,hP⟩ := hf δ ω α hδ hω r g f x hp
  exact ⟨a,ψ,ha,hψ,hM,hB,hθ,hP,hP.control hm hl he hρ hs hψ⟩

theorem sample_strict (s : Sample k ε m) (T : ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) :
    let B := S ∪ divisors (m.den*m.num.natAbs)
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7<d ∧ (∀ q ∈ B, q<d ∧ q∣d+1) ∧
      CutMatrix s hχ B ∧ UniversalDirection (cutGroup χ) ∧
      (∃ θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic, Visible (cutGroup χ) B θ) ∧
      (∀ θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic, Reversed θ → Function.Surjective θ →
        Visible (cutGroup χ) B θ) ∧ StrictFamily m hχ B := by
  obtain ⟨d,hd,χ,hc,hχ,h7,hpr,hM,hu,hθ,hV,h⟩ := sample_detection s T hS
  obtain ⟨hm,hl,_⟩ := s.gates
  exact ⟨d,hd,χ,hc,hχ,h7,hpr,hM,hu,hθ,hV,
    strict_family hm hl (fun _ hx => Finset.mem_union.mpr (Or.inr hx)) h⟩

end ReciprocalSums.ResidualRepresentations
