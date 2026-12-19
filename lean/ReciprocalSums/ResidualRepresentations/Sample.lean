import ReciprocalSums.ResidualRepresentations.Inertia
import ReciprocalSums.ResidualRepresentations.Geom

/-!
# Actual two-torsion detection on the auxiliary tower

The precision bound is uniform in the auxiliary prime and applies to
the original curve D=-1. The two marked coordinates may be permuted by
Galois. The finite support is enlarged explicitly before any primes
or a companion field are chosen.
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

def Detects (m : ℚ) (ρ : Γ K →* K.fixingSubgroup) (r : ℕ) (S : Finset ℕ)
    (ξ : Γ K →* Digit n) : Prop :=
  let P := series ξ
  ∀ (D : K), D≠0 → ∀ (F : K →+* ℚ_[2]) (j : ℕ), j+8<2^n →
    ∀ (c : Γ K → Vector (m:K) D) (b : Vector (m:K) D), Cocycle (j+8) P c →
    (∀ τ ∈ outside ρ r S, ∀ a ≤ j+7, c τ a=0) →
    (∀ σ, ∀ a ≤ j+5, c (resGal F σ) a=boundary P b (resGal F σ) a) →
    ∀ σ, ∀ a ≤ j, c σ a=boundary P b σ a

theorem detects_of_scalar (hm : 0 < m) (hl : m<1) (he : Intertwines i ρ)
    (hs : divisors (m.den*m.num.natAbs) ⊆ S) (hc : Continuous ξ)
    (ha : ∀ (F : K →+* ℚ_[2]) (j : ℕ), j+4<2^n → Strict (series ξ) F (outside ρ r S) j) :
    Detects m ρ r S ξ := by
  have hm' : (m:K)≠0 := by exact_mod_cast hm.ne'
  have hl' : (m:K)≠1 := by exact_mod_cast hl.ne
  obtain ⟨κ,hκ⟩ := cuts_exists hm'
  intro D hd F j hj c b hZ hu hw
  exact geometric hm' hl' hd hκ (action_to hc (by omega)) (outside_trivial hm he hs hκ)
    (ha F j (by omega)) (ha F (j+4) hj) hZ hu b hw

def DetectionFamily (m : ℚ) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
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
        Detects m ρ r S (ψ.comp ρ)

set_option maxHeartbeats 800000 in
theorem detection_family (hm : 0 < m) (hl : m<1)
    (hs : divisors (m.den*m.num.natAbs) ⊆ S)
    {hχ : Cuts (-(d:ℚ)) χ} (h : Saturated hχ S) : DetectionFamily m hχ S := by
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨u,ρ,he,hρ,hb,hf⟩ := h
  refine ⟨u,ρ,he,hρ,hb,?_⟩
  intro δ ω α hδ hω r hr g f x hp
  obtain ⟨a,ψ,ha,hψ,hM,hB,hθ,hP⟩ := hf δ ω α hδ hω r g f x hp
  refine ⟨a,ψ,ha,hψ,hM,hB,hθ,detects_of_scalar hm hl he hs hB.1 ?_⟩
  intro F j hj c v hc hu hw σ l hl'
  have hv := hP F j hj c v hc (fun τ h₁ h₂ => hu τ ⟨h₁,h₂⟩) hw σ
  have hh := X_pow_dvd_iff.mp hv l (by omega)
  rwa [map_sub,sub_eq_zero] at hh

theorem sample_detection (s : Sample k ε m) (T : ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) :
    let B := S ∪ divisors (m.den*m.num.natAbs)
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7<d ∧ (∀ q ∈ B, q<d ∧ q∣d+1) ∧
      CutMatrix s hχ B ∧ UniversalDirection (cutGroup χ) ∧
      (∃ θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic, Visible (cutGroup χ) B θ) ∧
      (∀ θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic, Reversed θ → Function.Surjective θ →
        Visible (cutGroup χ) B θ) ∧ DetectionFamily m hχ B := by
  let B := S ∪ divisors (m.den*m.num.natAbs)
  have hB (q : ℕ) (hq : q∈B) : q.Prime ∧ ¬q∣2 :=
    (Finset.mem_union.mp hq).elim (hS q) (divisors_spec q)
  obtain ⟨d,hd,χ,hc,hχ,h7,hpr,hM,hu,hθ,hV,h⟩ := sample_saturated s T hB
  obtain ⟨hm,hl,_⟩ := s.gates
  exact ⟨d,hd,χ,hc,hχ,h7,hpr,hM,hu,hθ,hV,
    detection_family hm hl (fun _ hx => Finset.mem_union.mpr (Or.inr hx)) h⟩

end ReciprocalSums.ResidualRepresentations
