import ReciprocalSums.RayClassGroups.Top
import ReciprocalSums.RayClassGroups.OldKill
import ReciprocalSums.LocalFields.OneUnique

/-!
# Joint universal directions on the same auxiliary sequence

The maximal tame quotient and the dyadic anticyclotomic direction
are independent. The finite cochain obstruction holds at every member
of the sequence with the requisite congruence.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.TameSymbols ReciprocalSums.OnePlace
open Ideal NumberField ReciprocalSums.Selmer ReciprocalSums.QuadraticOrders Filter PowerSeries
open ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.EllipticCurves
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open scoped Classical Topology
variable {d k : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}

def Saturated (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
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
        let P := series (ψ.comp ρ)
        ∀ (F : K →+* ℚ_[2]) (j : ℕ), j+4<2^(height r) →
          ∀ (c : Γ K → PS) (b : PS), CocTo (j+4) P c → OutsideOld ρ r S (j+3) c →
          (∀ σ, ∀ l ≤ j+1, coeff l (c (resGal F σ))=coeff l ((P (resGal F σ)-1)*b)) →
          ∀ σ, X^(j+1)∣c σ-(P σ-1)*b

set_option maxHeartbeats 1000000 in
theorem saturated_of_visible (hχ : Cuts (-(d:ℚ)) χ)
    (hd : d.Prime) (hm : d%16=7) (h7 : 7<d)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2)
    (hv : ∃ θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic, Visible (cutGroup χ) S θ) :
    Saturated hχ S := by
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let A := 𝓞 K
  let e := algebraMap A ZI
  have hV : ∃ θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic, Visible K.fixingSubgroup S θ := by
    rw [show K.fixingSubgroup=cutGroup χ from ReciprocalSums.EllipticCurves.Center.cut_fixing χ]
    exact hv
  obtain ⟨θ,hθ⟩ := hV
  obtain ⟨u,ρ,he,hρ,hrb⟩ := pull_absolute K
  refine ⟨u,ρ,he,hρ,hrb,?_⟩
  intro δ ω α hδ hω r hr g f x h
  have hb : K.fixingSubgroup=base (e δ) := by
    have ht : (e δ)^2= -(d:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
    exact (ReciprocalSums.EllipticCurves.Center.cut_fixing χ).trans (cut_base hχ ht).symm
  have ho : IsOpen (K.fixingSubgroup:Set GI) := by rw [hb];exact base_open _
  obtain ⟨a,ha,ψ,hψ,hM⟩ := maximal_at (cut_degree hχ) hd hm h7 hδ hω hb h
  have h4 : 4<2^(height r) :=
    lt_of_lt_of_le (by decide : 4<(2:ℕ)^3) (Nat.pow_le_pow_right (by decide)
      (height_ge_three h.prime h.mod8))
  have hs := hψ.scalar_bound ho he hρ hd hm h7 hδ hω h h4
  exact ⟨a,ψ,ha,hψ,hM,hs,fun _ hv => hψ.joint h.mod8 ha.1 hv,
    fun F _ hj _ b hc hu hB => hψ.old_bound ho he hρ hθ hS h hs F hj b hc hu hB⟩

theorem sample_saturated (s : Sample k ε m) (T : ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) :
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7<d ∧ (∀ q ∈ S, q<d ∧ q∣d+1) ∧
      CutMatrix s hχ S ∧ UniversalDirection (cutGroup χ) ∧
      (∃ θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic, Visible (cutGroup χ) S θ) ∧
      (∀ θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic, Reversed θ → Function.Surjective θ →
        Visible (cutGroup χ) S θ) ∧ Saturated hχ S := by
  obtain ⟨d,hd,χ,hc,hχ,h7,hpr,hM,hu,hθ,hV⟩ := ReciprocalSums.OnePlace.sample_universal s T hS
  exact ⟨d,hd,χ,hc,hχ,h7,hpr,hM,hu,hθ,hV,saturated_of_visible hχ hd.out hc.2.1 h7 hS hθ⟩

end ReciprocalSums.RayClassGroups
