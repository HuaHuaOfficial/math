import ReciprocalSums.RayClassGroups.Whole
import ReciprocalSums.RayClassGroups.Sample

/-!
# One companion field for both anticyclotomic directions

The assertion about auxiliary primes is universal for the residue
data occurring in the matrix sequence. No second prime selection is made.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.TameSymbols ReciprocalSums.OnePlace
open Ideal NumberField ReciprocalSums.Selmer ReciprocalSums.QuadraticOrders Filter
open ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.EllipticCurves
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open scoped Classical Topology
variable {d k : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}

def Joint (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let A := 𝓞 K
  let h := Fintype.card (ClassGroup A)
  ∃ (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic) (u : AA ≃ₐ[K] Ω K) (ρ : Γ K →* K.fixingSubgroup),
    Visible K.fixingSubgroup S θ ∧ Intertwines u ρ ∧ Continuous ρ ∧ Function.Bijective ρ ∧
    ∀ (δ ω α : A), δ^2= -(d:A) → 2*ω=1+δ →
    ∀ (r : ℕ) [Fact r.Prime] (g : GI) (f : A →+* ZMod r) (x : A),
      PrimeAt (algebraMap A ZI) δ α h S g f x →
      ∃ a : K.fixingSubgroup, AtInertia r a.val ∧
        ∀ n : ℕ, 0<n → 2^n∣r-1 →
        ∃ ψ : K.fixingSubgroup →* Digit n, Signed r a ψ ∧
          Function.Surjective (fun σ => (θ σ,ψ σ)) ∧
          (4<2^n → ScalarBound f (ψ.comp ρ))

set_option maxHeartbeats 800000 in
theorem joint_of_visible (hχ : Cuts (-(d:ℚ)) χ)
    (hd : d.Prime) (hm : d%16=7) (h7 : 7<d)
    (hv : ∃ θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic, Visible (cutGroup χ) S θ) :
    Joint hχ S := by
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
  refine ⟨θ,u,ρ,hθ,he,hρ,hrb,?_⟩
  intro δ ω α hδ hω r hr g f x h
  have hb : K.fixingSubgroup=base (e δ) := by
    have ht : (e δ)^2= -(d:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
    exact (ReciprocalSums.EllipticCurves.Center.cut_fixing χ).trans (cut_base hχ ht).symm
  have ho : IsOpen (K.fixingSubgroup:Set GI) := by rw [hb];exact base_open _
  obtain ⟨a,ha,hψ⟩ := full_anticyclotomic (cut_degree hχ) hd (by omega) (by omega) hδ hω hb h
  refine ⟨a,ha,?_⟩
  intro n hn hdv
  obtain ⟨ψ,hψ',_⟩ := hψ n hn hdv
  exact ⟨ψ,hψ',hψ'.joint h.mod8 ha hθ,hψ'.scalar_bound ho he hρ hd hm h7 hδ hω h⟩

theorem sample_joint (s : Sample k ε m) (T : ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) :
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7<d ∧ (∀ q ∈ S, q<d ∧ q∣d+1) ∧
      CutMatrix s hχ S ∧ Joint hχ S := by
  obtain ⟨d,hd,χ,hc,hχ,h7,hpr,hM,hθ⟩ := sample_visible s T hS
  exact ⟨d,hd,χ,hc,hχ,h7,hpr,hM,joint_of_visible hχ hd.out hc.2.1 h7 hθ⟩

end ReciprocalSums.RayClassGroups
