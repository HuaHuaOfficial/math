import ReciprocalSums.RayClassGroups.Bound
import ReciprocalSums.TameSymbols.Family

/-!
# Anticyclotomic scalar bound on one infinite sequence of auxiliary primes

Here T and the finite odd prime set are arbitrary. All local calculations
refer to the same split primes and residue maps as the selected sequence.
-/
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.TameSymbols ReciprocalSums.OnePlace
open Ideal NumberField ReciprocalSums.Selmer ReciprocalSums.QuadraticOrders Filter
open ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.EllipticCurves
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open scoped Classical Topology
variable {d k : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}

def RaySequence (s : Sample k ε m) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let A := 𝓞 K
  let h := Fintype.card (ClassGroup A)
  ∃ (u : AA ≃ₐ[K] Ω K) (ρ : Γ K →* K.fixingSubgroup),
    Intertwines u ρ ∧ Continuous ρ ∧ Function.Bijective ρ ∧
    ∃ (δ ω α : A) (p : ℕ → ℕ) (g : ℕ → GI) (τ : GI),
    δ^2= -(d:A) ∧ 2*ω=1+δ ∧ dyadic ω^h=span {α} ∧ Algebra.norm ℤ α=2^h ∧
    Tendsto p atTop atTop ∧ (∀ n : ℕ, ∀ᶠ i in atTop, 2^n ∣ p i-1) ∧
    (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i)) ∧
    (∀ᶠ i in atTop, ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A),
      PrimeAt (algebraMap A ZI) δ α h S (g i) f x ∧ UniformBound f ∧
      ∃ a : K.fixingSubgroup, AtInertia (p i) a.val ∧
        ∀ n : ℕ, 4<2^n → 2^(n+1)∣p i-1 →
        ∃ ψ : K.fixingSubgroup →* Digit n, Signed (p i) a ψ ∧ ScalarBound f (ψ.comp ρ)) ∧
    Tendsto g atTop (𝓝 τ) ∧ Tendsto (fun i => J_matrix s (g i)) atTop (𝓝 (J_matrix s τ)) ∧
    (J_matrix s τ-1).det≠0

set_option maxHeartbeats 800000 in
theorem sample_ray (s : Sample k ε m) (T : ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) :
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7<d ∧ RaySequence s hχ S := by
  obtain ⟨d,hd,χ,hc,hχ,h7,haux⟩ := sample_uniform s T hS
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨δ,ω,α,p,g,τ,hδ,hω,hα,hN,hp,hpow,hpr,haux',hg,hJ,hdet⟩ := haux
  let K := cutField χ
  let A := 𝓞 K
  let e := algebraMap A ZI
  have hb : K.fixingSubgroup=base (e δ) := by
    have hr : (e δ)^2= -(d:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
    exact (ReciprocalSums.EllipticCurves.Center.cut_fixing χ).trans (cut_base hχ hr).symm
  have ho : IsOpen (K.fixingSubgroup:Set GI) := by rw [hb];exact base_open _
  obtain ⟨u,ρ,he,hρ,hrb⟩ := pull_absolute K
  refine ⟨d,hd,χ,hc,hχ,h7,u,ρ,he,hρ,hrb,δ,ω,α,p,g,τ,hδ,hω,hα,hN,hp,hpow,hpr,?_,hg,hJ,hdet⟩
  filter_upwards [haux'] with i hi
  obtain ⟨hr,f,x,h,huniform⟩ := hi
  have hm : d%16=7 := hc.2.1
  obtain ⟨a,ha,hψ⟩ := tame_anticyclotomic (cut_degree hχ) hd.out
    (by omega) (by omega) hδ hω hb h
  refine ⟨hr,f,x,h,huniform,a,ha,?_⟩
  intro n hs hdv
  obtain ⟨ψ,hψ',_⟩ := hψ n (Nat.pos_of_ne_zero (by intro hn;rw [hn,pow_zero] at hs;omega)) hdv
  exact ⟨ψ,hψ',hψ'.scalar_bound ho he hρ hd.out hm h7 hδ hω h hs⟩

end ReciprocalSums.RayClassGroups
