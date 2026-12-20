import ReciprocalSums.TameSymbols.Uniform
import ReciprocalSums.QuadraticOrders.Sample

/-!
# Uniformly bounded local-to-global precision loss over the actual companion field

Here T and the finite odd prime set are arbitrary. All local calculations
refer to the same split primes and residue maps as the selected sequence.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal NumberField ReciprocalSums.Selmer ReciprocalSums.QuadraticOrders Filter
open ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.EllipticCurves
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open scoped Classical Topology
variable {d k : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}

def UniformSequence (s : Sample k ε m) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let A := 𝓞 K
  let h := Fintype.card (ClassGroup A)
  ∃ (δ ω α : A) (p : ℕ → ℕ) (g : ℕ → GI) (τ : GI),
    δ^2= -(d:A) ∧ 2*ω=1+δ ∧ dyadic ω^h=span {α} ∧ Algebra.norm ℤ α=2^h ∧
    Tendsto p atTop atTop ∧ (∀ n : ℕ, ∀ᶠ i in atTop, 2^n ∣ p i-1) ∧
    (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i)) ∧
    (∀ᶠ i in atTop, ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A),
      PrimeAt (algebraMap A ZI) δ α h S (g i) f x ∧ UniformBound f) ∧
    Tendsto g atTop (𝓝 τ) ∧ Tendsto (fun i => J_matrix s (g i)) atTop (𝓝 (J_matrix s τ)) ∧
    (J_matrix s τ-1).det≠0

theorem sample_uniform (s : Sample k ε m) (T : ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) :
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7<d ∧ UniformSequence s hχ S := by
  obtain ⟨d,hd,χ,hc,hχ,h7,haux⟩ := sample_auxiliary s T hS
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨δ,ω,hδ,hω,_,α,p,g,τ,v,hα,hN,hp,hp',hpow,hpr,hg,hJ,hdet,_⟩ := haux
  refine ⟨d,hd,χ,hc,hχ,h7,δ,ω,α,p,g,τ.val,hδ,hω,hα,hN,hp',?_,hp,?_,hg,hJ,hdet⟩
  · intro j
    filter_upwards [hpow j] with i hi
    have hh := Nat.modEq_iff_dvd.mp hi.symm
    rw [←Int.ofNat_sub (hp i).1.one_lt.le] at hh
    exact_mod_cast hh
  filter_upwards [hpr] with i hi
  obtain ⟨hr,f,x,h⟩ := hi
  exact ⟨hr,f,x,h,uniform_at hd.out hc.2.1 h7 hδ hω h⟩

end ReciprocalSums.TameSymbols
