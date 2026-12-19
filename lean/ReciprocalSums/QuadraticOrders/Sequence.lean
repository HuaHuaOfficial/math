import ReciprocalSums.QuadraticOrders.At
import ReciprocalSums.Frobenius.InertiaLimit

/-! One infinite family with all congruences, symbols and the
    nonvanishing of the limiting Tate local determinant. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Primary
open Ideal ReciprocalSums.TameSymbols ReciprocalSums.QuadraticOrders Filter ReciprocalSums.Frobenius MulAction ReciprocalSums.EllipticCurves ReciprocalSums.TateModule
open scoped Classical Pointwise Topology
variable {d k : ℕ} {ε m : ℚ}
    {A : Type*} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    [Fintype (ClassGroup A)] {δ ω : A} {S : Finset ℕ}

def Auxiliary (s : Sample k ε m) (e : A →+* ZI) (δ ω : A) (S : Finset ℕ) : Prop :=
  let h := Fintype.card (ClassGroup A)
  let L := base (e δ)
  ∃ (α : A) (p : ℕ → ℕ) (g : ℕ → GI) (τ : L) (v : ℕ → L),
    dyadic ω^h=span {α} ∧ Algebra.norm ℤ α=2^h ∧
    (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i)) ∧
    Tendsto p atTop atTop ∧ (∀ n : ℕ, ∀ᶠ i in atTop, p i ≡ 1 [MOD (2^n)]) ∧
    (∀ᶠ i in atTop, ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A),
      PrimeAt e δ α h S (g i) f x) ∧
    Tendsto g atTop (𝓝 τ.val) ∧
    Tendsto (fun i => J_matrix s (g i)) atTop (𝓝 (J_matrix s τ.val)) ∧
    (J_matrix s τ.val-1).det≠0 ∧
    (∀ᶠ i in atTop, (v i).val=g i) ∧ Tendsto v atTop (𝓝 τ) ∧
    ∀ (B : Type) [CommGroup B] [TopologicalSpace B] [T2Space B] (φ : L →* B),
      Continuous φ → (∀ σ : L, σ.val ∈ OddInertia L → φ σ=1) →
        φ τ=1 ∧ Tendsto (fun i => φ (v i)) atTop (𝓝 1)

theorem auxiliary_exists (s : Sample k ε m) (e : A →+* ZI)
    (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2= -(d:A)) (hω : 2*ω=1+δ) (hS : ∀ q ∈ S, Tested d q) :
    Auxiliary s e δ ω S := by
  obtain ⟨w,hw⟩ := ZI_pow (p:=2) (e δ)
  obtain ⟨v,hv⟩ := ZI_pow (p:=2) 2
  obtain ⟨t,ht'⟩ := ZI_pow (p:=2) v
  have ht : t^4=2 := by rw [show 4=2*2 by rfl,pow_mul,ht',hv]
  have hΔ : (e δ)^2= -(d:ZI) := by rw [← map_pow,hδ,map_neg,map_natCast]
  obtain ⟨p,g,u,τ,hp,hp',hu,hg,hJ,hdet⟩ :=
    signed_sequence s hd (fun h => not_le_of_gt (by omega : 2<d)
      (Nat.le_of_dvd (by decide) h)) hΔ hw ht S hS
  obtain ⟨α,hα,hN,hf⟩ := prime_at e hd hm hd7 hδ hω hw ht hS hp hu hg
  have hL : IsOpen (base (e δ) : Set GI) := by
    let : TopologicalSpace ZI := ⊥
    let : DiscreteTopology ZI := ⟨rfl⟩
    let : ContinuousSMul GI ZI := integer_continuous
    exact stabilizer_isOpen GI (e δ)
  obtain ⟨x,v,hx,hv,hv',hχ⟩ := restricted_limit (u:=u)
    hL (fun i => (hp i).2.2.2.kernel) hu hg
  refine ⟨α,p,g,x,v,hα,hN,fun i => ⟨(hp i).1,(hp i).2.1,(hp i).2.2.1⟩,hp',
    cyclo_limit hp hu hg,hf,?_,?_,?_,hv,hv',hχ⟩
  · rwa [hx]
  · rwa [hx]
  · rwa [hx]

end ReciprocalSums.Primary
