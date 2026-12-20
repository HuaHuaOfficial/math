import ReciprocalSums.LocalFields.OneData
import ReciprocalSums.QuadraticOrders.Matrix

/-! A full anti-invariant dyadic character over the same actual
companion field as the auxiliary Frobenius sequence. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField IntermediateField ReciprocalSums.Frobenius ReciprocalSums.QuadraticOrders ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves ReciprocalSums.Primary Filter
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open scoped Classical Topology
variable {d k : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}

theorem OneSide.limit {δ ω : ZI} [(base δ).Normal] (A : OneSide δ ω)
    (v : ℕ → base δ) (τ : base δ)
    (hc : ∀ (B : Type) [CommGroup B] [TopologicalSpace B] [T2Space B] (φ : base δ →* B),
      Continuous φ → (∀ σ : base δ, σ.val ∈ OddInertia (base δ) → φ σ=1) →
        φ τ=1 ∧ Tendsto (fun i => φ (v i)) atTop (𝓝 1)) :
    A.character τ=1 ∧ Tendsto (fun i => A.character (v i)) atTop (𝓝 1) :=
  hc _ A.character A.continuous_character A.odd_unramified

def DyadicMatrix (s : Sample k ε m) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
  let R := 𝓞 (cutField χ)
  let f := algebraMap R ZI
  ∃ δ ω : R, δ^2= -(d:R) ∧ 2*ω=1+δ ∧ base (f δ)=cutGroup χ ∧
    MatrixFamily s f δ ω S ∧
    ∃ h : (base (f δ)).Normal, Nonempty (@OneSide (f δ) (f ω) h)

theorem sample_dyadic (s : Sample k ε m) (T : ℕ) (hS : ∀ q ∈ S, q.Prime ∧ ¬ q∣2) :
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7<d ∧ DyadicMatrix s hχ S := by
  obtain ⟨d,hd,χ,hc,hχ,h7,hM⟩ := sample_matrix s T hS
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨δ,ω,hδ,hω,hb,h⟩ := hM
  let f := algebraMap (𝓞 (cutField χ)) ZI
  have he : (f δ)^2= -(d:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
  have hn := base_normal he
  have hm : d%16=7 := hc.2.1
  refine ⟨d,hd,χ,hc,hχ,h7,δ,ω,hδ,hω,hb,h,hn,?_⟩
  apply one_side (cut_degree hχ) hd.out (by omega : d%8=7) hδ hω rfl
  change cutField χ = fixedField (base (f δ))
  rw [show base (f δ) = cutGroup χ from hb]

end ReciprocalSums.OnePlace
