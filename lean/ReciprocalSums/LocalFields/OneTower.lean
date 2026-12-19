import ReciprocalSums.LocalFields.OneSplit
import ReciprocalSums.QuadraticOrders.OrderField

/-! Specialization to an arbitrary finite layer above the split
imaginary quadratic ground field. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open Ideal NumberField ReciprocalSums.QuadraticOrders
open scoped Classical
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] {ω δ : 𝓞 K} {d : ℕ}

omit [NumberField K] [NumberField L] in
theorem dyadic_up (ω : 𝓞 K) :
    (dyadic ω).map (algebraMap (𝓞 K) (𝓞 L)) =
      dyadic (algebraMap (𝓞 K) (𝓞 L) ω) := by
  rw [dyadic,dyadic,Ideal.map_sup,Ideal.map_span,Ideal.map_span,
    Set.image_singleton,Set.image_singleton,map_ofNat]

theorem dyadic_norm_up (h : absNorm (dyadic ω)=2) :
    absNorm (dyadic (algebraMap (𝓞 K) (𝓞 L) ω))=2^(Module.finrank K L) := by
  rw [←dyadic_up,Ideal.absNorm_algebraMap,h,IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]

theorem tower_nonsquare (hK : Module.finrank ℚ K=2)
    (hp : d.Prime) (hm : d%8=7) (hr : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ) :
    let v := algebraMap (𝓞 K) (𝓞 L) ω
    ∃ (θ c : 𝓞 L) (k : ℕ), ¬IsSquare (θ:L) ∧ θ ∣ (2:𝓞 L)^k ∧
      IsUnit (Ideal.Quotient.mk (dyadic (1-v)) θ) ∧ (4:𝓞 L) ∣ v^2*(θ-c^2) := by
  let := quadratic_order hK
  have h₁ := dyadic_norm hp hm hr hw
  have h₂ := dyadic_norm_up (L:=L) h₁.2
  rw [map_sub,map_one] at h₂
  have he := map_dvd (algebraMap (𝓞 K) (𝓞 L)) (omega_even hm hr hw)
  rw [map_ofNat,map_mul,map_sub,map_one] at he
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  refine controlled_nonsquare Module.finrank_pos ?_ he (dyadic_norm_up h₁.1) h₂
  rw [←hK,Module.finrank_mul_finrank]

end ReciprocalSums.OnePlace
