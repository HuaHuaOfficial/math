import ReciprocalSums.RayClassGroups.Minus
import ReciprocalSums.RayClassGroups.Principal

/-!
# A single-prime Kummer generator for the next cyclic layer
-/
noncomputable section
namespace ReciprocalSums.RayClassGroups
open Ideal NumberField ReciprocalSums.QuadraticOrders IsDedekindDomain
open scoped Classical
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [IsGalois K L] [FiniteDimensional K L]

variable [Algebra.IsQuadraticExtension ℤ (𝓞 K)] {σ : Gal(L/K)}
    {R : HeightOneSpectrum (𝓞 K)} {k d : ℕ} {δ ω π : 𝓞 K}

theorem step_radical [IsCyclic Gal(L/K)] (hg : ∀ x, x ∈ Subgroup.zpowers σ)
    (hdim : Module.finrank ℚ K=2) (hk : Module.finrank K L=2^k)
    (hd : d.Prime) (hd4 : 4<d) (hδ : δ^2=-(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hun : ∀ v : HeightOneSpectrum (𝓞 K), v≠R → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal)
    (hπ : R.asIdeal ^ Fintype.card (ClassGroup (𝓞 K))=span {π}) :
    ∃ (θ : 𝓞 L) (v : (𝓞 L)ˣ) (a : ℕ), θ≠0 ∧
      θ∣(algebraMap (𝓞 K) (𝓞 L) π)^a ∧ v.val^2*aut σ θ=θ ∧
      Algebra.norm K (algebraMap (𝓞 L) L v.val)= -1 := by
  obtain ⟨u,hu⟩ := norm_minus_one hg hdim hk hd hd4 hδ hw hun
  let h := Fintype.card (ClassGroup (𝓞 K))
  have ho : Odd h := class_odd hd hδ hw
  have hu' : Algebra.norm K (algebraMap (𝓞 L) L (u^2).val)=1 := by
    rw [Units.val_pow_eq_pow_val,map_pow,map_pow,hu,neg_sq,one_pow]
  obtain ⟨x,I,hx,hx',hi,hi'⟩ := integral_witness hg hu'
  rw [hk] at hi'
  obtain ⟨b,θ,hθ,hb,he,hπ'⟩ := principal_clear hi hx hi' hun hπ
  refine ⟨θ,u^h,weight R I,hθ,hπ',?_,?_⟩
  · have he' := congrArg (fun z => z^h) hx'
    rw [mul_pow,←map_pow,Units.val_pow_eq_pow_val,pow_right_comm u.val,
      show x^h=algebraMap (𝓞 K) (𝓞 L) b*θ from he,map_mul,(aut σ).commutes,
      mul_left_comm] at he'
    rw [Units.val_pow_eq_pow_val]
    exact mul_left_cancel₀ hb he'
  rw [Units.val_pow_eq_pow_val,map_pow,map_pow,hu,ho.neg_one_pow]

end ReciprocalSums.RayClassGroups
