import ReciprocalSums.RayClassGroups.Bridge
import ReciprocalSums.QuadraticOrders.OrderClass

/-!
# A unit of norm minus one over the companion field
-/
noncomputable section
namespace ReciprocalSums.RayClassGroups
open Ideal NumberField ReciprocalSums.QuadraticOrders IsDedekindDomain
open scoped Classical
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [IsGalois K L] [FiniteDimensional K L]

theorem norm_of_unit (u : (𝓞 L)ˣ) :
    ∃ y : 𝓞 K, IsUnit y ∧ algebraMap (𝓞 K) K y=Algebra.norm K (algebraMap (𝓞 L) L u.val) := by
  obtain ⟨y,hy,_⟩ := norm_integral (K:=K) u.val
  obtain ⟨z,hz,_⟩ := norm_integral (K:=K) (u⁻¹).val
  have he : y*z=1 := by
    apply RingOfIntegers.coe_injective
    rw [map_mul,hy,hz,←map_mul,←map_mul,Units.mul_inv,map_one,map_one,map_one]
  exact ⟨y,isUnit_of_mul_isUnit_left (he.symm ▸ isUnit_one),hy⟩

variable [Algebra.IsQuadraticExtension ℤ (𝓞 K)] {σ : Gal(L/K)}
    {R : HeightOneSpectrum (𝓞 K)} {k d : ℕ} {δ ω : 𝓞 K}

theorem norm_minus_one [IsCyclic Gal(L/K)] (hg : ∀ x, x ∈ Subgroup.zpowers σ)
    (hdim : Module.finrank ℚ K=2) (hk : Module.finrank K L=2^k)
    (hd : d.Prime) (hd4 : 4<d) (hδ : δ^2=-(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hun : ∀ v : HeightOneSpectrum (𝓞 K), v≠R → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    ∃ u : (𝓞 L)ˣ, Algebra.norm K (algebraMap (𝓞 L) L u.val)= -1 := by
  obtain ⟨u,hu⟩ := norm_nontrivial hg hdim.ge hk (class_odd hd hδ hw) hun
  obtain ⟨y,hy,he⟩ := norm_of_unit (K:=K) u
  refine ⟨u,?_⟩
  rcases units_pm hd hd4 hδ hy with hy'|hy'
  · exact (hu (by rw [←he,hy',map_one])).elim
  rw [←he,hy',map_neg,map_one]

end ReciprocalSums.RayClassGroups
