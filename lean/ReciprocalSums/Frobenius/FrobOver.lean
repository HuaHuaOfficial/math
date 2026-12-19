import ReciprocalSums.Frobenius.FrobAtPrime
import ReciprocalSums.Frobenius.FrobFixed

/-! Lift a tested Frobenius at a finite subfield to an actual arithmetic
    Frobenius on the algebraic closure, over the same finite prime. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Ideal
open scoped Classical

def AbsoluteFrob (p : ℕ) (σ : GI) : Prop :=
  ∃ Q : Ideal ZI, Q.IsPrime ∧ CharP (ZI ⧸ Q) p ∧
    ∀ x : ZI, Ideal.Quotient.mk Q (σ • x)=(Ideal.Quotient.mk Q x)^p

variable (K : IntermediateField ℚ AA) [FiniteDimensional ℚ K] [Normal ℚ K]
  {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

local instance K_number : NumberField K := NumberField.of_module_finite ℚ K

theorem restrict_integer (g : GI) (x : 𝓞 K) :
    algebraMap (𝓞 K) ZI (sigmaInt (AlgEquiv.restrictNormalHom K g) x) =
      g • (algebraMap (𝓞 K) ZI x) := by
  apply RingOfIntegers.ext
  exact AlgEquiv.restrictNormalHom_apply K g (x:K)

theorem lift_frob (f : 𝓞 K →+* k) :
    ∃ g : GI, AbsoluteFrob p g ∧ ∀ x : 𝓞 K,
      f (sigmaInt (AlgEquiv.restrictNormalHom K g) x)=(f x)^p := by
  let : Algebra.IsIntegral (𝓞 K) ZI := ⟨fun x =>
    (Algebra.IsIntegral.isIntegral (R:=ℤ) x).tower_top⟩
  have hs : Ideal.under (𝓞 K) (⊥ : Ideal ZI) ≤ RingHom.ker f := by
    intro x hx
    have hx' : algebraMap (𝓞 K) ZI x=0 := hx
    have he : x=0 := (FaithfulSMul.algebraMap_injective (𝓞 K) ZI)
      (hx'.trans (map_zero _).symm)
    rw [he]
    exact Ideal.zero_mem _
  have hk : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q,_,hQ,hker⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f) ⊥ hs
  have he (x : 𝓞 K) :
      Ideal.Quotient.mk Q (algebraMap (𝓞 K) ZI x) = 0 ↔ f x=0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change x ∈ Q.under (𝓞 K) ↔ _
    rw [hker,RingHom.mem_ker]
  let : CharP (ZI ⧸ Q) p := ⟨fun n => by
    have hn := he (n:𝓞 K)
    rw [map_natCast,map_natCast,map_natCast,CharP.cast_eq_zero_iff k p] at hn
    exact hn⟩
  obtain ⟨g,hg⟩ := abs_frob_at (p:=p) Q
  refine ⟨g,⟨Q,hQ,inferInstance,hg⟩,fun x => ?_⟩
  rw [← sub_eq_zero,← map_pow,← map_sub,← he,map_sub,map_pow,restrict_integer,
    map_sub,map_pow,hg,sub_self]

end ReciprocalSums.Frobenius
