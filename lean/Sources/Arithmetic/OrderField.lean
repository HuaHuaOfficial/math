import Mathlib

/-!
# The distinguished integral elements of a negative prime quadratic field
-/
noncomputable section
namespace AstraQuadraticOrder
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {a : K}

theorem integral_half (hm : p%4=3) (ha : a^2=-(p:K)) :
    IsIntegral ℤ ((1+a)/2) := by
  obtain ⟨c,hc⟩ : ∃ c : ℤ, (p:ℤ)+1=4*c := ⟨((p:ℤ)+1)/4,by omega⟩
  have he : (p:K)+1=4*(c:K) := by exact_mod_cast hc
  refine ⟨X^2-(X-C c),monic_X_pow_sub ?_,?_⟩
  · apply (degree_sub_le _ _).trans_lt
    apply max_lt
    · rw [degree_X]
      norm_num
    · exact degree_C_le.trans_lt (by norm_num)
  simp only [eval₂_sub,eval₂_X,eval₂_pow,eval₂_C]
  change ((1+a)/2)^2 - ((1+a)/2-(c:K))=0
  field_simp
  linear_combination ha - he

theorem integral_pair (hm : p%4=3) (ha : a^2=-(p:K)) :
    ∃ r ω : 𝓞 K, (r:K)=a ∧ r^2=-(p:𝓞 K) ∧ 2*ω=1+r := by
  have ha' : IsIntegral ℤ a := by
    apply IsIntegral.of_pow (show 0<2 by decide)
    rw [ha]
    exact (isIntegral_natCast p).neg
  let r : 𝓞 K := ⟨a,ha'⟩
  let w : 𝓞 K := ⟨(1+a)/2,integral_half hm ha⟩
  let f := algebraMap (𝓞 K) K
  have hf : f r=a := rfl
  have hw : f w=(1+a)/2 := rfl
  refine ⟨r,w,rfl,?_,?_⟩
  · apply RingOfIntegers.ext
    change f (r^2)=f (-(p:𝓞 K))
    rw [map_pow,map_neg,map_natCast,hf,ha]
  apply RingOfIntegers.ext
  change f (2*w)=f (1+r)
  rw [map_mul,map_add,map_ofNat,map_one,hf,hw]
  field_simp

theorem quadratic_order (hK : Module.finrank ℚ K=2) :
    Algebra.IsQuadraticExtension ℤ (𝓞 K) :=
  .mk ((RingOfIntegers.rank K).trans hK)

end AstraQuadraticOrder
#print axioms AstraQuadraticOrder.integral_pair
#print axioms AstraQuadraticOrder.quadratic_order
