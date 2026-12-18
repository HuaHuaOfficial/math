import AstraCycloResidue

/-!
# Reduction of all four generators

A single common rational denominator clears both quadratic radicals and
the quartic generator. Thus the Frobenius identity is used only on actual
algebraic integers. We then divide by the denominator in the residue field.
-/
noncomputable section
namespace AstraSelmer
open NumberField

variable {K k : Type*} [Field K] [NumberField K] [Field k]
  {δ : K ≃ₐ[ℚ] K} {p M : ℕ} [hp : Fact p.Prime] [CharP k p]
  {ρ : 𝓞 K →+* k} {r s w ζ : K} {m : ℚ}

omit hp in
theorem integral_cyclo_congruence (hm : Odd M) (hL : 16*M<p)
    (hζ : IsPrimitiveRoot ζ (16*M)) (hδ : δ ζ=ζ^(8*M-1))
    (hf : ∀ a b : 𝓞 K, (b:K)=δ (a:K) → ρ b=(ρ a)^p) :
    p%16=7 ∧ M ∣ p+1 := by
  have hm' := Nat.odd_iff.mp hm
  have hn : 0<16*M := by omega
  let z : 𝓞 K := ⟨ζ,hζ.isIntegral hn⟩
  let e := algebraMap (𝓞 K) K
  have he : e z=ζ := rfl
  have hz : IsPrimitiveRoot z (16*M) :=
    IsPrimitiveRoot.of_map_of_injective (f:=e) (by rw [he]; exact hζ)
      RingOfIntegers.coe_injective
  have heq : e (z^(8*M-1))=δ (e z) := by rw [map_pow,he,hδ]
  have hr := hf z (z^(8*M-1)) heq
  rw [map_pow] at hr
  exact cyclo_congruence hm (reduce_primitive ρ (show ((16*M:ℕ):k) ≠ 0 from
    fun h => (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff k p _).mp h)).not_gt hL) hz) hr

theorem clear_radicals (hr : r^2=(m:K)) (hs : s^2=((1-m:ℚ):K)) (hw : w^2=2*(1+r)) :
    ∃ R S W : 𝓞 K, (R:K)=m.den*r ∧ (S:K)=m.den*s ∧ (W:K)=m.den*w ∧
      R^2=m.den*(m.num:𝓞 K) ∧ S^2=m.den*((m.den:𝓞 K)-m.num) ∧
      W^2=2*m.den*((m.den:𝓞 K)+R) := by
  let d := (m.den:K)
  let n := (m.num:K)
  have hd : d*(m:K)=n := by
    unfold d n
    exact_mod_cast Rat.den_mul_eq_num m
  have hR : (d*r)^2=d*n := by rw [mul_pow,hr,←hd];ring
  have hS : (d*s)^2=d*(d-n) := by rw [mul_pow,hs,Rat.cast_sub,Rat.cast_one,←hd];ring
  have hW : (d*w)^2=2*d*(d+d*r) := by rw [mul_pow,hw];ring
  have di : IsIntegral ℤ d := isIntegral_natCast _
  have ni : IsIntegral ℤ n := isIntegral_intCast _
  have ri : IsIntegral ℤ (d*r) := IsIntegral.of_pow (show 0<2 by decide)
    (by rw [hR]; exact di.mul ni)
  have si : IsIntegral ℤ (d*s) := IsIntegral.of_pow (show 0<2 by decide)
    (by rw [hS]; exact di.mul (di.sub ni))
  have wi : IsIntegral ℤ (d*w) := IsIntegral.of_pow (show 0<2 by decide)
    (by rw [hW]; exact ((show IsIntegral ℤ (2:K) by
      simpa using (isIntegral_natCast (R:=ℤ) (B:=K) 2)).mul di).mul (di.add ri))
  let R : 𝓞 K := ⟨d*r,ri⟩
  let S : 𝓞 K := ⟨d*s,si⟩
  let W : 𝓞 K := ⟨d*w,wi⟩
  refine ⟨R,S,W,rfl,rfl,rfl,?_,?_,?_⟩
  · apply RingOfIntegers.coe_injective
    rw [map_pow,map_mul,map_natCast,map_intCast]
    exact hR
  · apply RingOfIntegers.coe_injective
    rw [map_pow,map_mul,map_sub,map_natCast,map_intCast]
    exact hS
  apply RingOfIntegers.coe_injective
  rw [map_pow,map_mul,map_mul,map_add,map_natCast,map_ofNat]
  exact hW

end AstraSelmer
#print axioms AstraSelmer.integral_cyclo_congruence
#print axioms AstraSelmer.clear_radicals
