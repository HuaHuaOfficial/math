import AstraJointSign

/-!
The whole family reduces at a single prime of one number field. The extra
radicals are algebraic integers because their squares are integral.
-/
set_option autoImplicit false
noncomputable section
namespace G5.AstraJoint
open AstraSelmer NumberField

variable {I K k : Type} [Field K] [NumberField K] [Field k]
  {δ : K ≃ₐ[ℚ] K} {p : ℕ} [Fact p.Prime] [CharP k p]
  {ρ : 𝓞 K →+* k} {z : K} {u : I → K} {c e χ : I → ℤ}

theorem signed_vectors (hz : z^2=2) (hz' : δ z=z)
    (hu : ∀ i, (u i)^2=(c i:K)+(e i:K)*z)
    (hu' : ∀ i, δ (u i)=(χ i:K)*u i)
    (hf : ∀ a b : 𝓞 K, (b:K)=δ (a:K) → ρ b=(ρ a)^p) :
    ∃ t : ZMod p, t^2=2 ∧ ∀ i, ∃ v : k,
      v^2=ZMod.castHom (dvd_refl p) k ((c i:ZMod p)+(e i:ZMod p)*t) ∧
      v^p=(χ i:k)*v := by
  have zi : IsIntegral ℤ z := IsIntegral.of_pow (by decide : 0<2) (by
    rw [hz]
    simpa using (isIntegral_natCast (R:=ℤ) (B:=K) 2))
  let Z : 𝓞 K := ⟨z,zi⟩
  have hZ : Z^2=2 := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, map_ofNat]
    exact hz
  have hρZ := (hf Z Z hz'.symm).symm
  obtain ⟨t,ht⟩ := fixed_of_frobenius hρZ
  refine ⟨t,?_,?_⟩
  · apply (ZMod.castHom (dvd_refl p) k).injective
    rw [map_pow,ht,←map_pow,hZ,map_ofNat,map_ofNat]
  intro i
  have ui : IsIntegral ℤ (u i) := IsIntegral.of_pow (by decide : 0<2) (by
    rw [hu]
    exact (isIntegral_intCast _).add ((isIntegral_intCast _).mul zi))
  let U : 𝓞 K := ⟨u i,ui⟩
  have hU : U^2=(c i:𝓞 K)+(e i:𝓞 K)*Z := by
    apply RingOfIntegers.coe_injective
    rw [map_pow,map_add,map_intCast,map_mul,map_intCast]
    exact hu i
  have hρU := (hf U ((χ i:𝓞 K)*U) (by
    change algebraMap (𝓞 K) K ((χ i:𝓞 K)*U) = δ (u i)
    rw [map_mul,map_intCast]
    exact (hu' i).symm)).symm
  refine ⟨ρ U,?_,?_⟩
  · rw [←map_pow,hU,map_add,map_intCast,map_mul,map_intCast,
      map_add,map_intCast,map_mul,map_intCast,ht]
  rw [hρU,map_mul,map_intCast]

theorem joint_residue {q : I → ℕ} (hp : p%16=7)
    (ho : ∀ i, Odd (q i)) (hpos : ∀ i, 0<q i)
    (hlt : ∀ i, q i < p) (hd : ∀ i, q i ∣ p+1)
    (hn : ∀ i, c i^2-2*e i^2=(q i:ℤ)) (hχ : ∀ i, χ i=1 ∨ χ i= -1)
    (hz : z^2=2) (hz' : δ z=z)
    (hu : ∀ i, (u i)^2=(c i:K)+(e i:K)*z)
    (hu' : ∀ i, δ (u i)=(χ i:K)*u i)
    (hf : ∀ a b : 𝓞 K, (b:K)=δ (a:K) → ρ b=(ρ a)^p) :
    (∃ t : ZMod p, t^2=2) ∧ ∀ i, ∀ t : ZMod p, t^2=2 →
      (c i:ZMod p)+(e i:ZMod p)*t ≠ 0 ∧
      (IsSquare ((c i:ZMod p)+(e i:ZMod p)*t) ↔ χ i=1) := by
  obtain ⟨x,hx,hv⟩ := signed_vectors hz hz' hu hu' hf
  refine ⟨⟨x,hx⟩,?_⟩
  intro i t ht
  obtain ⟨hq,hqs⟩ := norm_square (show p%4=3 by omega) (ho i) (hpos i) (hlt i) (hd i)
  obtain ⟨hnz,he⟩ := conjugate_test (hn i) hq hqs ht hx
  have hx' := (conjugate_test (hn i) hq hqs hx hx).1
  obtain ⟨v,hv₁,hv₂⟩ := hv i
  exact ⟨hnz,he.trans (signed_frobenius (by omega) (hχ i) hx' hv₁ hv₂)⟩

end G5.AstraJoint
#check G5.AstraJoint.joint_residue
#print axioms G5.AstraJoint.signed_vectors
#print axioms G5.AstraJoint.joint_residue
