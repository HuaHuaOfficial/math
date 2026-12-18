import AstraFrobOver
import AstraCycloResidue

/-! Residue consequences of absolute Frobenius and of cyclotomic
    and quadratic sign conditions, attached to the same prime. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraFrob
open NumberField Ideal MulAction AstraSelmer
open scoped Classical Pointwise Topology
variable {p n : ℕ} {σ : GI} {x : ZI}

theorem AbsoluteFrob.field (hf : AbsoluteFrob p σ) :
    ∃ (k : Type) (_ : Field k) (_ : CharP k p) (ρ : ZI →+* k),
      ∀ x, ρ (σ • x)=ρ x^p := by
  obtain ⟨Q,hQ,hc,he⟩ := hf
  let k := FractionRing (ZI ⧸ Q)
  let f := algebraMap (ZI ⧸ Q) k
  refine ⟨k,inferInstance,IsFractionRing.charP (ZI ⧸ Q) p,
    f.comp (Ideal.Quotient.mk Q),fun x => ?_⟩
  rw [RingHom.comp_apply,he,map_pow,RingHom.comp_apply]

theorem integral_unity (hn : 0<n) : ∃ z : ZI, IsPrimitiveRoot z n := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot AA n
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hn (by rw [hz.pow_eq_one];exact isIntegral_one)
  exact ⟨⟨z,hi⟩,IsPrimitiveRoot.of_map_of_injective
    (f:=algebraMap ZI AA) hz (FaithfulSMul.algebraMap_injective ZI AA)⟩

theorem AbsoluteFrob.congruent (hf : AbsoluteFrob p σ) (hn : 0<n)
    (hp : ¬ p ∣ n) (hx : IsPrimitiveRoot x n) (he : σ • x=x) :
    p ≡ 1 [MOD n] := by
  obtain ⟨k,hk,hc,ρ,hρ⟩ := hf.field
  have h := AstraSelmer.reduce_primitive ρ (mt (CharP.cast_eq_zero_iff k p n).mp hp) hx
  have e : (ρ x)^p=(ρ x)^1 := by rw [←hρ,he,pow_one]
  have hh := (h.isOfFinOrder hn.ne').pow_eq_pow_iff_modEq.mp e
  rwa [←h.eq_orderOf] at hh

variable {k : Type*} [Field k] [Fact p.Prime] [CharP k p] (ρ : ZI →+* k)
  {σ : GI} (hρ : ∀ z, ρ (σ • z)=ρ z^p)

include hρ in
theorem nonsquare (hp : ¬p∣2) (hx : σ • x= -x)
    {y : ZMod p} (hy : ZMod.castHom (dvd_refl p) k y=(ρ x)^2)
    (hn : y≠0) : ¬IsSquare y := by
  let f := ZMod.castHom (dvd_refl p) k
  rintro ⟨z,hz⟩
  have hf : (f z)^2=(ρ x)^2 := by rw [sq,← map_mul,←hz];exact hy
  have he : (ρ x)^p=ρ x := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hf with h|h
    · rw [←h,←map_pow,ZMod.pow_card]
    have hh : ρ x=f (-z) := by rw [map_neg,h,neg_neg]
    rw [hh,←map_pow,ZMod.pow_card]
  have h2 : (2:k)≠0 := by simpa using mt (CharP.cast_eq_zero_iff k p 2).mp hp
  have hh := hρ x
  rw [hx,map_neg,he] at hh
  have h0 : ρ x=0 := by
    apply (mul_eq_zero.mp (show (2:k)*ρ x=0 by linear_combination -hh)).resolve_left h2
  apply hn
  apply f.injective
  change ZMod.castHom (dvd_refl p) k y=_
  rw [hy,h0,map_zero,zero_pow (by decide : 2≠0)]

end G5.AstraFrob
#print axioms G5.AstraFrob.AbsoluteFrob.congruent
#print axioms G5.AstraFrob.nonsquare

