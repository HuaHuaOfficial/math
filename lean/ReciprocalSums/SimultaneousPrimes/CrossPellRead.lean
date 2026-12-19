import ReciprocalSums.Arithmetic.JointReciprocal
import ReciprocalSums.LocalFields.OneFrob

/-! Read all signs at the very same absolute Frobenius.  Only integral
elements, not a number-field instance on the algebraic closure, are used. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ReciprocalSums.CrossPrime.Pell
open ReciprocalSums.Selmer NumberField ReciprocalSums.Frobenius ReciprocalSums.Joint ReciprocalSums.SqrtTwo

variable {I k : Type} [Field k]
  {δ : AA ≃ₐ[ℚ] AA} {p : ℕ} [Fact p.Prime] [CharP k p]
  {ρ : 𝓞 AA →+* k} {z : AA} {u : I → AA} {c e χ : I → ℤ}

theorem fixed_vectors (hz : z^2=2) (hz' : δ z=z)
    (hu : ∀ i, (u i)^2=(c i:AA)+(e i:AA)*z)
    (hu' : ∀ i, δ (u i)=(χ i:AA)*u i)
    (hf : ∀ a b : 𝓞 AA, (b:AA)=δ (a:AA) → ρ b=(ρ a)^p) :
    ∃ t : ZMod p, t^2=2 ∧ ∀ i, ∃ v : k,
      v^2=ZMod.castHom (dvd_refl p) k ((c i:ZMod p)+(e i:ZMod p)*t) ∧
      v^p=(χ i:k)*v := by
  have zi : IsIntegral ℤ z := IsIntegral.of_pow (by decide : 0<2) (by
    rw [hz]
    simpa using (isIntegral_natCast (R:=ℤ) (B:=AA) 2))
  let Z : 𝓞 AA := ⟨z,zi⟩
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
  let U : 𝓞 AA := ⟨u i,ui⟩
  have hU : U^2=(c i:𝓞 AA)+(e i:𝓞 AA)*Z := by
    apply RingOfIntegers.coe_injective
    rw [map_pow,map_add,map_intCast,map_mul,map_intCast]
    exact hu i
  have hρU := (hf U ((χ i:𝓞 AA)*U) (by
    change algebraMap (𝓞 AA) AA ((χ i:𝓞 AA)*U) = δ (u i)
    rw [map_mul,map_intCast]
    exact (hu' i).symm)).symm
  refine ⟨ρ U,?_,?_⟩
  · rw [←map_pow,hU,map_add,map_intCast,map_mul,map_intCast,
      map_add,map_intCast,map_mul,map_intCast,ht]
  rw [hρU,map_mul,map_intCast]

theorem residue {q : I → ℕ} (hp : p%16=7)
    (ho : ∀ i, Odd (q i)) (hpos : ∀ i, 0<q i)
    (hlt : ∀ i, q i < p) (hd : ∀ i, q i ∣ p+1)
    (hn : ∀ i, c i^2-2*e i^2=(q i:ℤ)) (hχ : ∀ i, χ i=1 ∨ χ i= -1)
    (hz : z^2=2) (hz' : δ z=z)
    (hu : ∀ i, (u i)^2=(c i:AA)+(e i:AA)*z)
    (hu' : ∀ i, δ (u i)=(χ i:AA)*u i)
    (hf : ∀ a b : 𝓞 AA, (b:AA)=δ (a:AA) → ρ b=(ρ a)^p) :
    (∃ t : ZMod p, t^2=2) ∧ ∀ i, ∀ t : ZMod p, t^2=2 →
      (c i:ZMod p)+(e i:ZMod p)*t ≠ 0 ∧
      (IsSquare ((c i:ZMod p)+(e i:ZMod p)*t) ↔ χ i=1) := by
  obtain ⟨x,hx,hv⟩ := fixed_vectors hz hz' hu hu' hf
  refine ⟨⟨x,hx⟩,?_⟩
  intro i t ht
  obtain ⟨hq,hqs⟩ := norm_square (show p%4=3 by omega) (ho i) (hpos i) (hlt i) (hd i)
  obtain ⟨hnz,he⟩ := conjugate_test (hn i) hq hqs ht hx
  have hx' := (conjugate_test (hn i) hq hqs hx hx).1
  obtain ⟨v,hv₁,hv₂⟩ := hv i
  exact ⟨hnz,he.trans (signed_frobenius (by omega) (hχ i) hx' hv₁ hv₂)⟩


theorem read_at {q : I → ℕ} (hp : p%16=7)
    (hq : ∀ i, (q i).Prime) (hq8 : ∀ i, q i%8=1 ∨ q i%8=7)
    (hlt : ∀ i, q i < p) (hd : ∀ i, q i ∣ p+1)
    (hn : ∀ i, c i^2-2*e i^2=(q i:ℤ)) (hc : ∀ i, 0<c i) (he : ∀ i, 0<e i)
    (hχ : ∀ i, χ i=1 ∨ χ i= -1) (hg : AbsoluteFrob p δ)
    (hz : z^2=2) (hz' : δ z=z)
    (hu : ∀ i, (u i)^2=(c i:AA)+(e i:AA)*z)
    (hu' : ∀ i, δ (u i)=(χ i:AA)*u i) :
    ∃ a b : ℤ, a^2-2*b^2= -(p:ℤ) ∧ 0<b ∧ a ≡ 1 [ZMOD 4] ∧ b ≡ 0 [ZMOD 4] ∧
      ∀ i, ∀ t : ZMod (q i), t^2=2 →
        (a:ZMod (q i))+(b:ZMod (q i))*t ≠ 0 ∧
        (IsSquare ((a:ZMod (q i))+(b:ZMod (q i))*t) ↔ χ i=1) := by
  have ho (i : I) : Odd (q i) := Nat.odd_iff.mpr (by have := hq8 i; omega)
  obtain ⟨F,hF,hchar,f,hf⟩ := hg.field
  have hf' (a b : ZI) (hh : (b:AA)=δ (a:AA)) : f b=(f a)^p := by
    have h : b=δ • a := RingOfIntegers.ext hh
    rw [h,hf]
  obtain ⟨hr,hs⟩ := residue hp ho (fun i => (hq i).pos) hlt hd hn hχ hz hz' hu hu' hf'
  have hp8 : p%8=7 := by omega
  obtain ⟨a,b,ha,hb,ha4,hb4⟩ := negative_rep_eight (Fact.out : p.Prime) hp8
  refine ⟨a,b,ha,hb,ha4,hb4,?_⟩
  intro i
  have : Fact (q i).Prime := ⟨hq i⟩
  exact reciprocal_sign (hlt i) (hd i) hp8 (hq8 i)
    ha hb ha4 hb4 (hn i) (hc i) (he i) hr (fun t ht => (hs i t ht).2)

end ReciprocalSums.CrossPrime.Pell
