import AstraFrobKernel
import AstraFrobFixed

/-! Arbitrarily large rational primes realizing a prescribed involution
    on the integers of an arbitrary number field. -/
noncomputable section
namespace G5.AstraFrob
open Ideal NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

theorem involution_frob (σ : K ≃ₐ[ℚ] K) (hs : σ ^ 2 = 1) (hne : σ ≠ 1) (T : ℕ) :
    ∃ p : ℕ, p.Prime ∧ T < p ∧
      ∃ (k : Type) (_ : Field k) (_ : CharP k p) (ρ : 𝓞 K →+* k),
        ∀ x : 𝓞 K, ρ (sigmaInt σ x) = (ρ x)^p := by
  obtain ⟨x,hx⟩ := exists_moved σ hne
  let F := fixed σ
  let ι := algebraMap (𝓞 F) (𝓞 K)
  let b := absNorm (Ideal.span {sigmaInt σ x - x})
  obtain ⟨P,⟨hP,hp,hb⟩,hu⟩ := exists_unsplit ι (max T b)
  let p := absNorm P
  have : Fact (absNorm P).Prime := ⟨hp⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  have : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) P
  let k := 𝓞 K ⧸ Q
  let ρ : 𝓞 K →+* k := Ideal.Quotient.mk Q
  let : Field k := Ideal.Quotient.field Q
  have hker : ∀ y : 𝓞 F, ρ (ι y) = 0 ↔ y ∈ P := by
    intro y
    rw [Ideal.over_def Q P]
    exact Ideal.Quotient.eq_zero_iff_mem
  let e : (𝓞 F ⧸ P) →+* k :=
    Ideal.Quotient.lift P (ρ.comp ι) (fun y hy ↦ (hker y).mpr hy)
  let : Field (𝓞 F ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 F ⧸ P) := (absNorm_ne_zero_iff P).mp hp0
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  have hc : Fintype.card (𝓞 F ⧸ P) = p := by
    rw [← Nat.card_eq_fintype_card,quotient_card]
  let u := ZMod.ringEquivOfPrime (𝓞 F ⧸ P) hp hc
  have hchar : CharP k p := CharP.of_ringHom_of_ne_zero (e.comp u.toRingHom) p hp0
  have hQ0 : Q ≠ ⊥ := by
    intro h0
    have hmem : (p:𝓞 K) ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change ρ (p:𝓞 K) = 0
      rw [map_natCast,CharP.cast_eq_zero])
    rw [h0,Ideal.mem_bot] at hmem
    exact hp0 (by exact_mod_cast hmem)
  have : Finite k := (absNorm_ne_zero_iff Q).mp fun h ↦ hQ0 (absNorm_eq_zero_iff.mp h)
  let := Fintype.ofFinite k
  have hf : ∀ z : 𝓞 K, sigmaInt σ z = z → (ρ z)^p = ρ z := by
    intro z hz
    obtain ⟨y,rfl⟩ := descend_int σ z hz
    have he : e (Ideal.Quotient.mk P y) = ρ (ι y) := rfl
    change (ρ (ι y))^p = ρ (ι y)
    rw [← he, ← map_pow, ← hc, FiniteField.pow_card]
  refine ⟨p,hp,(le_max_left T b).trans_lt hb,k,_,hchar,ρ,?_⟩
  refine unsplit_forces_frob hp hu (sigmaInt σ) (fixed_int σ) x hx
    ((le_max_right T b).trans_lt hb) ρ Ideal.Quotient.mk_surjective hker ?_ ?_
  · intro z
    rw [← map_add]
    exact hf _ (by rw [map_add, int_square σ hs, add_comm])
  · intro z
    rw [← map_mul]
    exact hf _ (by rw [map_mul, int_square σ hs, mul_comm])

theorem involution_congruence (σ : K ≃ₐ[ℚ] K) (hs : σ ^ 2 = 1) (hne : σ ≠ 1) (T : ℕ) :
    ∃ p : ℕ, p.Prime ∧ T < p ∧
      ∃ (k : Type) (_ : Field k) (_ : CharP k p) (ρ : 𝓞 K →+* k),
        ∀ x y : 𝓞 K, (y:K) = σ (x:K) → ρ y = (ρ x)^p := by
  obtain ⟨p,hp,hb,k,hk,hc,ρ,hρ⟩ := involution_frob σ hs hne T
  refine ⟨p,hp,hb,k,hk,hc,ρ,?_⟩
  intro x y h
  rw [show y = sigmaInt σ x from RingOfIntegers.ext h,hρ]

end G5.AstraFrob
#print axioms G5.AstraFrob.involution_frob
#print axioms G5.AstraFrob.involution_congruence

