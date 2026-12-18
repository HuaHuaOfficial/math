import AstraInvolutionFrob

/-! Restricting an automorphism to the field fixed by its square. -/
noncomputable section
namespace G5.AstraFrob
open Ideal NumberField
variable {K : Type} [Field K] [NumberField K]

private theorem square_apply (σ : K ≃ₐ[ℚ] K) (x : K) :
    (σ^2) x = σ (σ x) := by rw [sq,AlgEquiv.mul_apply]

def halfFixed (σ : K ≃ₐ[ℚ] K) (x : fixed (σ^2)) : fixed (σ^2) :=
  ⟨σ (x:K), by
    change (σ^2) (σ x) = σ x
    have hx : (σ^2) (x:K) = x := x.property
    rw [square_apply] at hx
    rw [square_apply, hx]⟩

theorem halfFixed_inv (σ : K ≃ₐ[ℚ] K) (x : fixed (σ^2)) :
    halfFixed σ (halfFixed σ x) = x := by
  apply Subtype.ext
  change σ (σ (x:K)) = x
  rw [← AlgEquiv.mul_apply,← sq]
  exact x.property

def restrictSq (σ : K ≃ₐ[ℚ] K) : fixed (σ^2) ≃ₐ[ℚ] fixed (σ^2) where
  toFun := halfFixed σ
  invFun := halfFixed σ
  left_inv := halfFixed_inv σ
  right_inv := halfFixed_inv σ
  map_add' x y := Subtype.ext (map_add σ x.val y.val)
  map_mul' x y := Subtype.ext (map_mul σ x.val y.val)
  commutes' r := Subtype.ext (σ.commutes r)

theorem restrictSq_square (σ : K ≃ₐ[ℚ] K) : (restrictSq σ)^2 = 1 := by
  apply AlgEquiv.ext
  intro x
  rw [square_apply (restrictSq σ)]
  exact halfFixed_inv σ x

theorem sigmaInt_restrictSq (σ : K ≃ₐ[ℚ] K) (y : 𝓞 (fixed (σ^2))) :
    sigmaInt σ (algebraMap (𝓞 (fixed (σ^2))) (𝓞 K) y) =
      algebraMap (𝓞 (fixed (σ^2))) (𝓞 K) (sigmaInt (restrictSq σ) y) := by
  apply RingOfIntegers.ext
  rfl

theorem square_frob (σ : K ≃ₐ[ℚ] K) (hs : σ ^ 2 = 1) (T : ℕ) :
    ∃ p : ℕ, p.Prime ∧ T < p ∧
      ∃ (k : Type) (_ : Field k) (_ : CharP k p) (ρ : 𝓞 K →+* k),
        ∀ x : 𝓞 K, ρ (sigmaInt σ x) = (ρ x)^p := by
  by_cases he : σ = 1
  · subst σ
    obtain ⟨P,⟨hP,hp,hb⟩,_⟩ := exists_unsplit (RingHom.id (𝓞 K)) T
    have : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
    have : Fact (absNorm P).Prime := ⟨hp⟩
    let k := 𝓞 K ⧸ P
    let : Field k := Ideal.Quotient.field P
    have : Finite k := (absNorm_ne_zero_iff P).mp hp.ne_zero
    let := Fintype.ofFinite k
    have hc : Fintype.card k = absNorm P := by
      rw [← Nat.card_eq_fintype_card]
      exact quotient_card P
    let u := ZMod.ringEquivOfPrime k hp hc
    have hchar : CharP k (absNorm P) :=
      CharP.of_ringHom_of_ne_zero u.toRingHom (absNorm P) hp.ne_zero
    refine ⟨absNorm P,hp,hb,k,_,hchar,Ideal.Quotient.mk P,?_⟩
    intro x
    have he : sigmaInt (1:K ≃ₐ[ℚ] K) x = x := RingOfIntegers.ext rfl
    rw [he,← hc]
    exact (FiniteField.pow_card _).symm
  · exact involution_frob σ hs he T

end G5.AstraFrob
#print axioms G5.AstraFrob.square_frob
#print axioms G5.AstraFrob.restrictSq_square

