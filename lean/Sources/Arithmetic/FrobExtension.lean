import AstraFrobRestrict

/-! Lift a residue realization on the field fixed by the square of an
    automorphism to a prime ideal on the ambient field. -/
noncomputable section
namespace G5.AstraFrob
open Ideal NumberField
variable {K : Type} [Field K] [NumberField K]

theorem orbit_base_frob (σ : K ≃ₐ[ℚ] K) (T : ℕ) :
    ∃ p : ℕ, p.Prime ∧ T < p ∧
      ∃ (k : Type) (_ : Field k) (_ : CharP k p) (f : 𝓞 K →+* k),
        ∀ x : 𝓞 K, sigmaInt (σ^2) x = x → f (sigmaInt σ x) = (f x)^p := by
  let F := fixed (σ^2)
  let ι := algebraMap (𝓞 F) (𝓞 K)
  obtain ⟨p,hp,hT,k,hk,hchar,ρ,hρ⟩ := square_frob (restrictSq σ) (restrictSq_square σ) T
  let P := RingHom.ker ρ
  have hP : P ≠ ⊥ := by
    intro h0
    have hmem : (p:𝓞 F) ∈ P := RingHom.mem_ker.mpr (by
      rw [map_natCast, CharP.cast_eq_zero])
    rw [h0, Ideal.mem_bot] at hmem
    exact hp.ne_zero (by exact_mod_cast hmem)
  have : P.IsMaximal := (RingHom.ker_isPrime ρ).isMaximal hP
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) P
  let L := 𝓞 K ⧸ Q
  let f : 𝓞 K →+* L := Ideal.Quotient.mk Q
  let : Field L := Ideal.Quotient.field Q
  have hker : ∀ y : 𝓞 F, f (ι y) = 0 ↔ ρ y = 0 := by
    intro y
    change f (ι y) = 0 ↔ y ∈ P
    rw [Ideal.over_def Q P]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hL : CharP L p := by
    apply CharP.mk
    intro n
    have he := hker (n:𝓞 F)
    rw [map_natCast,map_natCast,map_natCast,CharP.cast_eq_zero_iff k p] at he
    exact he
  refine ⟨p,hp,hT,L,_,hL,f,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := descend_int (σ^2) x hx
  have he := hker (sigmaInt (restrictSq σ) y - y^p)
  rw [map_sub,map_pow,map_sub,map_pow,map_sub,map_pow,hρ,sub_self,
    sub_eq_zero] at he
  rw [sigmaInt_restrictSq]
  exact he.mpr rfl

end G5.AstraFrob
#print axioms G5.AstraFrob.orbit_base_frob

