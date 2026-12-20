import ReciprocalSums.Arithmetic.Quartic

/-!
# Congruence and quartic conditions in one Galois automorphism

Fix the cyclotomic modulus 16M with M odd. Squaring a lift of the
exponent 4M+1 gives 8M+1 modulo 16M and fixes every quadratic radical.
Complex conjugation then gives 8M-1, which is 7 modulo 16 and -1
modulo M. The commutator changes only the quartic sign of interest.
-/
noncomputable section
namespace ReciprocalSums.Selmer

open scoped ComplexConjugate
variable {n M : ℕ} {m : ℚ} {ζ r s w : Ω ℚ}

theorem conjugation_exists :
    ∃ γ : Γ ℚ, (∀ (a : ℚ) (r : Ω ℚ), 0<a → r^2=ι ℚ a → γ r=r) ∧
      ∀ ζ : Ω ℚ, IsOfFinOrder ζ → γ ζ=ζ⁻¹ := by
  let e : Ω ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let _ : Algebra (Ω ℚ) ℂ := e.toAlgebra
  let γ := (Complex.conjAe.restrictScalars ℚ).restrictNormal (Ω ℚ)
  have he (z : Ω ℚ) : e (γ z)=conj (e z) :=
    AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) (Ω ℚ) z
  refine ⟨γ,?_,?_⟩
  · intro a x ha hx
    have ht : (e x)^2=((Real.sqrt (a:ℝ):ℝ):ℂ)^2 := by
      rw [←map_pow,hx,e.commutes,←Complex.ofReal_pow,Real.sq_sqrt (by exact_mod_cast ha.le)]
      simp
    apply e.injective
    change e (γ x) = e x
    rw [he]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h|h <;> rw [h] <;> simp
  intro z hz
  obtain ⟨n,hn,hz⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
  have hu : ‖e z‖=1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [←map_pow,hz,map_one]) hn.ne'
  apply e.injective
  change e (γ z) = e z⁻¹
  rw [he,map_inv₀]
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one]

theorem cyclo_coprime (M : ℕ) : (4*M+1).Coprime (16*M) := by
  have h : (4*M+1).Coprime (4*M) := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have e : (4*M+1).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  exact (show (4*M+1).Coprime 16 from e.pow_right 4).mul_right
    (h.of_dvd_right (dvd_mul_left M 4))

theorem cyclo_exponent (hM : 0<M) :
    (4*M+1)^2+(8*M-1)=16*M*(M+1) ∧
    (8*M-1)^2=1+16*M*(4*M-1) := by
  have ha : 8*M-1+1=8*M := by omega
  constructor
  · apply Nat.add_right_cancel (m:=1)
    rw [add_assoc,ha]
    ring
  · zify [show 1≤8*M by omega,show 1≤4*M by omega]
    ring

theorem cyclo_lift (hM : 0<M) (hζ : IsPrimitiveRoot ζ (16*M)) :
    ∃ γ : Γ ℚ, (∀ (a : ℚ) (r : Ω ℚ), 0<a → r^2=ι ℚ a → γ r=r) ∧
      γ ζ=ζ^(8*M-1) := by
  have hn : 0<16*M := by omega
  obtain ⟨γ,hγ,gγ⟩ := conjugation_exists
  obtain ⟨τ,hτ⟩ := IsConjRoot.exists_algEquiv (show IsConjRoot ℚ (ζ^(4*M+1)) ζ from
    (Polynomial.cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime _ (cyclo_coprime M)) hn).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat hζ hn))
  refine ⟨γ*(τ*τ),?_,?_⟩
  · intro a x ha hx
    rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply]
    rcases quadratic_sign hx τ with ht|ht <;> simp [ht,hγ a x ha hx]
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,hτ,map_pow,hτ,←pow_mul,←sq,map_pow,
    gγ ζ (hζ.isOfFinOrder hn.ne'),inv_pow]
  apply inv_eq_of_mul_eq_one_right
  rw [←pow_add,(cyclo_exponent hM).1,pow_mul,hζ.pow_eq_one,one_pow]

end ReciprocalSums.Selmer
