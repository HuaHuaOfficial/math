import DotsQuadraticData

/-! CP187. For every fixed finite quotient, all sufficiently large
prime companions are independent of it. No distribution theorem or
ramification computation is needed for this step. -/
noncomputable section
namespace DotsCurve.TateImage
open AstraSelmer

theorem prime_equal {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {χ : Quad ℚ} (h : Cuts (-(p:ℚ)) χ) (k : Cuts (-(q:ℚ)) χ) : p=q := by
  have hs := ((h.eq_iff k).mp rfl).mul (IsSquare.sq (q:ℚ))
  have hq0 : (q:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  rw [neg_div,div_neg,neg_neg,show (p:ℚ)/q*q^2 = ↑(p*q) by push_cast;field_simp,
    Rat.isSquare_natCast_iff] at hs
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hs
  by_contra he
  have ht := congrArg (fun n : ℕ => n.factorization p) hr
  rw [Nat.factorization_mul hp.ne_zero hq.ne_zero,Finsupp.add_apply,hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd ((Nat.prime_dvd_prime_iff_eq hp hq).not.mpr he),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at ht
  omega

theorem escape {A : Type*} [Finite A] (f : Γ ℚ → A) :
    ∃ T : ℕ, ∀ p > T, p.Prime → ∀ χ : Quad ℚ, Cuts (-(p:ℚ)) χ →
      ¬Function.FactorsThrough χ f := by
  classical
  let S (g : A → ℤˣ) := {p : ℕ | p.Prime ∧ ∃ χ : Quad ℚ, Cuts (-(p:ℚ)) χ ∧
    (χ : Γ ℚ → ℤˣ) = g ∘ f}
  have hf (g : A → ℤˣ) : (S g).Finite := by
    apply Set.Subsingleton.finite
    rintro p ⟨hp,χ,hχ,eχ⟩ q ⟨hq,ψ,hψ,eψ⟩
    have e : χ=ψ := DFunLike.coe_injective (eχ.trans eψ.symm)
    subst ψ
    exact prime_equal hp hq hχ hψ
  obtain ⟨T,hT⟩ := (Set.finite_iUnion hf).bddAbove
  refine ⟨T,?_⟩
  intro p hpt hp χ hχ ha
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff _).mp ha
  exact (not_le.mpr hpt) (hT (Set.mem_iUnion.mpr ⟨g,hp,χ,hχ,hg⟩))

theorem covered {A : Type*} [Monoid A] {f : Γ ℚ →* A} {χ : Quad ℚ}
    (h : ¬Function.FactorsThrough χ f) (g : Γ ℚ) :
    ∃ t : χ.toMonoidHom.ker, f t.val=f g := by
  have he : ∃ z : Γ ℚ, f z=1 ∧ χ z≠1 := by
    by_contra! hn
    apply h
    intro a b hab
    have ht := hn (a*b⁻¹) (by rw [map_mul,hab,←map_mul,mul_inv_cancel,map_one])
    rwa [map_mul,map_inv,mul_inv_eq_one] at ht
  obtain ⟨z,hz,hz'⟩ := he
  rcases Int.units_eq_one_or (χ g) with hg|hg
  · exact ⟨⟨g,hg⟩,rfl⟩
  have hz1 := (Int.units_eq_one_or (χ z)).resolve_left hz'
  have ht : χ (g*z)=1 := by rw [map_mul,hg,hz1,neg_mul_neg,one_mul]
  exact ⟨⟨g*z,ht⟩,show f (g*z)=f g by rw [map_mul,hz,mul_one]⟩

end DotsCurve.TateImage
#print axioms DotsCurve.TateImage.escape
#print axioms DotsCurve.TateImage.covered