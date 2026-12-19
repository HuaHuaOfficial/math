import ReciprocalSums.TameSymbols.Shift

/-!
# Uniform scalar precision without assuming that the action and the
# cocycle have a common field of definition

If the local boundary parameter is divisible by X, divide both the
parameter and the cocycle. Otherwise the second local coefficient
detects the action on the field fixing the cocycle.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.Selmer PowerSeries
variable {K M : Type} [Field K] [Field M] {P c : Γ K → PS}
    {F : K →+* ℚ_[2]} {A : K →+* M} {b : PS} {n : ℕ}

theorem field_precision
    (h : ∀ u : Γ K → PS, CocTo 3 P u → LocalBoundary F P u →
      (∀ σ, coeff 2 (P (resGal A σ))=0) →
      (∀ σ, ∀ i ≤ 1, coeff i (u (resGal A σ))=0) →
      ∀ σ, coeff 0 (u σ)=0)
    (hdy : DyadicAction P F) (hp : ActTo (n+3) P) (hc : CocTo (n+3) P c)
    (hf : FactorsTo (n+3) A c)
    (hb : ∀ σ, ∀ i ≤ n+1, coeff i (c (resGal F σ))=coeff i ((P (resGal F σ)-1)*b)) :
    ∀ σ, X^(n+1) ∣ c σ-(P σ-1)*b := by
  induction n generalizing b c with
  | zero =>
    have hc0 (σ : Γ K) : coeff 0 (c σ)=0 := by
      by_contra hσ
      apply hσ
      refine h c hc ⟨b,hb⟩ ?_ ?_ σ
      · intro τ
        rw [factor_action hp.1 hc hf hσ τ 2 (by decide),coeff_one]
        simp
      exact fun τ i hi => factor_zero hp.1 hc hf τ i (by omega)
    intro σ
    apply X_pow_dvd_iff.mpr
    intro i hi
    have hi0 : i=0 := by omega
    rw [hi0,map_sub,hc0,mul0,map_sub,hp.1,coeff_zero_one,sub_self,zero_mul,sub_self]
  | succ n ih =>
    by_cases hb0 : coeff 0 b=0
    · have hc0 (σ : Γ K) : coeff 0 (c σ)=0 := by
        by_contra hσ
        apply hσ
        refine h c (coc_lower hc (by omega)) ⟨b,fun τ i hi => hb τ i (by omega)⟩ ?_ ?_ σ
        · intro τ
          rw [factor_action hp.1 hc hf hσ τ 2 (by omega),coeff_one]
          simp
        exact fun τ i hi => factor_zero hp.1 hc hf τ i (by omega)
      have hcx (σ : Γ K) : X^1 ∣ c σ := by
        rw [pow_one,X_dvd_iff,←coeff_zero_eq_constantCoeff_apply,hc0]
      have hbx : X^1 ∣ b := by
        rw [pow_one,X_dvd_iff,←coeff_zero_eq_constantCoeff_apply,hb0]
      choose u hu using hcx
      obtain ⟨v,hv⟩ := hbx
      have hu' : CocTo (n+3) P u := divide_coc (coc_lower hc (by omega)) hu
      have fu : FactorsTo (n+3) A u := factor_divide (factor_lower hf (by omega)) hu
      have bu (τ : Γ ℚ_[2]) (i : ℕ) (hi : i ≤ n+1) :
          coeff i (u (resGal F τ))=coeff i ((P (resGal F τ)-1)*v) := by
        have he := hb τ (i+1) (by omega)
        rwa [hu,hv,mul_left_comm (P (resGal F τ)-1),coeff_X_pow_mul,coeff_X_pow_mul] at he
      intro σ
      have hdiv := ih (b:=v) (c:=u) (act_lower hp (by omega)) hu' fu bu σ
      rw [hu,hv,mul_left_comm (P σ-1),←mul_sub,show n.succ+1=1+(n+1) by omega,pow_add]
      exact mul_dvd_mul (dvd_refl _) hdiv
    obtain ⟨τ,ht⟩ := local_witness hp.1 hdy (fun σ => hb σ 2 (by omega)) hb0
    have hpA := factor_action_low (n:=n.succ+1) hp.1 hc hf ht
    have hp2 (σ : Γ M) : coeff 2 (P (resGal A σ))=0 := by
      rw [hpA σ 2 (by omega),coeff_one]
      simp
    refine boundary_precision (fun u hu hbu => h u hu hbu hp2) hp hc b hb ?_ hpA
    exact fun σ i hi => factor_zero hp.1 hc hf σ i (by omega)

end ReciprocalSums.TameSymbols
