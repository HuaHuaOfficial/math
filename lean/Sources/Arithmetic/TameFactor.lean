import AstraRamConj

/-!
# Detecting the action from a primitive twisted cochain

A primitive cocycle factoring through a quotient forces the action to
factor through that same quotient. This uses only the first coefficient
of a witness to primitivity and multiplication of truncated series.
-/
noncomputable section
namespace AstraTame
open AstraSelmer PowerSeries
variable {K M : Type} [Field K] [Field M] {P c : Γ K → PS} {n : ℕ}

def FactorsTo (n : ℕ) (F : K →+* M) (c : Γ K → PS) : Prop :=
  ∀ (σ : Γ M) (τ : Γ K), ∀ i ≤ n, coeff i (c (resGal F σ*τ))=coeff i (c τ)

theorem coc_one (hp : ∀ σ, coeff 0 (P σ)=1) (hc : CocTo n P c) :
    ∀ i ≤ n, coeff i (c 1)=0 := by
  apply coeff_cancel (hp 1)
  intro i hi
  have h := (hc i hi).2 1 1
  rw [one_mul,map_add,mul_comm (P 1)] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem factor_zero {F : K →+* M} (hp : ∀ σ, coeff 0 (P σ)=1)
    (hc : CocTo n P c) (hf : FactorsTo n F c) (σ : Γ M) (i : ℕ) (hi : i ≤ n) :
    coeff i (c (resGal F σ))=0 := by
  simpa only [mul_one,coc_one hp hc i hi] using hf σ 1 i hi

theorem factor_action {F : K →+* M} (hp : ∀ σ, coeff 0 (P σ)=1)
    (hc : CocTo n P c) (hf : FactorsTo n F c) {τ : Γ K} (ht : coeff 0 (c τ)≠0)
    (σ : Γ M) (i : ℕ) (hi : i ≤ n) : coeff i (P (resGal F σ))=coeff i 1 := by
  have ht' : coeff 0 (c τ)=1 := (by decide : ∀ x : ZMod 2, x≠0 → x=1) _ ht
  rw [←sub_eq_zero,←map_sub]
  apply coeff_cancel ht' _ i hi
  intro j hj
  have he := hf σ τ j hj
  rw [(hc j hj).2,map_add,factor_zero hp hc hf σ j hj,zero_add] at he
  rw [sub_mul,one_mul,map_sub,he,sub_self]

end AstraTame
#print axioms AstraTame.coc_one
#print axioms AstraTame.factor_action
