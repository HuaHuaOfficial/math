import Mathlib

/-!
# Integral norm identities for a cyclic extension
-/
noncomputable section
namespace AstraRay
open Ideal NumberField IsIntegralClosure
open scoped Classical
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [IsGalois K L] [FiniteDimensional K L] {σ : Gal(L/K)}

abbrev aut (σ : Gal(L/K)) := galRestrict (𝓞 K) K L (𝓞 L) σ

def unitAct (σ : Gal(L/K)) : (𝓞 L)ˣ →* (𝓞 L)ˣ :=
  Units.map (aut σ).toMonoidHom

omit [NumberField K] [NumberField L] in
theorem powers_bijective (hg : ∀ x, x ∈ Subgroup.zpowers σ) :
    Function.Bijective (fun i : Fin (Module.finrank K L) => σ^i.val) := by
  have ho := (orderOf_eq_card_of_forall_mem_zpowers hg).trans (IsGalois.card_aut_eq_finrank K L)
  have hs : IsOfFinOrder σ := orderOf_pos_iff.mp (ho.symm ▸ Module.finrank_pos)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [Fintype.card_fin,←Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]⟩
  intro i j he
  have hh := hs.pow_inj_mod.mp he
  rw [ho,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at hh
  exact Fin.ext hh

omit [NumberField K] [NumberField L] in
theorem prod_range (hg : ∀ x, x ∈ Subgroup.zpowers σ)
    {M : Type*} [CommMonoid M] (f : Gal(L/K) → M) :
    (∏ i ∈ Finset.range (Module.finrank K L), f (σ^i))=∏ τ, f τ := by
  rw [←Fin.prod_univ_eq_prod_range (fun i => f (σ^i))]
  exact Fintype.prod_equiv (Equiv.ofBijective _ (powers_bijective hg)) _ f (fun _ => rfl)

omit [NumberField L] [FiniteDimensional K L] in
theorem unit_pow (σ : Gal(L/K)) (u : (𝓞 L)ˣ) (i : ℕ) :
    (algebraMap (𝓞 L) L) (((unitAct σ)^[i] u).val)=
      (σ^i) (algebraMap (𝓞 L) L u.val) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ',AlgEquiv.mul_apply]
    change algebraMap (𝓞 L) L (aut σ _) = _
    rw [aut,algebraMap_galRestrict_apply,ih]

omit [NumberField L] in
theorem prod_unit (hg : ∀ x, x ∈ Subgroup.zpowers σ) (u : (𝓞 L)ˣ) :
    algebraMap (𝓞 L) L ((∏ i ∈ Finset.range (Module.finrank K L), (unitAct σ)^[i] u).val)=
    algebraMap K L (Algebra.norm K (algebraMap (𝓞 L) L u.val)) := by
  have hv (s : Finset ℕ) : (∏ i ∈ s, (unitAct σ)^[i] u).val=∏ i ∈ s, ((unitAct σ)^[i] u).val := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha,Finset.prod_insert ha,Units.val_mul,ih]
  rw [Algebra.norm_eq_prod_automorphisms,
    ←prod_range hg (fun τ => τ (algebraMap (𝓞 L) L u.val)),hv,map_prod]
  exact Finset.prod_congr rfl (fun i _ => unit_pow σ u i)

theorem norm_integral (x : 𝓞 L) :
    ∃ y : 𝓞 K, algebraMap (𝓞 K) K y = Algebra.norm K (algebraMap (𝓞 L) L x) ∧
    algebraMap (𝓞 K) (𝓞 L) y=∏ τ : Gal(L/K), aut τ x := by
  let z := ∏ τ : Gal(L/K), aut τ x
  have hz : algebraMap (𝓞 L) L z =
      algebraMap K L (Algebra.norm K (algebraMap (𝓞 L) L x)) := by
    unfold z
    rw [Algebra.norm_eq_prod_automorphisms,map_prod]
    exact Finset.prod_congr rfl (fun τ _ => algebraMap_galRestrict_apply (𝓞 K) τ x)
  have hi : ∀ τ : Gal(L/K), τ • z=z := by
    intro τ
    apply RingOfIntegers.coe_injective
    change τ (algebraMap (𝓞 L) L z) = algebraMap (𝓞 L) L z
    rw [hz,AlgEquiv.commutes]
  obtain ⟨y,hy⟩ := Algebra.IsInvariant.isInvariant (A:=𝓞 K) z hi
  refine ⟨y,?_,hy⟩
  apply (algebraMap K L).injective
  rw [←IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
    hy,hz]

end AstraRay
#print axioms AstraRay.prod_unit
#print axioms AstraRay.norm_integral
