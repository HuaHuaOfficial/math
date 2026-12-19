import ReciprocalSums.RayClassGroups.Odd
import ReciprocalSums.RayClassGroups.RootLift

/-!
# Normalizing the radical and propagating its dyadic leading term
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace Ideal NumberField IntermediateField
open scoped Classical Pointwise

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    {θ a π : 𝓞 L} {v : (𝓞 L)ˣ} {σ : Gal(L/K)} {j : ℕ}

theorem normal_radical (hun : Algebra.IsUnramifiedIn (𝓞 L) (span {(2:ℤ)}))
    (hπ : (2:𝓞 L)∣π-1) (hn : θ≠0) (hθ : θ∣π^j)
    (he : v.val^2*aut σ θ=θ)
    (hv : Algebra.norm K (algebraMap (𝓞 L) L v.val)= -1) :
    ∃ (x : 𝓞 L) (u : (𝓞 L)ˣ) (b : ℕ), 1+2*x≠0 ∧ 1+2*x∣π^b ∧
      u.val^2*aut σ (1+2*x)=1+2*x ∧
      Algebra.norm K (algebraMap (𝓞 L) L u.val)= -1 := by
  obtain ⟨e,ho,x,hx⟩ := odd_exponent hun hπ hθ
  have h : 1+2*x=θ^e := by linear_combination -hx
  refine ⟨x,v^e,j*e,?_,?_,?_,?_⟩
  · rw [h]
    exact pow_ne_zero _ hn
  · rw [h,pow_mul]
    exact pow_dvd_pow_of_dvd hθ _
  · rw [h,Units.val_pow_eq_pow_val,pow_right_comm,map_pow,←mul_pow,he]
  rw [Units.val_pow_eq_pow_val,map_pow,map_pow,hv,ho.neg_one_pow]

theorem stable_residue (hun : Algebra.IsUnramifiedIn (𝓞 L) (span {(2:ℤ)}))
    (hg : ∀ x : Gal(L/K), x∈Subgroup.zpowers σ)
    (he : v.val^2*aut σ (1+2*a)=1+2*a) (τ : Gal(L/K)) :
    (2:𝓞 L)∣aut τ a-a := by
  rw [map_add,map_one,map_mul,map_ofNat] at he
  have hn := invariant_mod_two hun he
  have hpow (i : ℕ) : (2:𝓞 L)∣aut (σ^i) a-a := by
    induction i with
    | zero => simp [aut]
    | succ i ih =>
      rw [pow_succ,aut,map_mul,AlgEquiv.mul_apply]
      have ht : (2:𝓞 L) ∣ aut (σ^i) (aut σ a)-aut (σ^i) a := by
        simpa only [map_sub,map_ofNat] using map_dvd (aut (σ^i)) hn
      simpa only [sub_add_sub_cancel] using dvd_add ht ih
  obtain ⟨i,rfl⟩ := (powers_bijective hg).surjective τ
  exact hpow i.val

theorem absolute_residue {E F : IntermediateField ℚ AA} [NumberField E] [NumberField F]
    [Algebra E F] [IsScalarTower E F AA] [IsGalois E F] [FiniteDimensional E F]
    {x : 𝓞 F} {u : (𝓞 F)ˣ} {s : E.fixingSubgroup}
    (hun : Algebra.IsUnramifiedIn (𝓞 F) (span {(2:ℤ)}))
    (hg : ∀ y : Gal(F/E), y∈Subgroup.zpowers (finite_res F s))
    (he : u.val^2*aut (finite_res F s) (1+2*x)=1+2*x)
    (g : GI) (h : g∈E.fixingSubgroup) :
    (2:ZI)∣g • algebraMap (𝓞 F) ZI x-algebraMap (𝓞 F) ZI x := by
  have ht := stable_residue hun hg he (finite_res F ⟨g,h⟩)
  simpa only [map_ofNat,map_sub,finite_res_integer] using map_dvd (algebraMap (𝓞 F) ZI) ht

end ReciprocalSums.RayClassGroups
