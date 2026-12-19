import ReciprocalSums.RayClassGroups.Inertia

/-!
# Unramified places from the actual absolute inertia subgroup
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open Ideal NumberField IntermediateField ReciprocalSums.Frobenius IsDedekindDomain
open scoped Classical Pointwise

def Off (π : ZI) (g : GI) : Prop :=
  ∃ Q : Ideal ZI, Q.IsPrime ∧ π∉Q ∧
    ∀ t : ZI, Ideal.Quotient.mk Q (g • t)=Ideal.Quotient.mk Q t

variable {K L : IntermediateField ℚ AA} [NumberField K] [NumberField L]
    [Algebra K L] [IsScalarTower K L AA] [IsGalois K L] [FiniteDimensional K L]

omit [NumberField L] [NumberField K] [IsGalois K L] [FiniteDimensional K L] in
theorem lift_fixes {τ : Gal(L/K)} {g : GI}
    (hg : ∀ x : L, g x=(τ x:AA)) : g∈K.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let y : K := ⟨x,hx⟩
  change g (algebraMap K AA y)=algebraMap K AA y
  rw [IsScalarTower.algebraMap_apply K L AA]
  exact (hg _).trans (congrArg (algebraMap L AA) (τ.commutes y))

theorem unramified_off {π : 𝓞 K}
    (hun : ∀ g ∈ K.fixingSubgroup, Off (algebraMap (𝓞 K) ZI π) g → g∈L.fixingSubgroup)
    {v : HeightOneSpectrum (𝓞 K)} (hv : π∉v.asIdeal) :
    Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
  apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
  intro P hP hPv
  let : P.IsMaximal := hP.isMaximal (ne_bot_of_liesOver_of_ne_bot v.ne_bot P)
  let : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  rw [←ramificationIdxIn_eq_ramificationIdx v.asIdeal P Gal(L/K),
    ←card_inertia_eq_ramificationIdxIn (G:=Gal(L/K)) v.asIdeal P]
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨1,fun τ => Subtype.ext ?_⟩
  obtain ⟨Q,g,hQ,hQ',hg,he⟩ := lift_inertia τ.property
  have hn : algebraMap (𝓞 K) ZI π∉Q := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) ZI,←mem_under,hQ',
      ←Ideal.mem_of_liesOver P v.asIdeal]
    exact hv
  have hh := hun g (lift_fixes hg) ⟨Q,hQ,hn,he⟩
  apply AlgEquiv.ext
  intro x
  exact Subtype.ext ((hg x).symm.trans ((IntermediateField.mem_fixingSubgroup_iff L _).mp hh _ x.property))

theorem unramified_elsewhere {π : 𝓞 K} {R : HeightOneSpectrum (𝓞 K)} {n : ℕ}
    (hun : ∀ g ∈ K.fixingSubgroup, Off (algebraMap (𝓞 K) ZI π) g → g∈L.fixingSubgroup)
    (hπ : R.asIdeal^n=span {π}) :
    ∀ v : HeightOneSpectrum (𝓞 K), v≠R → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
  intro v hv
  apply unramified_off hun
  intro hm
  have hd : v.asIdeal ∣ R.asIdeal :=
    v.prime.dvd_of_dvd_pow (n:=n) (by rw [hπ,Ideal.dvd_span_singleton]; exact hm)
  exact hv (HeightOneSpectrum.ext
    ((R.isPrime.isMaximal R.ne_bot).eq_of_le v.isPrime.ne_top (Ideal.dvd_iff_le.mp hd)).symm)

end ReciprocalSums.RayClassGroups
