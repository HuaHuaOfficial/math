import ReciprocalSums.RayClassGroups.Orbit
import ReciprocalSums.RayClassGroups.Depend

/-!
# A norm-minus-one unit in a cyclic dyadic extension ramified at one prime

The only possible obstruction to descending the ideals of the Hilbert
90 witnesses is the single exceptional norm exponent. Two independent
coinvariants cannot both be supported by that exponent.
-/
noncomputable section
namespace ReciprocalSums.RayClassGroups
open Ideal NumberField IsIntegralClosure IsDedekindDomain
open scoped Classical
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [IsGalois K L] [FiniteDimensional K L] {σ : Gal(L/K)}
    {R : HeightOneSpectrum (𝓞 K)} {k : ℕ}

omit [NumberField L] [FiniteDimensional K L] in
theorem unit_coboundary {x : 𝓞 L} {y : 𝓞 K} {u w : (𝓞 L)ˣ} {h : ℕ}
    (hx : x≠0) (he : u.val * aut σ x=x) (hw : x^h=algebraMap (𝓞 K) (𝓞 L) y*w.val)
    (ho : Odd h) :
    red (𝓞 L)ˣ u ∈ (step (push (unitAct σ))).range := by
  have hy : algebraMap (𝓞 K) (𝓞 L) y≠0 := by
    intro hz
    exact pow_ne_zero h hx (by rw [hw,hz,zero_mul])
  have he' := congrArg (fun z => z^h) he
  rw [mul_pow,←map_pow,hw,map_mul,(aut σ).commutes,mul_left_comm] at he'
  have hv : u^h=step (unitAct σ) w := by
    change u^h=w / unitAct σ w
    have hv' : u^h*unitAct σ w=w := by
      apply Units.ext
      rw [Units.val_mul,Units.val_pow_eq_pow_val]
      exact mul_left_cancel₀ hy he'
    calc
      _ = (u^h*unitAct σ w) / unitAct σ w := by simp
      _ = _ := by rw [hv']
  refine ⟨red (𝓞 L)ˣ w,?_⟩
  change red (𝓞 L)ˣ w/push (unitAct σ) (red (𝓞 L)ˣ w)=_
  rw [push_red,←map_div,show w/unitAct σ w=u^h from hv.symm,map_pow,odd_red ho]

theorem norm_nontrivial [IsCyclic Gal(L/K)] (hg : ∀ x, x ∈ Subgroup.zpowers σ)
    (hdim : 2 ≤ Module.finrank ℚ K) (hk : Module.finrank K L=2^k)
    (ho : Odd (Fintype.card (ClassGroup (𝓞 K))))
    (hun : ∀ v : HeightOneSpectrum (𝓞 K), v≠R → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    ∃ u : (𝓞 L)ˣ, Algebra.norm K (algebraMap (𝓞 L) L u.val)≠1 := by
  by_contra! hn
  have hL : 2 * 2^k ≤ Module.finrank ℚ L := by
    rw [←hk,←Module.finrank_mul_finrank ℚ K L]
    exact Nat.mul_le_mul_right _ hdim
  have hprod (x : (𝓞 L)ˣ) : (∏ i ∈ Finset.range (2^k), (unitAct σ)^[i] x)=1 := by
    apply Units.ext
    apply RingOfIntegers.coe_injective
    rw [←hk,prod_unit hg,hn,map_one,Units.val_one,map_one]
  obtain ⟨u,v,huv⟩ := two_independent (unitAct σ) hL hprod
  obtain ⟨x,I,hx,hx',hi,hi'⟩ := integral_witness hg (hn u)
  obtain ⟨z,J,hz,hz',hj,hj'⟩ := integral_witness hg (hn v)
  rw [hk] at hi' hj'
  obtain ⟨a,b,h,he⟩ := dependent_weights k (weight R I) (weight R J)
  obtain ⟨y,w,hw⟩ := descend_two hi hj hi' hj' hun h
  apply huv a b he
  apply unit_coboundary (σ:=σ) (mul_ne_zero (pow_ne_zero a hx) (pow_ne_zero b hz)) _ hw ho
  rw [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,map_mul,map_pow,map_pow,
    mul_mul_mul_comm,←mul_pow,←mul_pow,hx',hz']

end ReciprocalSums.RayClassGroups
