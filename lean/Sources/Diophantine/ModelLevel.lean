import DotsKummerSurjective
import Mathlib.Tactic.LinearCombination

/-! Red44. The actual level-one rational-function step, first for the
everywhere holomorphic numerator after clearing poles. No independence
or ring presentation for an abstract symbol j is used. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace DotsMod
open UpperHalfPlane ModularForm SlashInvariantForm SlashInvariantFormClass
  OnePoint Filter EisensteinSeries Asymptotics Polynomial
open scoped MatrixGroups Topology Manifold

local notation "Δ" => ModularForm.discriminant
def jv (z : ℍ) : ℂ := E₄ z ^ 3 / Δ z

def Fixed (f : ℍ → ℂ) : Prop := ∀ (γ : SL(2,ℤ)) (z : ℍ), f (γ • z) = f z
def Slow (f : ℍ → ℂ) : Prop :=
  ∃ n : ℕ, IsBoundedAtImInfty (fun z : ℍ => Δ z ^ n * f z)

theorem jv_fixed : Fixed jv := by
  let a : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₄.pow 3)
  let d : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
  have hj : jv = ⇑a / ⇑d := by
    funext z
    simp only [a,coe_mcast,ModularForm.coe_pow,Pi.div_apply,Pi.pow_apply]
    <;> rfl
  intro γ z
  have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ,rfl⟩
  have hs : jv ∣[(12:ℤ) - 12] γ = jv := by
    rw [hj,div_slash_SL2]
    simp_rw [SL_slash,slash_action_eqn _ _ hγ]
  simpa only [SL_slash_apply,sub_self,neg_zero,zpow_zero,mul_one] using congrFun hs z

theorem jv_holo : MDiff jv := by
  have ha : MDiff (fun z : ℍ => E₄ z ^ 3) := E₄.holo'.pow 3
  exact ha.div CuspForm.discriminant.holo' discriminant_ne_zero

theorem jv_slow : Slow jv := by
  refine ⟨1,?_⟩
  have he : Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) := tendsto_E_atImInfty
  simp only [pow_one,jv,mul_div_cancel₀ _ (discriminant_ne_zero _)]
  exact (he.pow 3).isBigO_one ℝ

private theorem split_cusp (k : ℤ) (f : ModularForm 𝒮ℒ k)
    (hf : Tendsto f atImInfty (𝓝 0)) :
    ∃ g : ModularForm 𝒮ℒ (k-12), ∀ z, f z = Δ z * g z := by
  let h : CuspForm 𝒮ℒ k :=
    { toSlashInvariantForm := f.toSlashInvariantForm
      holo' := f.holo'
      zero_at_cusps' {c} hc := by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [isZeroAt_iff_forall_SL2Z hc]
        intro γ _
        change IsZeroAtImInfty (⇑f ∣[k] γ)
        rw [show (⇑f ∣[k] γ) = ⇑f from f.slash_action_eq' _ ⟨γ,rfl⟩]
        exact hf }
  exact ⟨CuspForm.discriminantEquiv h,fun z =>
    (ModularForm.discriminant_mul_discriminantEquiv_apply h z).symm⟩

theorem weight_poly (n : ℕ) {k : ℤ} (hk : k = n*12) (f : ModularForm 𝒮ℒ k) :
    ∃ p : ℂ[X], ∀ z : ℍ, f z = p.eval (jv z) * Δ z ^ n := by
  induction n generalizing k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hk
    subst k
    obtain ⟨c,hc⟩ := ModularFormClass.levelOne_weight_zero_const f
    exact ⟨C c,fun z => by rw [pow_zero,mul_one,eval_C]; exact congrFun hc z⟩
  | succ n ih =>
    let c := (UpperHalfPlane.qExpansion 1 f).coeff 0
    let e : ModularForm 𝒮ℒ k :=
      ModularForm.mcast (show ((3*(n+1):ℕ):ℤ)*4=k by omega) (E₄.pow (3*(n+1)))
    have ee (z : ℍ) : e z = E₄ z ^ (3*(n+1)) := by
      simp only [e,coe_mcast,ModularForm.coe_pow,Pi.pow_apply]
    have he : Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) := tendsto_E_atImInfty
    have hf : Tendsto f atImInfty (𝓝 c) :=
      ModularFormClass.tendsto_atImInfty f one_pos one_mem_strictPeriods_SL
    have hlim : Tendsto (⇑(f-c • e)) atImInfty (𝓝 0) := by
      rw [show ⇑(f-c • e)=fun z => f z-c * E₄ z ^ (3*(n+1)) from
        funext fun z => by rw [sub_apply,smul_apply,smul_eq_mul,ee]]
      simpa using hf.sub ((he.pow (3*(n+1))).const_mul c)
    obtain ⟨g,hg⟩ := split_cusp k (f-c • e) hlim
    obtain ⟨p,hp⟩ := ih (by omega) g
    refine ⟨p+C c*X^(n+1),fun z => ?_⟩
    have t := hg z
    rw [sub_apply,smul_apply,smul_eq_mul,ee,hp] at t
    have hpow : (jv z)^(n+1)*Δ z^(n+1) = E₄ z^(3*(n+1)) := by
      rw [←mul_pow,jv,div_mul_cancel₀ _ (discriminant_ne_zero z),pow_mul]
    rw [eval_add,eval_mul,eval_C,eval_pow,eval_X,add_mul,mul_assoc c,hpow]
    linear_combination t

theorem polynomial_of_slow {f : ℍ → ℂ} (hi : Fixed f) (hf : MDiff f) (hb : Slow f) :
    ∃ p : ℂ[X], ∀ z : ℍ, f z = p.eval (jv z) := by
  obtain ⟨n,hn⟩ := hb
  let d : ModularForm 𝒮ℒ ((n:ℤ)*12) := (CuspForm.discriminant : ModularForm 𝒮ℒ 12).pow n
  have hd (z : ℍ) : d z = Δ z ^ n := by
    simp only [d,ModularForm.coe_pow,Pi.pow_apply]
    <;> rfl
  have hs (γ : SL(2,ℤ)) : (⇑d * f) ∣[(n:ℤ)*12] γ = (⇑d * f) := by
    funext z
    have hg := congrFun (show (⇑d ∣[(n:ℤ)*12] γ)=⇑d from d.slash_action_eq' _ ⟨γ,rfl⟩) z
    rw [SL_slash_apply] at hg
    rw [SL_slash_apply,Pi.mul_apply,Pi.mul_apply,hi γ z,mul_right_comm,hg]
  let u : ModularForm 𝒮ℒ ((n:ℤ)*12) :=
    { toFun := ⇑d * f
      slash_action_eq' := fun _ ⟨γ,hγ⟩ ↦ hγ ▸ hs γ
      holo' := d.holo'.mul hf
      bdd_at_cusps' {c} hc := by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hs]
        rw [show ⇑d * f = fun z => Δ z ^ n * f z from
          funext fun z => by rw [Pi.mul_apply,hd]]
        exact hn }
  obtain ⟨p,hp⟩ := weight_poly n rfl u
  refine ⟨p,fun z => ?_⟩
  have h := hp z
  change d z * f z = _ at h
  rw [hd,mul_comm] at h
  exact mul_right_cancel₀ (pow_ne_zero n (discriminant_ne_zero z)) h

end DotsMod
#print axioms DotsMod.jv_fixed
#print axioms DotsMod.jv_holo
#print axioms DotsMod.jv_slow
#print axioms DotsMod.weight_poly
#print axioms DotsMod.polynomial_of_slow
