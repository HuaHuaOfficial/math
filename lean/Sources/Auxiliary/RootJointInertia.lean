import RootJointSwitch
import AstraOddSample

set_option autoImplicit false
noncomputable section
namespace G5.RootJoint
open AstraSelmer AstraFrob

theorem inertia_rational {p b : ℕ} {τ : GI} (hτ : AtInertia p τ)
    (hp : ¬p∣2) (hb : ¬p∣b) {x : AA} (hx : x^2=(b:AA)) : τ x=x := by
  obtain ⟨u,hu⟩ := ZI_pow (p:=2) (b:ZI)
  have he : (u:AA)^2=(b:AA) := by exact_mod_cast hu
  have hf : τ (u:AA)=u := congrArg (fun x:ZI => (x:AA))
    (hτ.rational hp hb 1 (by simpa using hu))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans he.symm) with h|h <;>
    rw [h] <;> simp [hf]

theorem prime_flip (p : ℕ) (hp : p.Prime) :
    ∃ τ : GI, AtInertia p τ ∧ ∀ x : AA, x^2=(p:AA) → τ x= -x := by
  obtain ⟨u,hu⟩ := ZI_pow (p:=2) (p:ZI)
  obtain ⟨τ,ht,hf⟩ := inertia_flip hp hu
  have he : (u:AA)^2=(p:AA) := by exact_mod_cast hu
  have hf' : τ (u:AA)= -(u:AA) := congrArg (fun x:ZI => (x:AA)) hf
  refine ⟨τ,ht,fun x hx => ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans he.symm) with h|h <;>
    rw [h] <;> simp [hf']

theorem norm_product (σ : GI) {q : ℕ} {c e : ℤ} {z u : AA}
    (hz : z^2=2) (hσ : σ z= -z) (hn : c^2-2*e^2=(q:ℤ))
    (hu : u^2=(c:AA)+(e:AA)*z) : (u*σ u)^2=(q:AA) := by
  have hn' : (c:AA)^2-2*(e:AA)^2=(q:AA) := by exact_mod_cast hn
  rw [mul_pow,←map_pow,hu,map_add,map_intCast,map_mul,map_intCast,hσ]
  linear_combination hn' - (e:AA)^2*hz

theorem toggle {K : ℕ} {ε m : ℚ} (smp : DotsCurve.Sample K ε m)
    {r s w z : AA} (hr : r^2=ι ℚ m) (hs : s^2=ι ℚ (1-m))
    (hw : w^2=2*(1+r)) (hz : z^2=2) (p : ℕ) (hp : p.Prime) (hp2 : ¬p∣2) :
    ∃ ρ : GI,
      (∀ (a : ℚ) (x : AA), x^2=ι ℚ a → ρ x=x) ∧
      (∀ ξ : AA, IsOfFinOrder ξ → ρ ξ=ξ) ∧ ρ w=w ∧
      ∀ (q : ℕ), q.Prime → ∀ (c e : ℤ) (u : AA),
        c^2-2*e^2=(q:ℤ) → u^2=(c:AA)+(e:AA)*z →
        ρ u=if q=p then -u else u := by
  obtain ⟨σ,hσ,-,hσr,hσs⟩ := sample_odd_switch smp
  obtain ⟨τ,hτ,hτp⟩ := prime_flip p hp
  have hτz : τ z=z := inertia_rational hτ hp2 hp2 hz
  refine ⟨switch σ τ,fun a x hx => switch_radical σ τ hx,
    fun ξ hξ => switch_root_of_unity σ τ hξ,?_,?_⟩
  · exact switch_keeps_quartic σ τ smp.gates.2.1.ne hr hs hw
      (hσr r hr) (hσs s hs)
  intro q hq c e u hn hu
  have hP := norm_product σ hz (hσ z hz) hn hu
  have hu0 : u≠0 := by
    intro h
    rw [h,zero_mul,zero_pow (by decide)] at hP
    exact (Nat.cast_ne_zero.mpr hq.ne_zero : (q:AA)≠0) hP.symm
  have htu : τ u=u ∨ τ u= -u := sq_eq_sq_iff_eq_or_eq_neg.mp (by
    rw [←map_pow,hu,map_add,map_intCast,map_mul,map_intCast,hτz])
  by_cases hqp : q=p
  · rw [ite_eq_left hqp]
    apply switch_product_negated σ τ hu0 htu
    exact hτp _ (hqp ▸ hP)
  · rw [ite_eq_right hqp]
    apply switch_product_fixed σ τ hu0 htu
    exact inertia_rational hτ hp2
      ((Nat.prime_dvd_prime_iff_eq hp hq).not.mpr (Ne.symm hqp)) hP

end G5.RootJoint
#print axioms G5.RootJoint.prime_flip
#print axioms G5.RootJoint.norm_product
#print axioms G5.RootJoint.toggle
