import ReciprocalSums.Frobenius.InertiaRoots
import ReciprocalSums.LocalFields.OneHalf
import ReciprocalSums.QuadraticOrders.OrderSplit

/-! Inertia away from a specified dyadic place in the absolute field.
At the other place, an integral half-difference detects the sign of
a square root, even in residue characteristic two. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open Ideal NumberField ReciprocalSums.Frobenius MulAction ReciprocalSums.QuadraticOrders
open scoped Classical Pointwise
variable {ω z c : ZI} {g σ : GI}

def Away (ω : ZI) (g : GI) : Prop :=
  ∃ Q : Ideal ZI, Q.IsPrime ∧ ((2:ZI) ∉ Q ∨ 1-ω ∈ Q) ∧
    ∀ t : ZI, Ideal.Quotient.mk Q (g • t)=Ideal.Quotient.mk Q t

theorem away_conj (h : Away ω g) (σ : GI) : Away (σ • ω) (σ*g*σ⁻¹) := by
  obtain ⟨Q,hQ,hc,he⟩ := h
  refine ⟨σ • Q,inferInstance,?_,fun t => ?_⟩
  · rw [mem_pointwise_smul_iff_inv_smul_mem,mem_pointwise_smul_iff_inv_smul_mem,
      smul_sub,smul_one,inv_smul_smul]
    have hh : σ⁻¹ • (2:ZI) = 2 := i_nat _ 2
    rwa [hh]
  rw [Ideal.Quotient.eq,mem_pointwise_smul_iff_inv_smul_mem,smul_sub,
    mul_smul,mul_smul,inv_smul_smul]
  exact Ideal.Quotient.eq.mp (he _)

theorem away_odd {p : ℕ} (ho : ¬p ∣ 2) (h : AtInertia p g) (ω : ZI) : Away ω g := by
  obtain ⟨Q,hQ,hp,he⟩ := h
  refine ⟨Q,hQ,Or.inl ?_,he⟩
  intro hm
  apply ho
  rw [←CharP.cast_eq_zero_iff (ZI ⧸ Q) p]
  rw [←map_natCast (Ideal.Quotient.mk Q),Ideal.Quotient.eq_zero_iff_mem]
  exact hm

theorem half_flip {Q : Ideal ZI} (hg : ∀ x : ZI,
    Ideal.Quotient.mk Q (g • x)=Ideal.Quotient.mk Q x)
    (hc : g • c=c) (hz : g • z= -z) (h : (4:ZI) ∣ z^2-c^2) : z ∈ Q := by
  obtain ⟨t,ht⟩ := half_integral h
  have hh := congrArg (fun x : ZI => g • x) ht
  change g • (z-c)=g • (2*t) at hh
  rw [smul_sub,i_mul,hz,hc,show g • (2:ZI)=2 from i_nat _ 2] at hh
  have he : z=t-g • t := by
    apply mul_left_cancel₀ (by norm_num : (2:ZI)≠0)
    linear_combination ht - hh
  rw [he]
  exact Ideal.Quotient.eq.mp (hg t).symm

theorem away_fixed {k : ℕ} (h : Away ω g)
    (hω : g • ω=ω) (hc : g • c=c) (hz : g • z^2=z^2)
    (hd : z^2 ∣ (2:ZI)^k)
    (hu : ∀ Q : Ideal ZI, Q.IsPrime → (2:ZI) ∈ Q → 1-ω ∈ Q → z^2 ∉ Q)
    (hm : (4:ZI) ∣ ω^2*(z^2-c^2)) : g • z=z := by
  rw [i_pow] at hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with hf | hf
  · exact hf
  obtain ⟨Q,hQ,he,hg⟩ := h
  by_cases h2 : (2:ZI) ∈ Q
  · have h₁ := he.resolve_left (not_not.mpr h2)
    have hx : ω*z ∈ Q := half_flip (c:=ω*c) hg
      (by rw [i_mul,hω,hc]) (by rw [i_mul,hω,hf,mul_neg])
      (by rw [mul_pow,mul_pow,←mul_sub];exact hm)
    have hw : ω ∉ Q := by
      intro hw
      apply hQ.ne_top
      exact (Ideal.eq_top_iff_one _).mpr (by simpa using Q.add_mem h₁ hw)
    have hz' := (hQ.mem_or_mem hx).resolve_left hw
    exact False.elim (hu Q hQ h2 h₁ (Q.pow_mem_of_mem hz' 2 (by decide)))
  have hx : 2*z ∈ Q := by
    have hh := Ideal.Quotient.eq.mp (hg z).symm
    rwa [hf,sub_neg_eq_add,←two_mul] at hh
  have hz' := (hQ.mem_or_mem hx).resolve_left h2
  have hh := Q.mem_of_dvd hd (Q.pow_mem_of_mem hz' 2 (by decide))
  exact False.elim (h2 (hQ.mem_of_pow_mem _ hh))

end ReciprocalSums.OnePlace
