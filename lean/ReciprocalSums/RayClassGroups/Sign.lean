import ReciprocalSums.RayClassGroups.Idempotent

/-!
# The two dyadic inertia possibilities

For a normalized radicand 1+2a with a idempotent modulo two,
(1-a) and a select the two congruence classes already over the integers.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace Ideal NumberField
open scoped Classical Pointwise
variable {Q : Ideal ZI} {g : GI} {a z u i : ZI}

theorem select_half (hq : Q.IsPrime)
    (he : ∀ t : ZI, Ideal.Quotient.mk Q (g • t)=Ideal.Quotient.mk Q t)
    (hu : u∉Q) (hh : g • u=u) (hz : z∉Q) (hs : g • z^2=z^2)
    (hd : (4:ZI)∣(u*z)^2-u^2) : g • z=z := by
  rw [i_pow] at hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · exact h
  have hv : u*z∈Q :=
    half_flip he hh (by rw [i_mul,hh,h,mul_neg]) hd
  exact False.elim (hz ((hq.mem_or_mem hv).resolve_left hu))

theorem dyadic_select (hq : Q.IsPrime) (h₂ : (2:ZI)∈Q)
    (he : ∀ t : ZI, Ideal.Quotient.mk Q (g • t)=Ideal.Quotient.mk Q t)
    (hi : i^2= -1) (ha : (2:ZI)∣a*(1-a))
    (hz : z^2=1+2*a) (hf : g • a=a) :
    (a∈Q → g • z=z) ∧ (a∉Q → g • (i*z)=i*z) := by
  have hs : g • z^2=z^2 := by
    rw [hz,smul_add,smul_one,i_mul,hf,show g • (2:ZI)=2 from i_nat g 2]
  have hn : z∉Q := by
    intro h
    have hh := Q.pow_mem_of_mem h 2 (by decide)
    rw [hz] at hh
    apply hq.ne_top
    exact (Ideal.eq_top_iff_one _).mpr (by simpa using Q.sub_mem hh (Q.mul_mem_right a h₂))
  obtain ⟨b,hb⟩ := ha
  constructor
  · intro h
    have hu : 1-a∉Q := by
      intro h'
      exact hq.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using Q.add_mem h' h))
    apply select_half hq he hu (by rw [smul_sub,smul_one,hf]) hn hs
    refine ⟨b*(1-a),?_⟩
    rw [mul_pow,hz]
    linear_combination 2*(1-a)*hb

  intro h
  have hi' : i∉Q := by
    intro hm
    have hh := Q.pow_mem_of_mem hm 2 (by decide)
    rw [hi] at hh
    exact hq.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using Q.neg_mem hh))
  have hn' : i*z∉Q := fun ht => hn ((hq.mem_or_mem ht).resolve_left hi')
  have hs' : g • (i*z)^2=(i*z)^2 := by rw [mul_pow,i_mul,hi,smul_neg,smul_one,hs]
  apply select_half hq he h hf hn' hs'
  refine ⟨a*b-a^2,?_⟩
  rw [mul_pow,mul_pow,hi,hz]
  linear_combination 2*a*hb

theorem odd_fixed {π : ZI} {j : ℕ} (hq : Q.IsPrime) (h₂ : (2:ZI)∉Q)
    (he : ∀ t : ZI, Ideal.Quotient.mk Q (g • t)=Ideal.Quotient.mk Q t)
    (hπ : π∉Q) (hd : z^2∣π^j) (hs : g • z^2=z^2) : g • z=z := by
  rw [i_pow] at hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · exact h
  have hx := Ideal.Quotient.eq.mp (he z).symm
  rw [h,sub_neg_eq_add,←two_mul] at hx
  have hv := (hq.mem_or_mem hx).resolve_left h₂
  exact False.elim (hπ (hq.mem_of_pow_mem _ (Q.mem_of_dvd hd (Q.pow_mem_of_mem hv 2 (by decide)))))

end ReciprocalSums.RayClassGroups
