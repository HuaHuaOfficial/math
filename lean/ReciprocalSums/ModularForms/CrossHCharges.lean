import ReciprocalSums.ModularForms.CrossHOverflow

/-! The T-axis coefficient cost for the genuine strict module. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Scarcity
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.CrossPrime.Triad.Artin
open ReciprocalSums.DescentCohomology.Dual
open Matrix
open scoped Classical Matrix
open PowerSeries
open ReciprocalSums.DescentCohomology.Scarcity (Line put small_digit price Credit area)
variable {K:Type} [Field K] {m D:K} {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]}
  {a b n e t:ℕ} {J:Type} [Fintype J]
theorem paired_put (l:ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n))
    (x:Cell m D s v I F a b n) (w:Line) :
    paired l x (put w) =
      ∑i∈Finset.range (b+1),(PadicInt.toZModPow a (coeff i w)).val • l ((T^i) x) := by
  change (∑ i∈Finset.range (b+1), ∑ j∈Finset.range (n+1),
    l (digitAct ((U^j) ((T^i) x)) (coeff j (coeff i (put w)))))=_
  refine Finset.sum_congr rfl fun i _=>?_
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · rw [put,coeff_map,coeff_zero_eq_constantCoeff,constantCoeff_C,pow_zero,
      digitAct_val,map_nsmul]
    rfl
  intro j _ hj
  rw [put,coeff_map,coeff_C,ite_eq_right hj,map_zero,map_zero]

theorem pure_price (l:J→ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a b n))
    (hf:Function.Injective (probes T l (b+1)))
    (y:J→Line) (hy:IntegralRow l (put ∘ y))
    (he:e≤a) {j:J} (hj:PadicInt.toZModPow e (coeff t (y j))≠0) :
    Nat.card (Cell m D s v I F a b n) * (2^(a-e))^((b+1)/(t+1)) ≤
      (2^a)^(Fintype.card J*(b+1)) := by
  apply price T l killed t_zero hf (fun i u=>(PadicInt.toZModPow a (coeff u (y i))).val)
    _ (small_digit he _ hj) (Nat.div_mul_le_self _ _)
  intro x
  simpa only [Function.comp_apply,paired_put] using hy x

theorem pure_vanish (l:J→ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s v I F a a n))
    (hf:Function.Injective (probes T l (a+1)))
    (y:J→Line) (hy:IntegralRow l (put ∘ y))
    (he:2*e<a) (ht:t≤a)
    (hc:Credit (Cell m D s v I F a a n) a (Fintype.card J) (4*(t+1))) (j:J) :
    PadicInt.toZModPow e (coeff t (y j))=0 := by
  by_contra h
  have hp:=pure_price l hf y hy (by omega:e≤a) h
  have h0:0<Nat.card (Cell m D s v I F a a n):=by
    by_contra h0
    unfold Credit at hc
    rw [Nat.eq_zero_of_not_pos h0,zero_mul] at hc
    exact (by positivity:(0:ℕ)<(2^a)^(Fintype.card J*(a+1))).not_ge hc
  rw [←pow_mul] at hp
  exact (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (area he ht)) h0).not_ge (hp.trans hc)

end ReciprocalSums.CrossPrime.Triad.Scarcity

end
