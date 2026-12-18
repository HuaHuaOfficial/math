import ReceiverCMPrimitiveQ

/-! RR18d. Same-m integer Euler family with an arbitrary *recorded*
bad-prime table. The good-prime traces are CP218 point counts, and
the estimate is elementary; neither modularity nor Hasse is invoked. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace DotsCurve.Center.Receiver.CM.QSeries
open AstraSelmer TateImage WeierstrassCurve
open scoped Classical

def factor (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (p k : ℕ) : ℤ :=
  if p ∣ N then b p ^ k else localCoeff m p k

def a (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, factor m N b p (n.factorization p)

theorem a_one (m : ℚ) (N : ℕ) (b : ℕ → ℤ) : a m N b 1 = 1 := by simp [a]

theorem a_zero (m : ℚ) (N : ℕ) (b : ℕ → ℤ) : a m N b 0 = 0 := by simp [a]

private def other (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (p n : ℕ) : ℤ :=
  ∏ r ∈ n.primeFactors.erase p, factor m N b r (n.factorization r)

variable {m : ℚ} {N p : ℕ} {b : ℕ → ℤ}

private theorem split_a (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    a m N b n = factor m N b p (n.factorization p) * other m N b p n := by
  rw [a,ite_eq_right hn,other]
  by_cases h : p ∣ n
  · exact (Finset.mul_prod_erase _ _ (Nat.mem_primeFactors.mpr ⟨hp,h,hn⟩)).symm
  have hh : p ∉ n.primeFactors := fun H => h (Nat.mem_primeFactors.mp H).2.1
  rw [Finset.erase_eq_of_notMem hh, Nat.factorization_eq_zero_of_not_dvd h,
    show factor m N b p 0 = 1 by simp [factor,localCoeff],one_mul]

private theorem other_mul (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    other m N b p (p*n) = other m N b p n := by
  unfold other
  rw [Nat.primeFactors_mul hp.ne_zero hn,hp.primeFactors,
    show ({p} : Finset ℕ) ∪ n.primeFactors = insert p n.primeFactors by ext; simp,
    Finset.erase_insert_eq_erase]
  refine Finset.prod_congr rfl ?_
  intro r hr
  obtain ⟨hrp,hrn⟩ := Finset.mem_erase.mp hr
  have h : ¬r ∣ p := mt (hp.dvd_iff_eq (Nat.mem_primeFactors.mp hrn).1.ne_one).mp hrp.symm
  rw [Nat.factorization_mul hp.ne_zero hn,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h,zero_add]

private theorem split_mul (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    a m N b (p*n) = factor m N b p (n.factorization p+1) * other m N b p n := by
  rw [split_a hp (mul_ne_zero hp.ne_zero hn),other_mul hp hn,
    Nat.factorization_mul hp.ne_zero hn,Finsupp.add_apply,hp.factorization_self,add_comm 1]

theorem a_good [hf : Fact p.Prime] (hp : ¬p ∣ N) (n : ℕ) :
    a m N b (p*n) = pointTrace m p * a m N b n -
      (if p ∣ n then (p:ℤ) * a m N b (n/p) else 0) := by
  by_cases hn : n = 0
  · subst n
    simp [a_zero]
  by_cases h : p ∣ n
  · rw [ite_eq_left h]
    obtain ⟨k,rfl⟩ := h
    have hk : k ≠ 0 := right_ne_zero_of_mul hn
    rw [Nat.mul_div_cancel_left _ hf.out.pos,
      split_mul hf.out hn,split_mul hf.out hk,split_a hf.out hk,other_mul hf.out hk,
      Nat.factorization_mul hf.out.ne_zero hk,Finsupp.add_apply,hf.out.factorization_self,
      add_comm 1]
    simp only [factor,ite_eq_right hp,localCoeff,aprime,dite_eq_left hf.out]
    ring
  rw [ite_eq_right h,sub_zero,split_mul hf.out hn,split_a hf.out hn,
    Nat.factorization_eq_zero_of_not_dvd h]
  simp [factor,hp,localCoeff,aprime,hf.out]

theorem a_bad [hf : Fact p.Prime] (hp : p ∣ N) (n : ℕ) :
    a m N b (p*n) = b p * a m N b n := by
  by_cases hn : n = 0
  · subst n
    simp [a_zero]
  rw [split_mul hf.out hn,split_a hf.out hn]
  simp only [factor,ite_eq_left hp,pow_succ']
  ring

theorem a_keep (m : ℚ) (b : ℕ → ℤ) {n : ℕ}
    (hz : N ≠ 0) (hd : 2 ∣ N) (hk : keep N n) : a m N b n = euler m n := by
  have hn : n ≠ 0 := by intro h; have := hk.1; simp [h] at this
  rw [a,ite_eq_right hn,euler]
  refine Finset.prod_congr rfl ?_
  intro p h
  obtain ⟨hp,hdv,_⟩ := Nat.mem_primeFactors.mp h
  have hc := (keep_iff hz hd).mp hk
  have hx : ¬p ∣ N := fun hx => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hdv hx)
  rw [factor,ite_eq_right hx]

theorem trace_bound (m : ℚ) (p : ℕ) [hf : Fact p.Prime] :
    |pointTrace m p| ≤ (p:ℤ)^2 := by
  let u := muBar m p
  let _ := prime_points_finite u
  let _ := Fintype.ofFinite (Points u)
  let f : Points u → Option (ZMod p × ZMod p)
    | .zero => none
    | .some x y _ => some (x,y)
  have hi : Function.Injective f := by
    intro P Q
    cases P <;> cases Q <;> simp [f]
  have hcard : pointCount m p ≤ p*p+1 := by
    change Nat.card (Points u) ≤ _
    rw [Nat.card_eq_fintype_card]
    have h := Fintype.card_le_of_injective f hi
    rwa [Fintype.card_option,Fintype.card_prod,ZMod.card] at h
  have hlo : (0:ℤ) < pointCount m p := by exact_mod_cast pointCount_pos m p
  have hpp : (2:ℤ) ≤ p := by exact_mod_cast hf.out.two_le
  have huv : (pointCount m p:ℤ) ≤ (p:ℤ)*p+1 := by exact_mod_cast hcard
  rw [pointTrace,abs_le]
  constructor <;> nlinarith

theorem a_bound (hb : ∀ p : ℕ, p.Prime → p ∣ N → |b p| ≤ (p:ℤ)^2) (n : ℕ) :
    |a m N b n| ≤ (n:ℤ)^3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp [a_zero]
    by_cases h1 : n = 1
    · subst n
      simp [a_one]
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hk : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)
    have hlt : k < p*k := by nlinarith [hp.two_le]
    have hi := ih k hlt
    let _ : Fact p.Prime := ⟨hp⟩
    have hbig : (p:ℤ)^2 + p ≤ (p:ℤ)^3 := by
      have htwo : (2:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp.two_le
      nlinarith [mul_nonneg (sq_nonneg (p:ℤ)) (sub_nonneg.mpr htwo)]
    rw [Nat.cast_mul,mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hbig (by positivity : (0:ℤ) ≤ (k:ℤ)^3))
    rw [add_mul]
    by_cases hpN : p ∣ N
    · rw [a_bad hpN,abs_mul]
      exact le_add_of_le_of_nonneg (mul_le_mul (hb p hp hpN) hi (abs_nonneg _) (sq_nonneg _))
        (by positivity)
    rw [a_good hpN]
    apply le_trans (abs_sub _ _)
    apply add_le_add
    · rw [abs_mul]
      exact mul_le_mul (trace_bound _ _) hi (abs_nonneg _) (sq_nonneg _)
    split_ifs
    · rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ p)]
      have hk' := Nat.div_le_self k p
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (ih _ (hk'.trans_lt hlt)).trans (by gcongr)
    simp only [abs_zero]
    positivity

#print axioms a_one
#print axioms a_zero
#print axioms a_good
#print axioms a_bad
#print axioms a_keep
#print axioms trace_bound
#print axioms a_bound
end DotsCurve.Center.Receiver.CM.QSeries