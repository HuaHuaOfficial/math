import DotsG5EconomicalC
import DotsCMSeries

/-! Every coefficient is computed on the actual rational Weierstrass
curve. No Legendre identification and no choice of a global integral
scaling occur in the coefficients. The current level is only required
to distinguish the two degrees of the local polynomial at odd primes. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Series
open WeierstrassCurve DotsCPEuler.EC
open DotsCurve.Center.Receiver.CM.QSeries (keep keep_iff Allow)
open scoped Classical

def pairAt (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : ℤ × ℤ :=
  localPair ℤ_[p] (W.baseChange ℚ_[p])

def pointTrace (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : ℤ :=
  (pairAt W p).1

def Supports (W : WeierstrassCurve ℚ) (N : ℕ) : Prop :=
  2∣N ∧ ∀ p : ℕ, ∀ [Fact p.Prime], p ≠ 2 → ((pairAt W p).2 = 0 ↔ p ∣ N)

theorem pair_zmod (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] :
    pairAt W p = redPair ((model ℤ_[p] (W.baseChange ℚ_[p])).map PadicInt.toZMod) := by
  rw [pairAt,localPair, ← redPair_equiv _ PadicInt.residueField, WeierstrassCurve.map_map,
    ← PadicInt.toZMod_eq_residueField_comp_residue]

theorem pair_cases (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] :
    (pairAt W p).2 = p ∨ ((pairAt W p).2 = 0 ∧ |(pairAt W p).1| ≤ 1) := by
  rw [pair_zmod,redPair]
  split_ifs <;> simp [Nat.card_zmod]

private theorem count_bound (p : ℕ) [hf : Fact p.Prime] (M : WeierstrassCurve (ZMod p)) :
    |(p:ℤ)+1-Nat.card M.toAffine.Point| ≤ (p:ℤ)^2 := by
  let f : M.toAffine.Point → Option (ZMod p × ZMod p)
    | .zero => none
    | .some x y _ => some (x,y)
  have hi : Function.Injective f := by
    intro P Q
    cases P <;> cases Q <;> simp [f]
  letI := Finite.of_injective f hi
  letI := Fintype.ofFinite M.toAffine.Point
  have hcard : Nat.card M.toAffine.Point ≤ p*p+1 := by
    rw [Nat.card_eq_fintype_card]
    have h := Fintype.card_le_of_injective f hi
    rwa [Fintype.card_option,Fintype.card_prod,ZMod.card] at h
  have hlo : (0:ℤ) < Nat.card M.toAffine.Point := by
    exact_mod_cast (Nat.card_pos (α:=M.toAffine.Point))
  have hpp : (2:ℤ) ≤ p := by exact_mod_cast hf.out.two_le
  have huv : (Nat.card M.toAffine.Point:ℤ) ≤ (p:ℤ)*p+1 := by exact_mod_cast hcard
  rw [abs_le]
  constructor <;> nlinarith

theorem trace_bound (m : WeierstrassCurve ℚ) (p : ℕ) [hf : Fact p.Prime] :
    |pointTrace m p| ≤ (p:ℤ)^2 := by
  have h : (1:ℤ) ≤ (p:ℤ)^2 := by
    have hpp : (2:ℤ) ≤ p := by exact_mod_cast hf.out.two_le
    nlinarith
  rw [pointTrace,pair_zmod,redPair]
  split
  · rw [Nat.card_zmod]
    exact count_bound _ _
  · split
    · split <;> simpa using h
    · simp

def aprime (m : WeierstrassCurve ℚ) (p : ℕ) : ℤ := if hp : p.Prime then @pointTrace m p ⟨hp⟩ else 0

def localCoeff (m : WeierstrassCurve ℚ) (p : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => aprime m p
  | n+2 => aprime m p * localCoeff m p (n+1) - (p:ℤ) * localCoeff m p n

def euler (m : WeierstrassCurve ℚ) (n : ℕ) : ℤ :=
  ∏ p ∈ n.primeFactors, localCoeff m p (n.factorization p)

def factor (m : WeierstrassCurve ℚ) (N : ℕ) (b : ℕ → ℤ) (p k : ℕ) : ℤ :=
  if p ∣ N then b p ^ k else localCoeff m p k

def a (m : WeierstrassCurve ℚ) (N : ℕ) (b : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, factor m N b p (n.factorization p)

theorem a_one (m : WeierstrassCurve ℚ) (N : ℕ) (b : ℕ → ℤ) : a m N b 1 = 1 := by simp [a]

theorem a_zero (m : WeierstrassCurve ℚ) (N : ℕ) (b : ℕ → ℤ) : a m N b 0 = 0 := by simp [a]

private def other (m : WeierstrassCurve ℚ) (N : ℕ) (b : ℕ → ℤ) (p n : ℕ) : ℤ :=
  ∏ r ∈ n.primeFactors.erase p, factor m N b r (n.factorization r)

variable {m : WeierstrassCurve ℚ} {N p : ℕ} {b : ℕ → ℤ}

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

theorem a_keep (m : WeierstrassCurve ℚ) (b : ℕ → ℤ) {n : ℕ}
    (hz : N ≠ 0) (hd : 2 ∣ N) (hk : keep N n) : a m N b n = euler m n := by
  have hn : n ≠ 0 := by intro h; have := hk.1; simp [h] at this
  rw [a,ite_eq_right hn,euler]
  refine Finset.prod_congr rfl ?_
  intro p h
  obtain ⟨hp,hdv,_⟩ := Nat.mem_primeFactors.mp h
  have hc := (keep_iff hz hd).mp hk
  have hx : ¬p ∣ N := fun hx => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hdv hx)
  rw [factor,ite_eq_right hx]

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


def recorded (m : WeierstrassCurve ℚ) (p : ℕ) : ℤ := if p = 2 then 0 else aprime m p

theorem allow_recorded (m : WeierstrassCurve ℚ) (N : ℕ) : Allow N (recorded m) := by
  intro p hp _
  letI : Fact p.Prime := ⟨hp⟩
  rw [recorded]
  split
  · simp
  · rw [aprime,dite_eq_left hp]
    exact trace_bound _ _

theorem Supports.bound {W : WeierstrassCurve ℚ} (h : Supports W N) (hp : p∣N)
    [hf : Fact p.Prime] : |recorded W p| ≤ 1 := by
  rw [recorded]
  split
  · simp
  next hn =>
    rw [aprime,dite_eq_left hf.out]
    have hg := (h.2 p hn).mpr hp
    rcases pair_cases W p with hx|hx
    · exact False.elim ((Nat.cast_ne_zero.mpr hf.out.ne_zero : (p:ℤ)≠0) (hx.symm.trans hg))
    · exact hx.2

#print axioms pair_zmod
#print axioms Supports.bound
#print axioms allow_recorded
end DotsLift.CrossPrime.Triad.Series
