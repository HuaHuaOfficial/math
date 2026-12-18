import ReceiverCMParity
import DotsPrimeCount

/-! RR18c. At each retained prime use CP218's actual finite point
count of the given Legendre model. Match the residual *depleted*
primitive q-series, never the undeleted L-series. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace DotsCurve.Center.Receiver.CM.QSeries
open TateImage WeierstrassCurve AstraSelmer AstraQuadraticOrder NumberField
open scoped Classical

/-- Convenient support, not an assertion that these are minimal
conductor exponents. Additional level primes are allowed. -/
def bad (m : ℚ) := 2 * m.den * m.num.natAbs * (m.num - m.den).natAbs

def supports (m : ℚ) (N : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ bad m → p ∣ N

theorem bad_pos {m : ℚ} (hm : m ≠ 0) (hl : m ≠ 1) : 0 < bad m := by
  have h1 : m.num ≠ 0 := Rat.num_ne_zero.mpr hm
  have h2 : m.num - (m.den:ℤ) ≠ 0 := by
    intro h
    apply hl
    rw [← m.num_div_den,sub_eq_zero.mp h,Int.cast_natCast,div_self]
    exact_mod_cast m.den_ne_zero
  have h3 := m.den_pos
  have h4 := Int.natAbs_pos.mpr h1
  have h5 := Int.natAbs_pos.mpr h2
  unfold bad
  positivity

theorem bad_even (m : ℚ) : 2 ∣ bad m :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) _

theorem smooth_reduction {m : ℚ} {p : ℕ} [hp : Fact p.Prime] (h : ¬ p ∣ bad m) :
    (E (muBar m p)).Δ ≠ 0 := by
  simp only [bad,hp.out.dvd_mul,not_or] at h
  obtain ⟨⟨⟨h2,hd⟩,ha⟩,hb⟩ := h
  have ui (z : ℤ) (hz : ¬ p ∣ z.natAbs) : (z:ZMod p) ≠ 0 := by
    intro he
    exact hz (Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp he))
  have un : (m.den:ZMod p) ≠ 0 := mt (CharP.cast_eq_zero_iff (ZMod p) p m.den).mp hd
  have h2' : (2:ZMod p) ≠ 0 := by
    have ha := CharP.cast_eq_zero_iff (ZMod p) p 2
    rw [Nat.cast_ofNat] at ha
    exact mt ha.mp h2
  have hn : (1:ZMod p)-muBar m p ≠ 0 := by
    intro hz
    apply ui _ hb
    rw [Int.cast_sub,Int.cast_natCast,sub_eq_zero]
    exact (div_eq_iff un).mp (sub_eq_zero.mp hz).symm |>.trans (one_mul _)
  rw [DotsCurve.discriminant,show (16:ZMod p)=2^4 by ring]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2')
    (pow_ne_zero _ (div_ne_zero (ui _ ha) un))) (pow_ne_zero _ hn)

/-- This is the actual a_p, not a formal Satake assignment. -/
theorem trace_even {m : ℚ} {p : ℕ} [hp : Fact p.Prime]
    (hd : (E (muBar m p)).Δ ≠ 0) (ho : Odd p) : (pointTrace m p : ZMod 2)=0 := by
  have hs : (E (muBar m p)).Nonsingular 0 0 :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp (equation.mpr (by ring))
  let P : Points (muBar m p) := .some 0 0 hs
  have hP : addOrderOf P = 2 := by
    apply addOrderOf_eq_prime
    · rw [two_smul]
      exact Affine.Point.add_self_of_Y_eq (by rw [neg_y,neg_zero])
    exact Affine.Point.some_ne_zero hs
  have he : (2:ℕ) ∣ p + 1 := by
    obtain ⟨k,rfl⟩ := ho
    exact ⟨k+1,by ring⟩
  have hc := (order_divides (m:=m) (n:=1) (Q:=P)
    (by rw [pow_one,hP]) (by rw [pow_one]; exact he)).2
  rw [pow_one] at hc
  exact ZMod.intCast_eq_zero_iff_even.mpr (even_iff_two_dvd.mpr hc)

def aprime (m : ℚ) (p : ℕ) : ℤ := if hp : p.Prime then @pointTrace m p ⟨hp⟩ else 0

def localCoeff (m : ℚ) (p : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => aprime m p
  | n+2 => aprime m p * localCoeff m p (n+1) - (p:ℤ) * localCoeff m p n

theorem local_reduction {m : ℚ} {p : ℕ} (hp : p.Prime) (ho : Odd p) (hb : ¬p ∣ bad m) :
    ∀ k : ℕ, (localCoeff m p k:ZMod 2) = (k:ZMod 2)+1
  | 0 => by simp [localCoeff]
  | 1 => by
    let _ : Fact p.Prime := ⟨hp⟩
    rw [localCoeff,aprime,dite_eq_left hp,trace_even (smooth_reduction hb) ho,Nat.cast_one]
    decide
  | n+2 => by
    let _ : Fact p.Prime := ⟨hp⟩
    have ha : (aprime m p:ZMod 2) = 0 := by
      rw [aprime,dite_eq_left hp]
      exact trace_even (smooth_reduction hb) ho
    rw [localCoeff,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_natCast,ha,zero_mul,
      ZMod.natCast_eq_one_iff_odd.mpr ho,one_mul,zero_sub,ZMod.neg_eq_self_mod_two,
      local_reduction hp ho hb n,Nat.cast_add,Nat.cast_ofNat,show (2:ZMod 2)=0 by decide,
      add_zero]

def euler (m : ℚ) (n : ℕ) : ℤ :=
  ∏ p ∈ n.primeFactors, localCoeff m p (n.factorization p)

def keep (N n : ℕ) := Odd n ∧ ∀ p ∈ (tame N).toList, ¬p ∣ n

theorem keep_iff {N n : ℕ} (hz : N ≠ 0) (hd : 2 ∣ N) : keep N n ↔ n.Coprime N := by
  constructor
  · rintro ⟨ho,h⟩
    refine Nat.coprime_of_dvd ?_
    intro p hp hpn hpN
    have hn : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpn)
    exact h p (Finset.mem_toList.mpr
      (Finset.mem_erase.mpr ⟨hn,Nat.mem_primeFactors.mpr ⟨hp,hpN,hz⟩⟩)) hpn
  intro h
  have aux (p : ℕ) (hp : p.Prime) (hpN : p ∣ N) : ¬ p ∣ n := fun hpn =>
    hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hpn hpN)
  exact ⟨Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp (aux 2 Nat.prime_two hd)),
    fun p h => aux p (Nat.mem_primeFactors.mp (Finset.mem_erase.mp
      (Finset.mem_toList.mp h)).2).1 (Nat.mem_primeFactors.mp
        (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2).2.1⟩

theorem euler_mod {m : ℚ} {N n : ℕ} (hN : supports m N) (hz : N ≠ 0) (hk : keep N n) :
    (euler m n:ZMod 2) = (ArithmeticFunction.sigma 1 n : ZMod 2) := by
  have hn : n ≠ 0 := by intro h; have := hk.1; simp [h] at this
  rw [euler,Int.cast_prod,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,Nat.cast_prod]
  refine Finset.prod_congr rfl ?_
  intro p h
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  have ho : Odd p := by
    obtain ⟨t,ht⟩ := hd
    have hall := hk.1
    rw [ht,Nat.odd_mul] at hall
    exact hall.1
  have hb : ¬p ∣ bad m := by
    intro h
    have h2 : p ≠ 2 := by intro he;rw [he] at ho;exact (by decide : ¬ Odd (2:ℕ)) ho
    exact hk.2 p (Finset.mem_toList.mpr
      (Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hN p hp h,hz⟩⟩)) hd
  rw [local_reduction hp ho hb]
  simp [Nat.cast_sum,ZMod.natCast_eq_one_iff_odd.mpr ho]

def oddUnit (n : ℕ) (ho : Odd n) : ℤ_[2]ˣ :=
  (show IsUnit (n:ℤ_[2]) from by
    apply Dyadic.odd_unit
    obtain ⟨t,rfl⟩ := ho
    exact ⟨t,by push_cast;ring⟩).unit

def primitive (m : ℚ) (N : ℕ) : PowerSeries ℤ_[2] :=
  PowerSeries.mk fun n => if h : keep N n then (euler m n:ℤ_[2]) * ↑(oddUnit n h.1)⁻¹ else 0

theorem primitive_mul {N n : ℕ} (m : ℚ) (hk : keep N n) :
    PowerSeries.coeff n (primitive m N) * n = euler m n := by
  rw [primitive,PowerSeries.coeff_mk,dite_eq_left hk,mul_assoc]
  exact (congrArg ((euler m n:ℤ_[2]) * ·) (oddUnit n hk.1).inv_mul).trans (mul_one _)

theorem primitive_coeff {N n : ℕ} (m : ℚ) (hk : keep N n) :
    ((PowerSeries.coeff n (primitive m N):ℤ_[2]):ℚ_[2]) = (euler m n:ℚ_[2]) / n := by
  have hn : n ≠ 0 := by intro h; have := hk.1; simp [h] at this
  apply (eq_div_iff (by exact_mod_cast hn : (n:ℚ_[2]) ≠ 0)).mpr
  exact congrArg (fun y : ℤ_[2] => (y:ℚ_[2])) (primitive_mul m hk)

theorem compare {m : ℚ} {N : ℕ} (hN : supports m N) (hz : N ≠ 0) :
    PowerSeries.map PadicInt.toZMod (primitive m N) = deprived N := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,level]
  by_cases hk : keep N n
  · have hx := congrArg (PadicInt.toZMod (p:=2)) (primitive_mul m hk)
    rw [map_mul,map_natCast,ZMod.natCast_eq_one_iff_odd.mpr hk.1,mul_one,map_intCast,
      euler_mod hN hz hk,odd_sigma _ hk.1] at hx
    have he : survives (tame N).toList n ↔ IsSquare n :=
      ⟨fun h => h.2.1,fun h => ⟨hk.1,h,hk.2⟩⟩
    rw [hx,he]
    <;> split_ifs <;> rfl
  have he : ¬ survives (tame N).toList n := fun h => hk ⟨h.1,h.2.2⟩
  rw [primitive,PowerSeries.coeff_mk,dite_eq_right hk,map_zero,ite_eq_right he]

theorem sample {K : ℕ} {ε m : ℚ} (s : Sample K ε m) :
    0 < bad m ∧ 2 ∣ bad m ∧
    PowerSeries.map PadicInt.toZMod (primitive m (bad m)) = deprived (bad m) := by
  have h := bad_pos s.gates.1.ne' s.gates.2.1.ne
  exact ⟨h,bad_even _,compare (fun _ _ hp => hp) h.ne'⟩

/-- The very same level N and Sample, not an auxiliary multiple.
No assertion about the minimal conductor or modularity is made. -/
theorem with_table {K N q : ℕ} [Fact q.Prime] {ε m : ℚ} (s : Sample K ε m)
    (hN : supports m N) (hz : 0 < N) (T : ℕ) (h₂ : q ≠ 2) (hn : q.Coprime N) :
    PowerSeries.map PadicInt.toZMod (primitive m N) = deprived N ∧
    ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ)
      (c : CompanionData (T+q+4*N) m p χ),
      letI := cut_number_field c.2.2.2.2.1
      Nonempty (WithEis (cutField χ) p N q) :=
  ⟨compare hN hz.ne',sample_eis s T hz (hN 2 Nat.prime_two (bad_even m)) h₂ hn⟩

#print axioms with_table
#print axioms smooth_reduction
#print axioms trace_even
#print axioms local_reduction
#print axioms keep_iff
#print axioms primitive_coeff
#print axioms compare
#print axioms sample

end DotsCurve.Center.Receiver.CM.QSeries