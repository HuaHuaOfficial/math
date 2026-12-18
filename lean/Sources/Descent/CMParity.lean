import ReceiverCMIntegral
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! RR18b. Exact residual q-series at 2 and at every odd bad prime.
No inverse of an even integer is used. A support statement on formal
series, not a specialization theorem on the ordinary locus. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.QSeries
open Tate ArithmeticFunction
open scoped Classical

abbrev residue := PowerSeries.map (algebraMap ℤ (ZMod 2))

theorem reduced : residue inverseJ = residue (sums 3) + residue (sums 5)^2 := by
  have h2 : (2:PowerSeries (ZMod 2)) = 0 := by
    simpa only [map_ofNat,_root_.map_zero] using
      congrArg (PowerSeries.C (R:=ZMod 2)) (by decide : (2:ZMod 2) = 0)
  have h4 : residue four = 1 := by
    rw [four,map_add,map_one,map_mul,map_ofNat]
    linear_combination 120 * residue (sums 3)*h2
  have h := congrArg residue integral
  rw [map_mul,map_pow,h4,one_pow,mul_one] at h
  rw [h,delta]
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
  linear_combination (7*residue quotient24 + 50*residue (sums 3)^2 +
    4000*residue (sums 3)^3 - 74*residue (sums 5)^2)*h2

theorem sum_coeff (k : ℕ) (hk : ∀ x : ZMod 2, x ^ k = x) (n : ℕ) :
    PowerSeries.coeff n (residue (sums k)) = (sigma 1 n:ZMod 2) := by
  rw [residue,PowerSeries.coeff_map,sums,PowerSeries.coeff_mk,
    map_natCast,sigma_apply,sigma_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro d _
  rw [pow_one,hk]

theorem sigma_twice (n : ℕ) :
    (sigma 1 (2*n):ZMod 2) = (sigma 1 n:ZMod 2) := by
  simp only [sigma_apply,pow_one,Nat.cast_sum]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro d hd
    obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right hd _,mul_ne_zero (by decide) hn⟩
  intro d hd h
  obtain ⟨h1,h2⟩ := Nat.mem_divisors.mp hd
  apply ZMod.natCast_eq_zero_iff_even.mpr
  rw [even_iff_two_dvd]
  by_contra hn
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hn).symm
  exact h (Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_left h1,fun hz => h2 (by rw [hz,mul_zero])⟩)

/-- In characteristic 2 the entire even branch cancels, including q^0. -/
theorem at_two (n : ℕ) : PowerSeries.coeff n (residue inverseJ) =
    if Odd n then (sigma 1 n : ZMod 2) else 0 := by
  have h3 (x : ZMod 2) : x ^ 3 = x := by
    rw [show (3:ℕ) = 2+1 by rfl,pow_succ,ZMod.pow_card,←sq,ZMod.pow_card]
  have h5 (x : ZMod 2) : x ^ 5 = x := by
    rw [show (5:ℕ) = 3+2 by rfl,pow_add,h3,ZMod.pow_card,←sq,ZMod.pow_card]
  rw [reduced,map_add,sum_coeff _ h3,
    ← PowerSeries.map_frobenius_expand 2 (by decide),PowerSeries.coeff_map,
    PowerSeries.coeff_expand,frobenius_def,ZMod.pow_card]
  by_cases h : Odd n
  · have hd : ¬ 2 ∣ n := by simpa [← even_iff_two_dvd] using h
    rw [ite_eq_left h,ite_eq_right hd,add_zero]
  have hd : 2 ∣ n := by simpa [← even_iff_two_dvd] using h
  rw [ite_eq_right h,ite_eq_left hd,sum_coeff _ h5,← sigma_twice (n/2),Nat.mul_div_cancel' hd]
  exact ZModModule.add_self _

theorem odd_sigma (n : ℕ) (hn : Odd n) :
    (sigma 1 n:ZMod 2) = if IsSquare n then 1 else 0 := by
  have hz : n ≠ 0 := by intro h; simp [h] at hn
  have hx : (sigma 1 n:ZMod 2) =
      ∏ p ∈ n.primeFactors, ((n.factorization p:ZMod 2)+1) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hz,Nat.cast_prod]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have ho : Odd p := by
      obtain ⟨q,hq⟩ := (Nat.mem_primeFactors.mp hp).2.1
      rw [hq,Nat.odd_mul] at hn
      exact hn.1
    simp [Nat.cast_sum,ZMod.natCast_eq_one_iff_odd.mpr ho]
  rw [hx]
  by_cases hs : IsSquare n
  · rw [ite_eq_left hs]
    refine Finset.prod_eq_one ?_
    intro p hp
    rw [ZMod.natCast_eq_zero_iff_even.mpr
      (Nat.isSquare_iff_even_factorization.mp hs p (Nat.mem_primeFactors.mp hp).1),zero_add]
  rw [ite_eq_right hs]
  have nh : ¬ ∀ p : ℕ, p.Prime → Even (n.factorization p) := by
    exact mt Nat.isSquare_iff_even_factorization.mpr hs
  push Not at nh
  obtain ⟨p,hp,he⟩ := nh
  have hd : p ∣ n := by
    by_contra h
    simp [Nat.factorization_eq_zero_of_not_dvd h] at he
  refine Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,hd,hz⟩) ?_
  rw [ZMod.natCast_eq_one_iff_odd.mpr (by simpa using he)]
  decide

/-- P_r(V_r) for the same (r+1)/r and 1/r as in the CM disk.
At even indices of the *prime list*, we do not form these quotients. -/
def eject (r : ℕ) (f : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  if h : Odd r then
    have h0 : r ≠ 0 := by intro hr; simp [hr] at h
    f - PowerSeries.C (eisA (ZMod 2) r) * PowerSeries.expand r h0 f +
      PowerSeries.C (eisB (ZMod 2) r) * PowerSeries.expand (r^2) (pow_ne_zero 2 h0) f
  else f

theorem eject_at {r : ℕ} (hr : r.Prime) (ho : Odd r) (f : PowerSeries (ZMod 2)) :
    eject r f = f + PowerSeries.expand (r^2) (pow_ne_zero 2 hr.ne_zero) f := by
  have ha : eisA (ZMod 2) r = 0 := by
    rw [eisA,ZMod.natCast_eq_one_iff_odd.mpr ho,div_one]
    decide
  have hb : eisB (ZMod 2) r = 1 := by
    rw [eisB,ZMod.natCast_eq_one_iff_odd.mpr ho,div_one]
  simp only [eject,dite_eq_left ho,ha,hb,_root_.map_zero,map_one,zero_mul,sub_zero,one_mul]

def survives (rs : List ℕ) (n : ℕ) :=
  Odd n ∧ IsSquare n ∧ ∀ p ∈ rs, ¬ p ∣ n

theorem square_in {r n : ℕ} (hr : r.Prime) (hs : IsSquare n) (hd : r ∣ n) : r^2 ∣ n := by
  obtain ⟨a,rfl⟩ := hs
  rw [←sq]
  exact pow_dvd_pow_of_dvd ((hr.dvd_mul.mp hd).elim id id) 2

theorem sq_drop {r n : ℕ} (hr : r.Prime) : IsSquare (r^2*n) ↔ IsSquare n := by
  constructor
  · rintro ⟨y,hy⟩
    have h : r ∣ y*y := hy ▸ dvd_mul_of_dvd_left (dvd_pow_self r (by decide : 2≠0)) n
    obtain ⟨b,rfl⟩ := (hr.dvd_mul.mp h).elim id id
    refine ⟨b,mul_left_cancel₀ (pow_ne_zero 2 hr.ne_zero) ?_⟩
    rw [hy]
    ring
  rintro ⟨y,rfl⟩
  exact ⟨r*y,by ring⟩

theorem shift {r : ℕ} (hr : r.Prime) (ho : Odd r) {rs : List ℕ}
    (hp : ∀ p ∈ rs, Nat.Prime p) (hn : r ∉ rs) (n : ℕ) :
    survives rs (r^2*n) ↔ survives rs n := by
  rw [survives,survives,Nat.odd_mul,sq_drop hr]
  have h2 : Odd (r^2) := by simpa [sq,Nat.odd_mul] using ho
  rw [and_iff_right h2]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · exact fun h p hpr hd => h p hpr (dvd_mul_of_dvd_right hd _)
  intro h p hpr hd
  have hq := hp p hpr
  have he := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hd).resolve_right (h _ hpr))
  exact hn ((hr.eq_one_or_self_of_dvd _ he).resolve_left hq.ne_one ▸ hpr)

theorem deleted (rs : List ℕ) (hp : ∀ p ∈ rs, Nat.Prime p ∧ Odd p)
    (hu : rs.Nodup) (n : ℕ) :
    PowerSeries.coeff n (rs.foldr eject (residue inverseJ)) =
      if survives rs n then 1 else 0 := by
  induction rs generalizing n with
  | nil =>
    rw [List.foldr_nil,at_two]
    by_cases h : Odd n
    · simp [h,odd_sigma _ h,survives]
    simp [h,survives]
  | cons r rs ih =>
    obtain ⟨hr,ho⟩ := hp r List.mem_cons_self
    obtain ⟨hn,hu⟩ := List.nodup_cons.mp hu
    have hp' : ∀ p ∈ rs, Nat.Prime p ∧ Odd p := fun p h => hp p (List.mem_cons_of_mem r h)
    have hI := ih hp' hu
    rw [List.foldr_cons,eject_at hr ho,map_add,PowerSeries.coeff_expand,hI]
    by_cases hd : r^2 ∣ n
    · obtain ⟨t,rfl⟩ := hd
      have hd : r ∣ r^2*t := dvd_mul_of_dvd_left (dvd_pow_self r (by decide : 2≠0)) _
      have h : ¬ survives (r :: rs) (r^2*t) := fun h => h.2.2 r List.mem_cons_self hd
      rw [ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (pow_pos hr.pos 2),
        hI,shift hr ho (fun p h => (hp' p h).1) hn,ite_eq_right h]
      exact ZModModule.add_self _
    have he : survives (r :: rs) n ↔ survives rs n := by
      constructor
      · exact fun h => ⟨h.1,h.2.1,fun p hp => h.2.2 p (List.mem_cons_of_mem _ hp)⟩
      exact fun h => ⟨h.1,h.2.1,List.forall_mem_cons.mpr
        ⟨fun he => hd (square_in hr h.2.1 he),h.2.2⟩⟩
    simp [hd,he]

def deprived (N : ℕ) := (tame N).toList.foldr eject (residue inverseJ)

theorem level (N n : ℕ) : PowerSeries.coeff n (deprived N) =
    if survives (tame N).toList n then 1 else 0 := by
  exact deleted _ (fun _ h =>
    ⟨(Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2).1,
      tame_odd (Finset.mem_toList.mp h)⟩) (Finset.nodup_toList _) n

#print axioms reduced
#print axioms at_two
#print axioms odd_sigma
#print axioms deleted
#print axioms level

end DotsCurve.Center.Receiver.CM.QSeries