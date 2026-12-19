import ReciprocalSums.PrimeSelection.CrossPSharp
import ReciprocalSums.CMForms.CMShadow

/-! Every odd place of good reduction of the original curve has
an even trace, including the primes at which the displayed cubic
itself was not integral. The exact parity statement uses the actual
minimal-model trace, and all and only the depleted coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Series
open WeierstrassCurve ReciprocalSums.EulerFactors.EC
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (tame)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries
  (deprived level keep survives odd_sigma free free_iff)
open scoped Classical
variable {α β:ℚ} {p N n:ℕ}

theorem trace_even (ha:α≠0) (hb:β≠0) (hab:α≠β) [Fact p.Prime] (hp:p≠2)
    (ho:Odd p) (hg:(pairAt (E α β) p).2≠0) :
    (pointTrace (E α β) p:ZMod 2)=0 := by
  obtain ⟨x,y,hd,he⟩:=split_model ha hb hab hp hg
  have hs : (E x y).Nonsingular 0 0 :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp (equation.mpr (by ring))
  let P : Points x y := .some 0 0 hs
  have hP : addOrderOf P = 2 := by
    apply addOrderOf_eq_prime
    · rw [two_smul]
      exact Affine.Point.add_self_of_Y_eq (by rw [neg_y,neg_zero])
    exact Affine.Point.some_ne_zero hs
  have hc : 2 ∣ Nat.card (Points x y) := hP ▸ addOrderOf_dvd_natCard P
  have hc' : (Nat.card (Points x y):ZMod 2)=0 := by
    obtain ⟨k,hk⟩:=hc
    rw [hk,Nat.cast_mul,Nat.cast_ofNat,show (2:ZMod 2)=0 by decide,zero_mul]
  rw [pointTrace,he,redPair,if_pos hd,Nat.card_zmod]
  change (((p:ℤ)+1-(Nat.card (Points x y):ℤ):ℤ):ZMod 2)=0
  rw [Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one,Int.cast_natCast,hc',
    ZMod.natCast_eq_one_iff_odd.mpr ho]
  decide

theorem local_even {m:WeierstrassCurve ℚ} (hp:p.Prime) (ho:Odd p)
    (he:(aprime m p:ZMod 2)=0) :
    ∀k:ℕ,(localCoeff m p k:ZMod 2)=(k:ZMod 2)+1
  | 0 => by simp [localCoeff]
  | 1 => by rw [localCoeff,he,Nat.cast_one];decide
  | n+2 => by
    rw [localCoeff,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_natCast,he,zero_mul,
      ZMod.natCast_eq_one_iff_odd.mpr ho,one_mul,zero_sub,ZMod.neg_eq_self_mod_two,
      local_even hp ho he n,Nat.cast_add,Nat.cast_ofNat,show (2:ZMod 2)=0 by decide,
      add_zero]

theorem euler_even (ha:α≠0) (hb:β≠0) (hab:α≠β)
    (hN:Supports (E α β) N) (hz:N≠0) (hk:keep N n) :
    (euler (E α β) n:ZMod 2)=(ArithmeticFunction.sigma 1 n:ZMod 2) := by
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
  have h2 : p ≠ 2 := by intro he;rw [he] at ho;exact (by decide : ¬ Odd (2:ℕ)) ho
  have hn : ¬p∣N := by
    intro h
    exact hk.2 p (Finset.mem_toList.mpr
      (Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,h,hz⟩⟩)) hd
  let _ : Fact p.Prime := ⟨hp⟩
  have ht : (aprime (E α β) p:ZMod 2)=0 := by
    rw [aprime,dite_eq_left hp]
    exact trace_even ha hb hab h2 ho (mt (hN.2 p h2).mp hn)
  rw [local_even hp ho ht]
  simp [Nat.cast_sum,ZMod.natCast_eq_one_iff_odd.mpr ho]

theorem deprived_at (ha:α≠0) (hb:β≠0) (hab:α≠β)
    (hN:Supports (E α β) N) (hz:N≠0) (n:ℕ) :
    PowerSeries.coeff n (deprived N)=(a (E α β) N 0 n:ZMod 2) := by
  rw [level]
  by_cases hk:keep N n
  · have he : survives (tame N).toList n ↔ IsSquare n :=
      ⟨fun h=>h.2.1,fun h=>⟨hk.1,h,hk.2⟩⟩
    rw [he,a_keep _ _ hz hN.1 hk,euler_even ha hb hab hN hz hk,odd_sigma _ hk.1]
    <;> split_ifs <;> rfl
  have he : ¬ survives (tame N).toList n := fun h => hk ⟨h.1,h.2.2⟩
  rw [ite_eq_right he]
  have hfree:=mt (free_iff hz hN.1 (n:=n)).mp hk
  unfold free at hfree
  push Not at hfree
  obtain ⟨p,hp,hpn⟩:=hfree
  obtain ⟨hpr,hpN,_⟩:=Nat.mem_primeFactors.mp (Finset.mem_toList.mp hp)
  let _ : Fact p.Prime := ⟨hpr⟩
  obtain ⟨j,rfl⟩:=hpn
  rw [a_bad hpN]
  simp

end ReciprocalSums.CrossPrime.Triad.Series
end
