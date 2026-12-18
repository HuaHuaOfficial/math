import ReceiverCMHeckeQ

/-! RR18e. The full Euler primitive with an undeleted bad-prime table
is a priori rational. Eject the whole bad support *before* reduction.
No field-valued specialization at an ordinary CM point is postulated. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace DotsCurve.Center.Receiver.CM.QSeries
open scoped Classical

def raw (m : ℚ) (N : ℕ) (b : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a m N b n:ℚ) / n

def drop (b : ℕ → ℤ) (p : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  if hp : p ≠ 0 then
    F - PowerSeries.C ((b p:ℚ)/p) * PowerSeries.expand p hp F
  else F

def cleared (m : ℚ) (N : ℕ) (b : ℕ → ℤ) :=
  N.primeFactors.toList.foldr (drop b) (raw m N b)

def free (ps : List ℕ) (n : ℕ) := ∀ p ∈ ps, ¬ p ∣ n

theorem free_mul {ps : List ℕ} {p n : ℕ} (hp : Nat.Prime p)
    (hx : ∀ r ∈ ps, Nat.Prime r) (h : p ∉ ps) :
    free ps (p*n) ↔ free ps n := by
  refine ⟨fun hc r hr hd => hc r hr (dvd_mul_of_dvd_right hd _), ?_⟩
  intro hc r hr hd
  have hrp := hx r hr
  have he := (hp.dvd_iff_eq hrp.ne_one).mp ((hrp.dvd_mul.mp hd).resolve_right (hc r hr))
  exact h (he.symm ▸ hr)

theorem clear_at (m : ℚ) (N : ℕ) (b : ℕ → ℤ) (ps : List ℕ)
    (hp : ∀ r ∈ ps, Nat.Prime r ∧ r ∣ N) (hu : ps.Nodup) (n : ℕ) :
    PowerSeries.coeff n (ps.foldr (drop b) (raw m N b)) =
      if free ps n then (a m N b n:ℚ) / n else 0 := by
  induction ps generalizing n with
  | nil => simp [free,raw]
  | cons p ps ih =>
    obtain ⟨hd,hdN⟩ := hp p List.mem_cons_self
    let _ : Fact p.Prime := ⟨hd⟩
    obtain ⟨hx,hu⟩ := List.nodup_cons.mp hu
    have hp' : ∀ r ∈ ps, Nat.Prime r ∧ r ∣ N :=
      fun r hr => hp r (List.mem_cons_of_mem _ hr)
    have hI := ih hp' hu
    rw [List.foldr_cons,drop,dite_eq_left hd.ne_zero,map_sub,PowerSeries.coeff_C_mul,
      PowerSeries.coeff_expand,hI]
    by_cases hn : p ∣ n
    · obtain ⟨k,rfl⟩ := hn
      have hn : ¬ free (p::ps) (p*k) := fun h => h p List.mem_cons_self (dvd_mul_right _ _)
      rw [ite_eq_right hn,ite_eq_left (dvd_mul_right p k),Nat.mul_div_cancel_left _ hd.pos,
        hI,free_mul hd (fun _ hr => (hp' _ hr).1) hx,a_bad hdN,Int.cast_mul,Nat.cast_mul]
      by_cases hs : free ps k
      · rw [ite_eq_left hs,ite_eq_left hs,div_mul_div_comm,sub_self]
      rw [ite_eq_right hs,ite_eq_right hs,mul_zero,sub_zero]
    have hs : free (p::ps) n ↔ free ps n := by simp [free,hn]
    simp [hn,hs]

theorem clear_two (m : ℚ) {N : ℕ} (hd : 2 ∣ N) (b : ℕ → ℤ) (n : ℕ) :
    PowerSeries.coeff (2*n) (drop b 2 (raw m N b)) = 0 := by
  change PowerSeries.coeff (2*n) ([2].foldr (drop b) (raw m N b)) = 0
  have h : ¬ free [2] (2*n) := fun hf => hf 2 List.mem_cons_self (dvd_mul_right _ _)
  rw [clear_at m N b [2] (by simpa using And.intro Nat.prime_two hd) (by simp),ite_eq_right h]

theorem free_iff {N n : ℕ} (hz : N ≠ 0) (hd : 2 ∣ N) :
    free N.primeFactors.toList n ↔ keep N n := by
  rw [keep_iff hz hd]
  constructor
  · exact fun hc => Nat.coprime_of_dvd fun p hp hpn hpN =>
      hc p (Finset.mem_toList.mpr (Nat.mem_primeFactors.mpr ⟨hp,hpN,hz⟩)) hpn
  intro hc p h hpn
  obtain ⟨hp,hdp,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_toList.mp h)
  exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpn hdp)

theorem clear_coeff (m : ℚ) {N : ℕ} (hz : N ≠ 0) (hd : 2 ∣ N)
    (b : ℕ → ℤ) (n : ℕ) : PowerSeries.coeff n (cleared m N b) =
      if keep N n then (euler m n:ℚ)/n else 0 := by
  have hp : ∀ r ∈ N.primeFactors.toList, Nat.Prime r ∧ r ∣ N := by
    intro r hr
    exact (Nat.mem_primeFactors_of_ne_zero hz).mp (Finset.mem_toList.mp hr)
  rw [cleared,clear_at _ _ _ _ hp (Finset.nodup_toList _)]
  by_cases h : keep N n
  · rw [ite_eq_left ((free_iff hz hd).mpr h),ite_eq_left h,a_keep m b hz hd h]
  rw [ite_eq_right (mt (free_iff hz hd).mp h),ite_eq_right h]

theorem lift_clear (m : ℚ) {N : ℕ} (hz : N ≠ 0) (hd : 2 ∣ N) (b : ℕ → ℤ) :
    PowerSeries.map (algebraMap ℚ ℚ_[2]) (cleared m N b) =
      PowerSeries.map (algebraMap ℤ_[2] ℚ_[2]) (primitive m N) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,clear_coeff _ hz hd,PowerSeries.coeff_map]
  by_cases h : keep N n
  · rw [ite_eq_left h,map_div₀,map_intCast,map_natCast,PadicInt.algebraMap_apply]
    exact (primitive_coeff m h).symm
  rw [ite_eq_right h,map_zero,primitive,PowerSeries.coeff_mk,dite_eq_right h,map_zero]

theorem same_primitive {m : ℚ} {N : ℕ} (hN : supports m N) (hz : N ≠ 0) :
    ∃ F : PowerSeries ℤ_[2],
    (∀ b : ℕ → ℤ, PowerSeries.map (algebraMap ℚ ℚ_[2]) (cleared m N b) =
      PowerSeries.map (algebraMap ℤ_[2] ℚ_[2]) F) ∧ PowerSeries.map PadicInt.toZMod F = deprived N :=
  ⟨primitive m N,lift_clear m hz (hN 2 Nat.prime_two (bad_even m)),compare hN hz⟩

#print axioms clear_at
#print axioms clear_two
#print axioms clear_coeff
#print axioms lift_clear
#print axioms same_primitive
end DotsCurve.Center.Receiver.CM.QSeries