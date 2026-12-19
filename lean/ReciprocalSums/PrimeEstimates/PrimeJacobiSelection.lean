import ReciprocalSums.PrimeEstimates.PrimeProbe
import ReciprocalSums.PrimeEstimates.PrimeFullCRT
import ReciprocalSums.PrimeEstimates.PrimeParityJacobi

open scoped NumberTheorySymbols

namespace ReciprocalSums.Diophantine.FiveTerm

def predictedJacobi (sgn : ℤ → ℤ) (z : ℤ) : ℤ :=
  (if z < 0 then sgn (-1) else 1) * ∏ r ∈ oddPrimeSupport z.natAbs, sgn r

/-- Realizes a finite collection of quadratic characters at one actual,
    fresh prime, provided their generator signs have been chosen consistently. -/
theorem select_prime_realizing_generator_signs (S : Finset ℤ)
    (hS : ∀ z ∈ S, z ≠ 0) (M : ℕ) (hM : 0 < M)
    (sgn : ℤ → ℤ) (hsgn : ∀ z, sgn z=1 ∨ sgn z= -1) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ M ∧
      ∀ z ∈ S, J(z | p)=predictedJacobi sgn z := by
  classical
  let P := S.biUnion (fun z => z.natAbs.primeFactors.erase 2)
  have hP (q : ℕ) (hq : q ∈ P) : q.Prime ∧ q ≠ 2 := by
    obtain ⟨z,_,hq⟩ := Finset.mem_biUnion.mp hq
    have h := Finset.mem_erase.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors h.2,h.1⟩
  obtain ⟨R,a,hR,hca,hao,hR8,hRP,hJneg,hJ₂,hJp⟩ :=
    crt_simultaneous_jacobi_generators P hP (sgn (-1)) (sgn 2)
      (hsgn (-1)) (hsgn 2) (fun p => sgn p) (fun p _ => hsgn p)
  let L : Finset ℤ := insert (-1) (insert 2 (P.image (fun q : ℕ => (q:ℤ))))
  have h2R : 2 ∣ R := (by decide : 2 ∣ 8).trans hR8
  have h4R : 4 ∣ R := (by decide : 4 ∣ 8).trans hR8
  have hper (w : ℤ) (hw : w ∈ L) : 4*w.natAbs ∣ R := by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simpa using h4R
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simpa using hR8
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
    have hq4 : Nat.Coprime q 4 := by
      apply (hP q hq).1.coprime_iff_not_dvd.mpr
      intro hd
      have ht : q ∣ 2 := (hP q hq).1.dvd_of_dvd_pow (show q ∣ 2^2 by exact hd)
      exact (hP q hq).2 ((Nat.prime_dvd_prime_iff_eq (hP q hq).1 Nat.prime_two).1 ht)
    simpa only [Int.natAbs_natCast] using hq4.symm.mul_dvd_of_dvd_of_dvd h4R (hRP q hq)
  obtain ⟨p,hp,hp₂,hpn,_,hJP⟩ :=
    prime_probe_from_residue R a (M*R) L hR (Nat.mul_pos hM (Nat.pos_of_ne_zero hR))
      hca hao h2R hper
  have hpM : ¬p ∣ M := fun hh => hpn (dvd_mul_of_dvd_left hh R)
  have hpR : ¬p ∣ R := fun hh => hpn (dvd_mul_of_dvd_right hh M)
  have gNeg : J(-1 | p) = sgn (-1) := (hJP (-1) (by simp [L])).trans hJneg
  have gTwo : J(2 | p) = sgn 2 := (hJP 2 (by simp [L])).trans hJ₂
  have gP (q : ℕ) (hq : q ∈ P) : J(q | p) = sgn q := by
    have hL : (q:ℤ) ∈ L :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q,hq,rfl⟩))
    exact (hJP q hL).trans (hJp q hq)
  refine ⟨p,hp,hp₂,hpM,?_⟩
  intro z hz
  have haux (q : ℕ) (hq : q ∈ z.natAbs.primeFactors) (hn : q≠2) : q ∈ P :=
    Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_erase.mpr ⟨hn,hq⟩⟩
  have hcop (q : ℕ) (hq : q ∈ z.natAbs.primeFactors) : q.Coprime p := by
    have hd : q ∣ R := by
      by_cases hq₂ : q=2
      · simpa [hq₂] using h2R
      · exact hRP q (haux q hq hq₂)
    exact (hp.coprime_iff_not_dvd.mpr (fun hh => hpR (hh.trans hd))).symm
  rw [jacobi_int_odd_support z p (hS z hz) hcop]
  unfold predictedJacobi
  rw [gNeg]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hq' : q ∈ z.natAbs.primeFactors := (Finset.mem_filter.mp hq).1
  by_cases hq₂ : q=2
  · simpa [hq₂] using gTwo
  · exact gP q (haux q hq' hq₂)

end ReciprocalSums.Diophantine.FiveTerm
