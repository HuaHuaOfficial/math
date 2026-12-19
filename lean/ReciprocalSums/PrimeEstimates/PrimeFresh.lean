import ReciprocalSums.PrimeEstimates.PrimeProbeAssignments
import ReciprocalSums.PrimeEstimates.PrimeGoodRoot
import ReciprocalSums.PrimeEstimates.PrimeCone
import ReciprocalSums.PrimeEstimates.PrimeSupport

open scoped NumberTheorySymbols

namespace ReciprocalSums.Diophantine.FiveTerm

lemma rational_nonsquare_of_natural (n : ℕ) (h : ¬IsSquare n) :
    ¬IsSquare (n:ℚ) := by
  rintro ⟨r,hr⟩
  have hr₂ : r^2 = ((n:ℤ):ℚ) := by simpa [pow_two] using hr.symm
  have hnum := int_of_rat_sq r n hr₂
  have hi : (n:ℤ) = r.num*r.num := by
    exact_mod_cast (show (n:ℚ) = (r.num:ℚ)*(r.num:ℚ) by rw [hnum]; exact hr)
  exact h ⟨r.num.natAbs,by simpa [Int.natAbs_mul] using congrArg Int.natAbs hi⟩

lemma prime_not_mem_signed_of_not_dvd (z : ℤ) (hz : z≠0) {p : ℕ}
    (hp : p.Prime) (h : ¬p ∣ z.natAbs) :
    (p:ℤ) ∉ signedPrimeSupport z := by
  rw [prime_mem_signed_support z hz p hp, Nat.factorization_eq_zero_of_not_dvd h]
  decide

/-- The actual one-step probe for the uniform G5 descent. The branch with
    nonsquare K uses opposite quadratic signs on the two roots; that
    certificate cannot occur for square K, where the companion certificate
    recovers a square on a root. Both choose one true prime by Dirichlet. -/
theorem fresh_probe_for_uniform_reduction (K B d pΔ : ℕ)
    (hK : 32≤K) (h4 : 4∣K) (hB : B.factorization 2 = 1) (hd : Odd d)
    (hpΔ : pΔ.Prime) (hpOdd : Odd ((uniformDelta K).factorization pΔ))
    (hpK : ¬pΔ∣K) (hpd : ¬pΔ∣d) :
    ∀ u : ℤ, u≠0 → u.natAbs ∣ d → ¬IsSquare (u:ℚ) →
      ∀ M : ℕ, 0<M → ∃ q : ℕ, q.Prime ∧ q≠2 ∧ ¬q∣M ∧ J(u | q)= -1 ∧
        ¬q∣K*(K-1)*uniformDelta K ∧ hasGoodProbeRoot K B q := by
  classical
  intro u hu hud huN M hM
  let D := uniformDelta K
  have hposD : 0 < D := by
    change 0 < (K-9)*(K-25)
    exact Nat.mul_pos (by omega) (by omega)
  have hDz : (D:ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hposD
  have hKz : (K:ℤ) ≠ 0 := by exact_mod_cast (show K≠0 by omega)
  have hBpos : 0 < B := by
    by_contra! hb
    have : B=0 := by omega
    simp [this] at hB
  have huD : (pΔ:ℤ) ∉ signedPrimeSupport u :=
    prime_not_mem_signed_of_not_dvd u hu hpΔ (fun hh => hpd (hh.trans hud))
  have hDin : (pΔ:ℤ) ∈ signedPrimeSupport (D:ℤ) := by
    apply (prime_mem_signed_support (D:ℤ) hDz pΔ hpΔ).2
    simpa [D] using hpOdd
  let L := M*(K*(K-1)*D*B)
  have hL : 0<L := Nat.mul_pos hM
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hposD) hBpos)
  have avoid (q : ℕ) (h : ¬q∣L) :
      (¬q∣M) ∧ (¬q∣K*(K-1)*D) ∧ (¬q∣K) ∧ (¬q∣ B) := by
    have hbase : ¬q∣K*(K-1)*D :=
      fun hq => h (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hq B) M)
    exact ⟨fun hq => h (dvd_mul_of_dvd_left hq _),hbase,
      fun hq => hbase (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq _) _),
      fun hq => h (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hq _) M)⟩
  by_cases hSq : IsSquare K
  · obtain ⟨n,hn⟩ := hSq
    have hn2 : n^2=K := by simpa [pow_two] using hn.symm
    have hn₆ : 6≤n := by
      by_contra! hnlow
      have hnle : n*n ≤ 5*5 := Nat.mul_le_mul (by omega) (by omega)
      have hnK : n*n=K := by simpa [pow_two] using hn2
      omega
    have hkmod : K%2=0 := Nat.mod_eq_zero_of_dvd ((by decide : 2∣4).trans h4)
    have hnmod : n%2=0 := by
      have hm : (n*n)%2=0 := by rw [←pow_two,hn2,hkmod]
      rw [Nat.mul_mod] at hm
      by_contra hne
      have ho:n%2=1 := by omega
      rw [ho] at hm
      norm_num at hm
    let H := companionHeight n
    have hnN : 16 < (n+1)^2 := by
      rw [pow_two]
      exact (show 16 < 7*7 by decide).trans_le (Nat.mul_le_mul (by omega) (by omega))
    have hH : 0 < H := Nat.sub_pos_of_lt hnN
    have hn1 : (n+1)%2=1 := by omega
    have hn1sq : ((n+1)^2)%2=1 := by rw [pow_two,Nat.mul_mod,hn1]
    have hHodd : Odd H := Nat.odd_iff.mpr (by
      have heq : H + 16 = (n+1)^2 := Nat.sub_add_cancel hnN.le
      omega)
    have hH2 : H.factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have ht:=Nat.odd_iff.mp hHodd
      omega
    let C : ℤ := -(B:ℤ)*(H:ℤ)
    have hC : C≠0 := by
      change -(B:ℤ)*(H:ℤ) ≠ 0
      exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast ne_of_gt hBpos))
        (by exact_mod_cast ne_of_gt hH)
    have hCabs : C.natAbs=B*H := by simp [C,Int.natAbs_mul]
    have hC2 : (2:ℤ) ∈ signedPrimeSupport C := by
      apply (prime_mem_signed_support C hC 2 Nat.prime_two).2
      rw [hCabs,Nat.factorization_mul (ne_of_gt hBpos) (ne_of_gt hH),
        Finsupp.add_apply,hB,hH2]
      decide
    have hu₂ : (2:ℤ)∉signedPrimeSupport u := by
      apply prime_not_mem_signed_of_not_dvd u hu Nat.prime_two
      intro hh
      have ht := Nat.mod_eq_zero_of_dvd (hh.trans hud)
      have hm := Nat.odd_iff.mp hd
      omega
    have hD₂ : (2:ℤ)∉signedPrimeSupport (D:ℤ) := by
      apply prime_not_mem_signed_of_not_dvd (D:ℤ) hDz Nat.prime_two
      have hmod : D%2=1 := by
        dsimp [D,uniformDelta]
        rw [Nat.mul_mod]
        have h1 : (K-9)%2=1 := by omega
        have h2 : (K-25)%2=1 := by omega
        rw [h1,h2]
      intro hh
      have ht := Nat.mod_eq_zero_of_dvd hh
      omega
    obtain ⟨q,hq,hq₂,hqLH,hqu,hqD,hqC⟩ :=
      choose_jacobi_minus_plus_plus u D C (L*H) (Nat.mul_pos hL hH)
        hu hDz hC huN pΔ 2 huD hDin hu₂ hD₂ hC2
    have hqL : ¬q∣L := fun h => hqLH (dvd_mul_of_dvd_left h H)
    have hqH : ¬q∣H := fun h => hqLH (dvd_mul_of_dvd_right h L)
    let : Fact q.Prime := ⟨hq⟩
    exact ⟨q,hq,hq₂,(avoid q hqL).1,hqu,(avoid q hqL).2.1,
      good_root_of_square_companion K B n q hK hn₆ hn2 hq₂ hqH hqD hqC⟩
  · have hKout : (pΔ:ℤ)∉signedPrimeSupport (K:ℤ) := by
      apply prime_not_mem_signed_of_not_dvd (K:ℤ) hKz hpΔ
      simpa using hpK
    obtain ⟨q,hq,hq₂,hqL,hqu,hqK,hqD⟩ :=
      choose_jacobi_minus_minus_plus u K D L hL hu hKz hDz huN
        (rational_nonsquare_of_natural K hSq) pΔ huD hKout hDin
    let : Fact q.Prime := ⟨hq⟩
    exact ⟨q,hq,hq₂,(avoid q hqL).1,hqu,(avoid q hqL).2.1,
      good_root_of_nonsquare_symbol K B q hK hq₂ (avoid q hqL).2.2.2
        (avoid q hqL).2.2.1 hqD hqK⟩

/-- The precise B₀ used in the uniform selection. -/
def monoB (K : ℕ) : ℕ := 2 * (K / 2 ^ K.factorization 2)

theorem monoB_two_valuation (K : ℕ) (hK : K≠0) : (monoB K).factorization 2 = 1 := by
  let q := 2 ^ K.factorization 2
  have hd : q ∣ K :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hK).2 (le_refl _)
  have hx : K/q≠0 := by
    intro hh
    have he := Nat.div_mul_cancel hd
    rw [hh,zero_mul] at he
    exact hK he.symm
  change (2*(K/q)).factorization 2 = 1
  rw [Nat.factorization_mul (by decide) hx, Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_div hd, Finsupp.tsub_apply]
  have hq : q.factorization 2 = K.factorization 2 := Nat.factorization_pow_self Nat.prime_two
  rw [hq,Nat.sub_self,add_zero]

/-- A discriminant coordinate and the full Fresh supply for any allowed old modulus. -/
theorem probes_for_every_uniform_K (K : ℕ) (hK : 32≤K) (h4 : 4∣K) :
    ∃ pΔ : ℕ, pΔ.Prime ∧ 7 ≤ pΔ ∧ Odd ((uniformDelta K).factorization pΔ) ∧
      ¬pΔ ∣ K*(K-1) ∧
      ∀ d : ℕ, Odd d → (¬pΔ∣d) →
        ∀ u : ℤ, u≠0 → u.natAbs ∣ d → ¬IsSquare (u:ℚ) →
        ∀ M : ℕ, 0<M → ∃ q : ℕ, q.Prime ∧ q≠2 ∧ ¬q∣M ∧ J(u | q)= -1 ∧
          ¬q∣K*(K-1)*uniformDelta K ∧ hasGoodProbeRoot K (monoB K) q := by
  obtain ⟨pΔ,hpΔ,hp7,hpodd,hpbad⟩ := discriminant_specific_probe K hK h4
  refine ⟨pΔ,hpΔ,hp7,hpodd,hpbad,?_⟩
  intro d hd hpd
  exact fresh_probe_for_uniform_reduction K (monoB K) d pΔ hK h4
    (monoB_two_valuation K (by omega)) hd hpΔ hpodd
    (fun h => hpbad (dvd_mul_of_dvd_left h (K-1))) hpd

end ReciprocalSums.Diophantine.FiveTerm
