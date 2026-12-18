import Conjectures.Erdos.ProgressionsPort.G0047
import Conjectures.Erdos.ProgressionsPort.G0095
import Conjectures.Erdos.ProgressionsPort.G0096

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Lattices.PrimeCoordinateCells
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def periodPrimeCoordinates {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (M : ℕ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => prime i ∣ M)

@[simp] theorem mem_periodPrimeCoordinates {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (M : ℕ) (i : ι) :
    i ∈ periodPrimeCoordinates prime M ↔ prime i ∣ M := by
  classical
  simp [periodPrimeCoordinates]

theorem periodPrimeCoordinates_card_pow_le {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    {M : ℕ} (hM : 0 < M) : 2 ^ (periodPrimeCoordinates prime M).card ≤ M := by
  classical
  let A := periodPrimeCoordinates prime M
  have hsub : A.image prime ⊆ M.primeFactors := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime i, (mem_periodPrimeCoordinates prime M i).mp hi, hM.ne'⟩
  have hcard : A.card ≤ M.primeFactors.card := by
    rw [← Finset.card_image_of_injective A hinj]
    exact Finset.card_le_card hsub
  calc
    2 ^ A.card ≤ 2 ^ M.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hcard
    _ = ∏ _p ∈ M.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ M.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ M := Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M)

theorem periodPrimeCoordinates_card_log_le {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    {M : ℕ} (hM : 0 < M) :
    (periodPrimeCoordinates prime M).card * Real.log 2 ≤ Real.log M := by
  have hpow : (2 : ℝ) ^ (periodPrimeCoordinates prime M).card ≤ M := by
    exact_mod_cast periodPrimeCoordinates_card_pow_le prime hprime hinj hM
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hpow

theorem periodPrimeCoordinates_card_le {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    {M : ℕ} (hM : 0 < M) {B : ℝ} (hMB : (M : ℝ) ≤ Real.exp B) :
    ((periodPrimeCoordinates prime M).card : ℝ) ≤ 2 * B := by
  have h := (periodPrimeCoordinates_card_log_le prime hprime hinj hM).trans
    ((Real.log_le_iff_le_exp (by exact_mod_cast hM)).mpr hMB)
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have ht := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at ht ⊢
    linarith
  have hc : (0 : ℝ) ≤ (periodPrimeCoordinates prime M).card := Nat.cast_nonneg _
  nlinarith

theorem periodPrimeCoordinates_pending_coprime {ι : Type*} [Fintype ι]
    (prime power : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (M : ℕ) (J : Finset ι)
    (hJ : Disjoint J (periodPrimeCoordinates prime M)) :
    Nat.Coprime (∏ i ∈ J, prime i ^ power i) M := by
  classical
  apply Nat.coprime_prod_left_iff.mpr
  intro i hi
  apply Nat.Coprime.pow_left
  apply (hprime i).coprime_iff_not_dvd.mpr
  intro hd
  exact Finset.disjoint_left.mp hJ hi ((mem_periodPrimeCoordinates prime M i).mpr hd)

theorem periodPrimeCoordinates_pending_mul_coprime {ι : Type*} [Fintype ι]
    (prime power : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (M d : ℕ) (J : Finset ι)
    (hJ : Disjoint J (periodPrimeCoordinates prime M))
    (hd : Nat.Coprime (∏ i ∈ J, prime i ^ power i) d) :
    Nat.Coprime (∏ i ∈ J, prime i ^ power i) (M * d) :=
  (periodPrimeCoordinates_pending_coprime prime power hprime M J hJ).mul_right hd

theorem disjoint_prime_power_products_coprime {ι : Type*} [Fintype ι]
    (prime power : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    (A B : Finset ι) (hAB : Disjoint A B) :
    Nat.Coprime (∏ i ∈ A, prime i ^ power i) (∏ j ∈ B, prime j ^ power j) := by
  classical
  apply Nat.coprime_prod_left_iff.mpr
  intro i hi
  apply Nat.coprime_prod_right_iff.mpr
  intro j hj
  apply Nat.Coprime.pow
  apply (Nat.coprime_primes (hprime i) (hprime j)).mpr
  intro heq
  have hij := hinj heq
  exact Finset.disjoint_left.mp hAB hi (hij.symm ▸ hj)

theorem periodPrimeCoordinates_unfixed_coprime {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prime power : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    (M : ℕ) (K J : Finset ι)
    (hJ : Disjoint J (K ∪ periodPrimeCoordinates prime M)) :
    Nat.Coprime (∏ i ∈ J, prime i ^ power i) ((∏ i ∈ K, prime i ^ power i) * M) := by
  have hJK : Disjoint J K := hJ.mono_right Finset.subset_union_left
  have hJM : Disjoint J (periodPrimeCoordinates prime M) := hJ.mono_right Finset.subset_union_right
  exact (disjoint_prime_power_products_coprime prime power hprime hinj J K hJK).mul_right
    (periodPrimeCoordinates_pending_coprime prime power hprime M J hJM)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem selectedPrimePowers_pairwise_coprime {ι : Type*}
    (prime power : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime) :
    Pairwise (fun i j => (prime i ^ power i).Coprime (prime j ^ power j)) := by
  intro i j hij
  apply Nat.Coprime.pow
  apply (Nat.coprime_primes (hprime i) (hprime j)).mpr
  intro heq
  exact hij (hinj heq)

theorem modEq_selected_prod_iff {ι : Type*} [DecidableEq ι]
    (q : ι → ℕ) (hcop : Pairwise (fun i j => (q i).Coprime (q j)))
    (I : Finset ι) (a b : ℤ) :
    a ≡ b [ZMOD ((∏ i ∈ I, q i : ℕ) : ℤ)] ↔ ∀ i ∈ I, a ≡ b [ZMOD (q i : ℤ)] := by
  induction I using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | @insert i I hi ih =>
    have hc : (q i).Coprime (∏ j ∈ I, q j) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      apply hcop
      intro heq
      subst j
      exact hi hj
    have hci : Int.natAbs (q i : ℤ) |>.Coprime (Int.natAbs ((∏ j ∈ I, q j : ℕ) : ℤ)) := by
      simpa only [Int.natAbs_natCast] using hc
    rw [Finset.prod_insert hi, Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul hci, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem periodPrimeCoordinates_modulus_dvd_product {ι : Type*} [Fintype ι]
    (prime power : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (m : ℕ)
    (hm : m ∣ ∏ i, prime i ^ power i) :
    m ∣ ∏ i ∈ periodPrimeCoordinates prime m, prime i ^ power i := by
  let I := periodPrimeCoordinates prime m
  have hc := (periodPrimeCoordinates_pending_coprime prime power hprime m Iᶜ
    (Finset.disjoint_left.mpr (fun _ hi hI => (Finset.mem_compl.mp hi) hI))).symm
  apply hc.dvd_of_dvd_mul_right
  rw [Finset.prod_mul_prod_compl]
  exact hm

theorem periodPrimeCoordinates_card_le_of_le_pow {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    {m b : ℕ} (hm : 0 < m) (hmb : m ≤ 2 ^ b) :
    (periodPrimeCoordinates prime m).card ≤ b := by
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((periodPrimeCoordinates_card_pow_le prime hprime hinj hm).trans hmb)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem initialResiduePrimeMask_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prime power : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    (M : ℕ) (hM : 0 < M) (p : ℝ) (hp : 0 ≤ p) (hMp : (M : ℝ) ≤ Real.exp p)
    (hqp : ∀ i, ((prime i ^ power i : ℕ) : ℝ) ≤ Real.exp p)
    (mandatory : Finset ι) (hmandatory : (mandatory.card : ℝ) ≤ p) :
    let K := mandatory ∪ periodPrimeCoordinates prime M
    (K.card : ℝ) ≤ 3 * p ∧
      ((M.lcm (∏ i ∈ K, prime i ^ power i) : ℕ) : ℝ) ≤ Real.exp (p + 3 * p ^ 2) := by
  dsimp only
  let K := mandatory ∪ periodPrimeCoordinates prime M
  have hperiod := periodPrimeCoordinates_card_le prime hprime hinj hM hMp
  have hcardNat := Finset.card_union_le mandatory (periodPrimeCoordinates prime M)
  have hcard : (K.card : ℝ) ≤ 3 * p := by
    have hcardReal : (K.card : ℝ) ≤ mandatory.card + (periodPrimeCoordinates prime M).card := by
      exact_mod_cast hcardNat
    linarith
  refine ⟨hcard, ?_⟩
  have hprod : ((∏ i ∈ K, prime i ^ power i : ℕ) : ℝ) ≤ Real.exp (3 * p ^ 2) := by
    rw [Nat.cast_prod]
    calc
      (∏ i ∈ K, ((prime i ^ power i : ℕ) : ℝ)) ≤ ∏ _i ∈ K, Real.exp p :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hqp i)
      _ = Real.exp ((K.card : ℝ) * p) := by rw [Finset.prod_const, Real.exp_nat_mul]
      _ ≤ Real.exp (3 * p ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right hcard hp]
  have hprodpos : 0 < ∏ i ∈ K, prime i ^ power i :=
    Finset.prod_pos (fun i _ => pow_pos (hprime i).pos _)
  have hlcm : ((M.lcm (∏ i ∈ K, prime i ^ power i) : ℕ) : ℝ) ≤
      (M : ℝ) * ((∏ i ∈ K, prime i ^ power i : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hM hprodpos) (Nat.lcm_dvd_mul M _)
  calc
    _ ≤ (M : ℝ) * ((∏ i ∈ K, prime i ^ power i : ℕ) : ℝ) := hlcm
    _ ≤ Real.exp p * Real.exp (3 * p ^ 2) := mul_le_mul hMp hprod (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (p + 3 * p ^ 2) := (Real.exp_add _ _).symm

theorem initialResidueCombined_coprime {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prime power : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    (M : ℕ) (K : Finset ι) (hcovered : periodPrimeCoordinates prime M ⊆ K)
    (j : ι) (hj : j ∉ K) :
    (M.lcm (∏ i ∈ K, prime i ^ power i)).Coprime (prime j ^ power j) := by
  have hM : M.Coprime (prime j ^ power j) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply (hprime j).coprime_iff_not_dvd.mpr
    intro hd
    exact hj (hcovered ((mem_periodPrimeCoordinates prime M j).mpr hd))
  have hK : (∏ i ∈ K, prime i ^ power i).Coprime (prime j ^ power j) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro i hi
    apply selectedPrimePowers_pairwise_coprime prime power hprime hinj
    intro heq
    exact hj (heq ▸ hi)
  exact Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul M _) (Nat.coprime_mul_iff_left.mpr ⟨hM, hK⟩)

end Erdos3

end

section

namespace Erdos3

noncomputable def affineComparisonPrimeThreshold (ξ P : ℝ) : ℝ :=
  (P + 2) ^ (4 + CyclicCrootSisask.spectralIterations ξ 18)

noncomputable def affineComparisonContraction (ξ P : ℝ) : ℝ :=
  (affineComparisonPrimeThreshold ξ P)⁻¹

theorem affineComparisonContraction_bounds {ξ P : ℝ} (hξ : 0 < ξ) (hP : 0 ≤ P) :
    0 < affineComparisonContraction ξ P ∧ affineComparisonContraction ξ P ≤ 1 / 2 ∧
    affineComparisonContraction ξ P * (8 * (1 + 2) * (P + 2)) ^ 2 * (16 * (P + 2)) ^ 2 ≤ ξ / 16 := by
  have ht : 2 ≤ P + 2 := by linarith
  have hthreshold : 2 ≤ affineComparisonPrimeThreshold ξ P := by
    unfold affineComparisonPrimeThreshold
    calc
      2 ≤ P + 2 := ht
      _ = (P + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hp : 0 < affineComparisonPrimeThreshold ξ P := by linarith
  refine ⟨inv_pos.mpr hp, ?_, ?_⟩
  · simpa only [affineComparisonContraction, one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hthreshold
  · have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hc : (147456 : ℝ) ≤ Real.exp 18 := by
      calc
        147456 ≤ (2 : ℝ) ^ 18 := by norm_num
        _ ≤ (Real.exp 1) ^ 18 := pow_le_pow_left₀ (by norm_num) htwo 18
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    exact low_level_after_power_cutoff (d := 4) hξ ht (by norm_num) hc
      (by ring_nf; exact le_rfl) le_rfl le_rfl

end Erdos3

end

section

namespace Erdos3

open scoped Classical

noncomputable def affineMandatoryPrimes {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (ξ P : ℝ) : Finset ι :=
  Finset.univ.filter (fun i => (prime i : ℝ) ≤ affineComparisonPrimeThreshold ξ P)

theorem mem_affineMandatoryPrimes {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (ξ P : ℝ) (i : ι) :
    i ∈ affineMandatoryPrimes prime ξ P ↔ (prime i : ℝ) ≤ affineComparisonPrimeThreshold ξ P := by
  simp only [affineMandatoryPrimes, Finset.mem_filter, Finset.mem_univ, true_and]

theorem affineMandatoryPrimes_outside_inverse {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) {ξ P : ℝ} (hP : 0 ≤ P) (K : Finset ι)
    (hK : affineMandatoryPrimes prime ξ P ⊆ K) (i : ι) (hi : i ∉ K) :
    (prime i : ℝ)⁻¹ ≤ affineComparisonContraction ξ P := by
  have ht : 0 < affineComparisonPrimeThreshold ξ P := by unfold affineComparisonPrimeThreshold; positivity
  have hp : affineComparisonPrimeThreshold ξ P ≤ (prime i : ℝ) := by
    apply le_of_lt
    apply lt_of_not_ge
    intro h
    exact hi (hK ((mem_affineMandatoryPrimes prime ξ P i).mpr h))
  simpa only [affineComparisonContraction, one_div] using one_div_le_one_div_of_le ht hp

theorem affineMandatoryPrimes_card_le {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (hinj : Function.Injective prime) (ξ P : ℝ) (hP : 0 ≤ P) :
    ((affineMandatoryPrimes prime ξ P).card : ℝ) ≤ affineComparisonPrimeThreshold ξ P + 2 := by
  let n := ⌈affineComparisonPrimeThreshold ξ P⌉₊
  have hsub : (affineMandatoryPrimes prime ξ P).image prime ⊆ Finset.range (n + 1) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have hle : (prime i : ℝ) ≤ (n : ℝ) :=
      ((mem_affineMandatoryPrimes prime ξ P i).mp hi).trans (Nat.le_ceil _)
    have hn : prime i ≤ n := by exact_mod_cast hle
    exact Finset.mem_range.mpr (by omega)
  have hc : (affineMandatoryPrimes prime ξ P).card ≤ n + 1 := by
    calc
      _ = ((affineMandatoryPrimes prime ξ P).image prime).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.range (n + 1)).card := Finset.card_le_card hsub
      _ = _ := Finset.card_range _
  have ht : 0 ≤ affineComparisonPrimeThreshold ξ P := by unfold affineComparisonPrimeThreshold; positivity
  have hn := Nat.ceil_lt_add_one ht
  have hc' : ((affineMandatoryPrimes prime ξ P).card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hc
  change (n : ℝ) < affineComparisonPrimeThreshold ξ P + 1 at hn
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped Classical

noncomputable def affineInitialPrimeMask {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (ξ P : ℝ) (sourceM siteM : ℕ) : Finset ι :=
  (affineMandatoryPrimes prime ξ P ∪ periodPrimeCoordinates prime sourceM) ∪
    periodPrimeCoordinates prime siteM

theorem affineInitialPrimeMask_contains {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (ξ P : ℝ) (sourceM siteM : ℕ) :
    affineMandatoryPrimes prime ξ P ⊆ affineInitialPrimeMask prime ξ P sourceM siteM ∧
    periodPrimeCoordinates prime sourceM ⊆ affineInitialPrimeMask prime ξ P sourceM siteM ∧
    periodPrimeCoordinates prime siteM ⊆ affineInitialPrimeMask prime ξ P sourceM siteM := by
  exact ⟨Finset.subset_union_left.trans Finset.subset_union_left,
    Finset.subset_union_right.trans Finset.subset_union_left, Finset.subset_union_right⟩

theorem affineInitialPrimeMask_card_le {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    {ξ P sourceLog siteLog : ℝ} {sourceM siteM : ℕ}
    (hP : 0 ≤ P) (hsourceM : 0 < sourceM) (hsiteM : 0 < siteM)
    (hsource : (sourceM : ℝ) ≤ Real.exp sourceLog) (hsite : (siteM : ℝ) ≤ Real.exp siteLog) :
    ((affineInitialPrimeMask prime ξ P sourceM siteM).card : ℝ) ≤
      affineComparisonPrimeThreshold ξ P + 2 + 2 * sourceLog + 2 * siteLog := by
  have hmandatory := affineMandatoryPrimes_card_le prime hinj ξ P hP
  have hs := periodPrimeCoordinates_card_le prime hprime hinj hsourceM hsource
  have ht := periodPrimeCoordinates_card_le prime hprime hinj hsiteM hsite
  have hcard : (affineInitialPrimeMask prime ξ P sourceM siteM).card ≤
      (affineMandatoryPrimes prime ξ P).card + (periodPrimeCoordinates prime sourceM).card +
        (periodPrimeCoordinates prime siteM).card := by
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hcard' : ((affineInitialPrimeMask prime ξ P sourceM siteM).card : ℝ) ≤
      ((affineMandatoryPrimes prime ξ P).card : ℝ) + ((periodPrimeCoordinates prime sourceM).card : ℝ) +
        ((periodPrimeCoordinates prime siteM).card : ℝ) := by exact_mod_cast hcard
  linarith

theorem affineInitialPrimeMask_outside_coprime {ι : Type*} [Fintype ι]
    (prime power : ι → ℕ) (hprime : ∀ i, (prime i).Prime)
    {ξ P : ℝ} {sourceM siteM : ℕ} (K : Finset ι)
    (hK : affineInitialPrimeMask prime ξ P sourceM siteM ⊆ K)
    (i : ι) (hi : i ∉ K) :
    sourceM.Coprime (prime i ^ power i) ∧ siteM.Coprime (prime i ^ power i) := by
  have hcontains := affineInitialPrimeMask_contains prime ξ P sourceM siteM
  have hcop (M : ℕ) (hM : periodPrimeCoordinates prime M ⊆ K) : M.Coprime (prime i ^ power i) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply (hprime i).coprime_iff_not_dvd.mpr
    intro hd
    exact hi (hM ((mem_periodPrimeCoordinates prime M i).mpr hd))
  exact ⟨hcop sourceM (hcontains.2.1.trans hK), hcop siteM (hcontains.2.2.trans hK)⟩

end Erdos3

end

section

namespace Erdos3

open scoped Classical

noncomputable def affineSamplerPrimeMask {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (ξ P : ℝ) (sourceM siteM D : ℕ) : Finset ι :=
  affineInitialPrimeMask prime ξ P sourceM siteM ∪ periodPrimeCoordinates prime D

theorem affineSamplerPrimeMask_contains {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (ξ P : ℝ) (sourceM siteM D : ℕ) :
    affineInitialPrimeMask prime ξ P sourceM siteM ⊆
      affineSamplerPrimeMask prime ξ P sourceM siteM D ∧
    periodPrimeCoordinates prime D ⊆ affineSamplerPrimeMask prime ξ P sourceM siteM D :=
  ⟨Finset.subset_union_left, Finset.subset_union_right⟩

theorem affineSamplerPrimeMask_card_le {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    {ξ P sourceLog siteLog parameterLog : ℝ} {sourceM siteM D : ℕ}
    (hP : 0 ≤ P) (hsourceM : 0 < sourceM) (hsiteM : 0 < siteM) (hD : 0 < D)
    (hsource : (sourceM : ℝ) ≤ Real.exp sourceLog) (hsite : (siteM : ℝ) ≤ Real.exp siteLog)
    (hparameter : (D : ℝ) ≤ Real.exp parameterLog) :
    ((affineSamplerPrimeMask prime ξ P sourceM siteM D).card : ℝ) ≤
      affineComparisonPrimeThreshold ξ P + 2 + 2 * sourceLog + 2 * siteLog + 2 * parameterLog := by
  have hbase := affineInitialPrimeMask_card_le (ξ := ξ) prime hprime hinj hP hsourceM hsiteM hsource hsite
  have hp := periodPrimeCoordinates_card_le prime hprime hinj hD hparameter
  have hcard : ((affineSamplerPrimeMask prime ξ P sourceM siteM D).card : ℝ) ≤
      ((affineInitialPrimeMask prime ξ P sourceM siteM).card : ℝ) +
        ((periodPrimeCoordinates prime D).card : ℝ) := by
    exact_mod_cast Finset.card_union_le (affineInitialPrimeMask prime ξ P sourceM siteM) (periodPrimeCoordinates prime D)
  linarith

theorem affineSamplerPrimeMask_outside {ι : Type*} [Fintype ι]
    (prime power : ι → ℕ) (hprime : ∀ i, (prime i).Prime)
    {ξ P : ℝ} {sourceM siteM D : ℕ} (hP : 0 ≤ P) (K : Finset ι)
    (hK : affineSamplerPrimeMask prime ξ P sourceM siteM D ⊆ K)
    (i : ι) (hi : i ∉ K) :
    sourceM.Coprime (prime i ^ power i) ∧ siteM.Coprime (prime i ^ power i) ∧
    D.Coprime (prime i ^ power i) ∧ (prime i : ℝ)⁻¹ ≤ affineComparisonContraction ξ P := by
  have hcontains := affineSamplerPrimeMask_contains prime ξ P sourceM siteM D
  have hbase := affineInitialPrimeMask_outside_coprime prime power hprime K (hcontains.1.trans hK) i hi
  have hD : D.Coprime (prime i ^ power i) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply (hprime i).coprime_iff_not_dvd.mpr
    intro hd
    exact hi (hK (hcontains.2 ((mem_periodPrimeCoordinates prime D i).mpr hd)))
  have hmandatory := (affineInitialPrimeMask_contains prime ξ P sourceM siteM).1.trans (hcontains.1.trans hK)
  exact ⟨hbase.1, hbase.2, hD, affineMandatoryPrimes_outside_inverse prime hP K hmandatory i hi⟩

end Erdos3

end

section

namespace Erdos3

noncomputable def affineReferencePower (epsilon : ℝ) : ℕ :=
  4 + CyclicCrootSisask.spectralIterations (epsilon / (2 + epsilon)) 18

noncomputable def affineReferenceInput (epsilon U : ℝ) : ℝ :=
  (affinePrimitiveLogBudget U + 2) ^ affineReferencePower epsilon +
    affinePrimitiveLogBudget U + 3 * U + 10

theorem affineReferenceInput_bounds (epsilon : ℝ) {U : ℝ} (hU : 0 ≤ U) :
    2 ≤ affineReferenceInput epsilon U ∧ U ≤ affineReferenceInput epsilon U ∧
      affinePrimitiveLogBudget U ≤ affineReferenceInput epsilon U := by
  have hpow : 0 ≤ (affinePrimitiveLogBudget U + 2) ^ affineReferencePower epsilon :=
    pow_nonneg (by unfold affinePrimitiveLogBudget; positivity) _
  unfold affineReferenceInput affinePrimitiveLogBudget at *
  constructor
  · linarith
  constructor <;> linarith

theorem affineReferenceInput_le_envelope (epsilon : ℝ) {U : ℝ} (hU : 0 ≤ U) :
    affineReferenceInput epsilon U ≤ (20 * (U + 3)) ^ (affineReferencePower epsilon + 1) := by
  let B := 20 * (U + 3)
  have hB : 2 ≤ B := by dsimp only [B]; linarith
  have hk : 1 ≤ affineReferencePower epsilon := by unfold affineReferencePower; omega
  have hp := pow_le_pow_left₀ (by unfold affinePrimitiveLogBudget; positivity :
      0 ≤ affinePrimitiveLogBudget U + 2)
    (by dsimp only [B]; unfold affinePrimitiveLogBudget; linarith : affinePrimitiveLogBudget U + 2 ≤ B)
    (affineReferencePower epsilon)
  have hBpow : B ≤ B ^ affineReferencePower epsilon := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ B) hk
  have htail : affinePrimitiveLogBudget U + 3 * U + 10 ≤ B := by
    dsimp only [B]; unfold affinePrimitiveLogBudget; linarith
  have hn : 0 ≤ B ^ affineReferencePower epsilon := pow_nonneg (by linarith) _
  change _ ≤ B ^ (affineReferencePower epsilon + 1)
  rw [pow_succ]
  unfold affineReferenceInput
  nlinarith

theorem affineReferenceInput_mask_and_depth {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    (D : ℕ) (hD : 0 < D) {epsilon L T C U : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hU : 0 ≤ U)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hLU : L ≤ U) (hTU : T ≤ U) (hCU : C ≤ U)
    (hepsInv : epsilon⁻¹ ≤ Real.exp U) (hDU : (D : ℝ) ≤ Real.exp U) :
    ((affineSamplerPrimeMask prime (epsilon / (2 + epsilon))
      (affineComparisonScale epsilon L T C) 1 1 D).card : ℝ) ≤ affineReferenceInput epsilon U ∧
    ((affineRemovalDepth T + affineComparisonTail epsilon L T : ℕ) : ℝ) ≤ affineReferenceInput epsilon U ∧
    T + 4 ≤ affineReferenceInput epsilon U := by
  have hprim := affineComparisonPrimitive_bounds hepsilon hepsilon1 hU hL hT hC hLU hTU hCU hepsInv
  have hs := (affineComparisonScale_bounds (ε := epsilon) hL hT hC).1
  have hm := affineSamplerPrimeMask_card_le (ξ := epsilon / (2 + epsilon)) prime hprime hinj hs
    (by norm_num : 0 < (1 : ℕ)) (by norm_num : 0 < (1 : ℕ)) hD
    (by simp : ((1 : ℕ) : ℝ) ≤ Real.exp 0) (by simp : ((1 : ℕ) : ℝ) ≤ Real.exp 0) hDU
  have hthreshold : affineComparisonPrimeThreshold (epsilon / (2 + epsilon))
      (affineComparisonScale epsilon L T C) ≤
      (affinePrimitiveLogBudget U + 2) ^ affineReferencePower epsilon := by
    exact pow_le_pow_left₀ (by linarith) (by linarith [hprim.2.1]) _
  have hbudget := affineReferenceInput_bounds epsilon hU
  refine ⟨?_, hprim.1.trans hbudget.2.2, ?_⟩
  · unfold affineReferenceInput
    norm_num at hm
    linarith [affinePrimitiveLogBudget_nonneg hU]
  · have hpow : 0 ≤ (affinePrimitiveLogBudget U + 2) ^ affineReferencePower epsilon :=
      pow_nonneg (by unfold affinePrimitiveLogBudget; positivity) _
    unfold affineReferenceInput affinePrimitiveLogBudget at *
    linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def primeCoordinateCell {ι σ : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (q : ι → ℕ) (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    Finset (σ → ℤ) := by
  classical
  exact (translatedIntegerBox lo N).filter (fun z => ∀ i ∈ I, (fun j => (z j : ZMod (q i))) = x i)

@[simp] theorem mem_primeCoordinateCell {ι σ : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (q : ι → ℕ) (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) (z : σ → ℤ) :
    z ∈ primeCoordinateCell lo N q I x ↔
      z ∈ translatedIntegerBox lo N ∧ ∀ i ∈ I, (fun j => (z j : ZMod (q i))) = x i := by
  classical
  simp only [primeCoordinateCell, Finset.mem_filter]

theorem primeCoordinateCell_anchor {ι σ : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (q : ι → ℕ) (I : Finset ι) (x : ∀ i, σ → ZMod (q i))
    (u : σ → ℤ) (hu : u ∈ primeCoordinateCell lo N q I x) :
    primeCoordinateCell lo N q I x = primeCoordinateCell lo N q I (fun i j => (u j : ZMod (q i))) := by
  ext z
  simp only [mem_primeCoordinateCell] at hu ⊢
  constructor
  · rintro ⟨hz, heq⟩
    exact ⟨hz, fun i hi => (heq i hi).trans (hu.2 i hi).symm⟩
  · rintro ⟨hz, heq⟩
    exact ⟨hz, fun i hi => (heq i hi).trans (hu.2 i hi)⟩

theorem mem_primeCoordinateCell_anchor {ι σ : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (q : ι → ℕ)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) (I : Finset ι) (u z : σ → ℤ) :
    z ∈ primeCoordinateCell lo N q I (fun i j => (u j : ZMod (q i))) ↔
      z ∈ translatedIntegerBox lo N ∧ ∀ j, z j ≡ u j [ZMOD ((∏ i ∈ I, q i : ℕ) : ℤ)] := by
  rw [mem_primeCoordinateCell]
  constructor
  · rintro ⟨hz, heq⟩
    refine ⟨hz, ?_⟩
    intro j
    apply (modEq_selected_prod_iff q hcop I (z j) (u j)).mpr
    intro i hi
    exact (ZMod.intCast_eq_intCast_iff (z j) (u j) (q i)).mp (congrFun (heq i hi) j)
  · rintro ⟨hz, hmod⟩
    refine ⟨hz, ?_⟩
    intro i hi
    funext j
    exact (ZMod.intCast_eq_intCast_iff (z j) (u j) (q i)).mpr
      ((modEq_selected_prod_iff q hcop I (z j) (u j)).mp (hmod j) i hi)

noncomputable def primeCoordinateCellEquiv {ι σ : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (q : ι → ℕ)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) (I : Finset ι) (u : σ → ℤ) :
    primeCoordinateCell lo N q I (fun i j => (u j : ZMod (q i))) ≃
      IntegerResidueBox lo (fun j => lo j + N j) (fun _ => ((∏ i ∈ I, q i : ℕ) : ℤ)) u where
  toFun z := fun j => ⟨z.val j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
    ((mem_translatedIntegerBox lo N z.val).mp ((mem_primeCoordinateCell_anchor lo N q hcop I u z.val).mp z.property).1 j),
    ((mem_primeCoordinateCell_anchor lo N q hcop I u z.val).mp z.property).2 j⟩⟩
  invFun z := ⟨fun j => (z j).val, (mem_primeCoordinateCell_anchor lo N q hcop I u _).mpr
    ⟨(mem_translatedIntegerBox lo N _).mpr (fun j => Finset.mem_Ico.mp (Finset.mem_filter.mp (z j).property).1),
      fun j => (Finset.mem_filter.mp (z j).property).2⟩⟩
  left_inv z := by apply Subtype.ext; rfl
  right_inv z := by funext j; apply Subtype.ext; rfl

theorem primeCoordinateCell_mean {ι σ : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (q : ι → ℕ)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) (I : Finset ι) (u : σ → ℤ)
    (f : (σ → ℤ) → ℂ) :
    (𝔼 z : primeCoordinateCell lo N q I (fun i j => (u j : ZMod (q i))), f z.val) =
      physicalResidueMean f lo N (∏ i ∈ I, q i) u := by
  exact Fintype.expect_equiv (primeCoordinateCellEquiv lo N q hcop I u) _ _ (fun _ => rfl)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalStabilityParameters
noncomputable section
namespace OAI

section

namespace Erdos3.PhysicalEpochStack

open scoped BigOperators

universe u v

variable {σ : Type u} [Fintype σ] [DecidableEq σ] {bound s : ℕ}
  {base : PhysicalEpochSource.{u, v} σ s bound}

def periods : {s : ℕ} → {base : PhysicalEpochSource.{u, v} σ s bound} → PhysicalEpochStack base → List ℕ
  | _, _, .zero _ => []
  | _, _, .succ frame tail => frame.period :: periods tail

theorem periods_length (stack : PhysicalEpochStack base) : stack.periods.length = s := by
  induction stack with
  | zero => rfl
  | succ frame tail ih => simp only [periods, List.length_cons, ih]

theorem periods_product_pos (stack : PhysicalEpochStack base) : 0 < stack.periods.prod := by
  induction stack with
  | zero => simp [periods]
  | succ frame tail ih => exact Nat.mul_pos frame.period_pos ih

theorem period_dvd_product (stack : PhysicalEpochStack base) {P : ℕ} (hP : P ∈ stack.periods) :
    P ∣ stack.periods.prod := List.dvd_prod hP

theorem UniformAt.periods_product_le {A M : ℕ} {anchor : σ → ℤ} {budget : ℝ} {power : ℕ}
    {stack : PhysicalEpochStack base} (h : UniformAt A M anchor budget power stack) :
    (stack.periods.prod : ℝ) ≤ Real.exp ((s : ℝ) * budget) := by
  revert h
  induction stack with
  | zero => intro h; simp [periods]
  | @succ t base frame tail ih =>
    intro h
    obtain ⟨_, _, _, _, _, hperiod, _, _, _, htail⟩ := h
    change ((frame.period * tail.periods.prod : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    calc
      (frame.period : ℝ) * tail.periods.prod ≤ Real.exp budget * Real.exp ((t : ℝ) * budget) :=
        mul_le_mul hperiod (ih htail) (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (((t + 1 : ℕ) : ℝ) * budget) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring

theorem UniformAt.period_exclusions_card_le {A M : ℕ} {anchor : σ → ℤ} {budget logM : ℝ}
    {power : ℕ} {stack : PhysicalEpochStack base}
    (h : UniformAt A M anchor budget power stack) (hM : 0 < M) (hMb : (M : ℝ) ≤ Real.exp logM)
    {ι : Type*} [Fintype ι] (prime : ι → ℕ) (hprime : ∀ i, (prime i).Prime)
    (hinj : Function.Injective prime) :
    ((periodPrimeCoordinates prime (M * stack.periods.prod)).card : ℝ) ≤ 2 * (logM + (s : ℝ) * budget) := by
  apply periodPrimeCoordinates_card_le prime hprime hinj (Nat.mul_pos hM stack.periods_product_pos)
  rw [Nat.cast_mul, Real.exp_add]
  exact mul_le_mul hMb h.periods_product_le (Nat.cast_nonneg _) (Real.exp_nonneg _)

theorem pending_coprime_periods (stack : PhysicalEpochStack base) (M : ℕ)
    {ι : Type*} [Fintype ι] (prime power : ι → ℕ) (hprime : ∀ i, (prime i).Prime)
    (J : Finset ι) (hJ : Disjoint J (periodPrimeCoordinates prime (M * stack.periods.prod))) :
    ∀ P ∈ stack.periods, (M * (M * P)).Coprime (∏ i ∈ J, prime i ^ power i) := by
  have h := periodPrimeCoordinates_pending_coprime prime power hprime (M * stack.periods.prod) J hJ
  have hm := Nat.Coprime.of_dvd_right (dvd_mul_right M stack.periods.prod) h
  intro P hP
  have hp := Nat.Coprime.of_dvd_right
    ((stack.period_dvd_product hP).trans (dvd_mul_left stack.periods.prod M)) h
  exact (hm.mul_right (hm.mul_right hp)).symm

end Erdos3.PhysicalEpochStack

end

section

namespace Erdos3

universe u v

namespace PhysicalEpochStack

variable {σ : Type u} [Fintype σ] [DecidableEq σ] {bound : ℕ}

inductive RecordEvent (m J : ℕ) : {s : ℕ} → {base : PhysicalEpochSource.{u, v} σ s bound} →
    PhysicalEpochStack base → Prop
  | head {s : ℕ} {base : PhysicalEpochSource.{u, v} σ (s + 1) bound}
      (frame : PhysicalEpochFrame base) (tail : PhysicalEpochStack frame.child)
      (state : PhysicalEpochRecords base)
      (record : ∃ r, state.records = r :: frame.state.records)
      (moduli : ∀ r ∈ state.records, r.modulus ∣ m * J)
      (drop : state.dimension < frame.state.dimension) : RecordEvent m J (.succ frame tail)
  | tail {s : ℕ} {base : PhysicalEpochSource.{u, v} σ (s + 1) bound}
      (frame : PhysicalEpochFrame base) {oldTail : PhysicalEpochStack frame.child}
      (event : RecordEvent m J oldTail) : RecordEvent m J (.succ frame oldTail)

end PhysicalEpochStack

open PhysicalEpochStack

theorem exists_physical_stack_record_descent (C : ℕ) :
    ∃ A Kf : ℕ, 1 ≤ A ∧ 2 ≤ Kf ∧
    ∀ {σ : Type u} [Fintype σ] [DecidableEq σ] {s bound m a J : ℕ} {gap U : ℝ}
      (selected : σ → ℤ) {base : PhysicalEpochSource.{u, v} σ s bound}
      (stack : PhysicalEpochStack base) (c : PhysicalEpochComparison base m a J gap),
    BudgetedAt A U C stack → AlignedAt m selected stack → c.Controlled →
    (∀ i, c.anchor i ≡ selected i [ZMOD (m : ℤ)]) →
    (m * a * stack.periods.prod).Coprime J →
    (∀ i, ((m * J : ℕ) : ℝ) * Real.exp (5 * U + 2 * (U + 2) ^ Kf + 16) ≤ (base.sides i : ℝ)) →
    RecordEvent m J stack := by
  obtain ⟨A, Kf, hA, hKf, hvisit⟩ := exists_uniform_controlled_frame_visit C
  refine ⟨A, Kf, hA, hKf, ?_⟩
  intro σ _ _ s bound m a J gap U selected base stack
  revert a gap
  induction stack with
  | zero base =>
    intro a gap c hbudget halign hc hanchor hcop hsource
    exact False.elim c.impossible_at_zero
  | @succ s base frame tail ih =>
    intro a gap c hbudget halign hc hanchor hcop hsource
    obtain ⟨hrecord, hinflate, hwork, hperiod, hfreeze, hevent, htail⟩ := hbudget
    obtain ⟨hmod, halign, htailAlign⟩ := halign
    have hchild : (frame.child.incomingBudget + 2) ^ A ≤ frame.child.recordBudget := by
      cases tail with
      | zero => exact htail.2
      | succ => exact htail.2.1
    have hframeAnchor : ∀ i, c.anchor i ≡ frame.anchor i [ZMOD (frame.modulus : ℤ)] := by
      intro i
      exact (Int.ModEq.of_dvd (by exact_mod_cast hmod) (hanchor i)).trans (halign i)
    have hleft : (m * a).Coprime J := Nat.Coprime.of_dvd_left (Nat.dvd_mul_right _ _) hcop
    have hperiodDiv : m * a * frame.period ∣ m * a * (PhysicalEpochStack.succ frame tail).periods.prod := by
      simpa only [periods, List.prod_cons, Nat.mul_assoc] using Nat.dvd_mul_right (m * a * frame.period) tail.periods.prod
    have hright : (m * a * frame.period).Coprime J := Nat.Coprime.of_dvd_left hperiodDiv hcop
    have hlocal : (m * a * (m * a * frame.period)).Coprime J := (hleft.symm.mul_right hright.symm).symm
    rcases hvisit frame c hc hrecord hinflate hchild hwork hperiod hfreeze hevent
        hmod hframeAnchor hlocal hsource with hrecordEvent | hnext
    · obtain ⟨state, hr, hm, hd⟩ := hrecordEvent
      exact .head frame tail state hr hm hd
    · obtain ⟨next, hnextControl, _, hnextAnchor, _⟩ := hnext
      have hanchor' : ∀ i, next.anchor i ≡ selected i [ZMOD (m : ℤ)] := by
        intro i
        exact (Int.ModEq.of_dvd (by exact_mod_cast Nat.dvd_mul_right m a) (hnextAnchor i)).trans (hanchor i)
      have hcop' : (m * (a * frame.period) * tail.periods.prod).Coprime J := by
        simpa only [periods, List.prod_cons, Nat.mul_assoc] using hcop
      have hsource' : ∀ i, ((m * J : ℕ) : ℝ) * Real.exp (5 * U + 2 * (U + 2) ^ Kf + 16) ≤
          (frame.child.sides i : ℝ) := by
        simpa only [frame.child_sides] using hsource
      exact .tail frame (ih next htail htailAlign hnextControl hanchor' hcop' hsource')

end Erdos3

end

section

namespace Erdos3

open PhysicalEpochStack

universe u v

theorem exists_scheduled_physical_epoch_stack (A C limit : ℕ) (hA : 1 ≤ A) (hC : 1 ≤ C)
    (hframes : ∀ t : ℕ, t ≤ limit → PhysicalFrameConstructionBound.{u, v} t C)
    (b : ℝ) (hb : 0 ≤ b) (s : ℕ) :
    s ≤ limit → ∀ depth : ℕ, ∀ {σ : Type u} [Fintype σ] [DecidableEq σ] {bound : ℕ}
      (base : PhysicalEpochSource.{u, v} σ s bound) (state : PhysicalEpochRecords base)
      (M : ℕ), 0 < M → ∀ anchor : σ → ℤ,
      (∀ i, base.lower i ≤ anchor i ∧ anchor i < base.lower i + base.sides i) →
      (∀ r ∈ state.records, r.modulus ∣ M) →
      base.recordBudget ≤ physicalEpochBudget A C b depth →
      (base.incomingBudget + 2) ^ A ≤ base.recordBudget →
      (∀ i, Real.exp (physicalEpochBudget A C b (depth + s)) ≤ (base.sides i : ℝ) / M) →
      ∃ stack : PhysicalEpochStack base, RootState state stack ∧ RootCreatedAt M anchor stack ∧
        AlignedAt M anchor stack ∧ ScheduledAt A C b depth stack := by
  induction s with
  | zero =>
    intro hs depth σ _ _ bound base state M hM anchor hanchor hmod hcap hinflate hlarge
    exact ⟨.zero base, trivial, trivial, trivial, hcap, hinflate⟩
  | succ s ih =>
    intro hs depth σ _ _ bound base state M hM anchor hanchor hmod hcap hinflate hlarge
    have hp : 0 ≤ base.recordBudget := base.incoming_nonneg.trans base.incoming_le_record
    have hbudget := physicalEpochBudget_nonneg A C hb depth
    have hpow : (base.recordBudget + 2) ^ C ≤ (physicalEpochBudget A C b depth + 2) ^ C :=
      pow_le_pow_left₀ (by linarith) (by linarith) C
    have hbound : (physicalEpochBudget A C b depth + 2) ^ C ≤
        physicalEpochBudget A C b (depth + (s + 1)) :=
      (physicalEpochBudget_work_le hA hb depth).trans (physicalEpochBudget_mono hA hC hb (by omega))
    have hinflation : ∀ x : ℝ, 0 ≤ x → x ≤ (x + 2) ^ A := by
      intro x hx
      calc
        x ≤ x + 2 := by linarith
        _ = (x + 2) ^ 1 := (pow_one _).symm
        _ ≤ (x + 2) ^ A := pow_le_pow_right₀ (by linarith) hA
    obtain ⟨frame, hstate, hmodulus, hframeAnchor, hwork, hchildIncoming, hchildRecord, hperiod, hfreeze, hevent⟩ :=
      hframes s (by omega) base state M hM anchor hanchor hmod (fun x => (x + 2) ^ A) hinflation
        (fun i => (Real.exp_le_exp.mpr (hpow.trans hbound)).trans (hlarge i))
    have hchildCap : frame.child.recordBudget ≤ physicalEpochBudget A C b (depth + 1) := by
      rw [hchildRecord]
      change (frame.child.incomingBudget + 2) ^ A ≤ ((physicalEpochBudget A C b depth + 2) ^ C + 2) ^ A
      have hx := frame.child.incoming_nonneg
      have hcost := hchildIncoming.trans hpow
      gcongr
    have hchildInflate : (frame.child.incomingBudget + 2) ^ A ≤ frame.child.recordBudget := le_of_eq hchildRecord.symm
    have hchildAnchor : ∀ i, frame.child.lower i ≤ anchor i ∧ anchor i < frame.child.lower i + frame.child.sides i := by
      simpa only [frame.child_lower, frame.child_sides] using hanchor
    have hidx : depth + 1 + s = depth + (s + 1) := by omega
    have hchildLarge : ∀ i, Real.exp (physicalEpochBudget A C b (depth + 1 + s)) ≤
        (frame.child.sides i : ℝ) / M := by
      simpa only [frame.child_sides, hidx] using hlarge
    obtain ⟨tail, _, _, htailAlign, htailSchedule⟩ :=
      ih (by omega) (depth + 1) frame.child (PhysicalEpochRecords.empty frame.child) M hM anchor hchildAnchor
        (by simp [PhysicalEpochRecords.empty]) hchildCap hchildInflate hchildLarge
    refine ⟨.succ frame tail, hstate, ⟨hmodulus, hframeAnchor⟩, ?_, ?_⟩
    · exact ⟨hmodulus ▸ dvd_refl M, fun i => hframeAnchor ▸ Int.ModEq.refl (frame.anchor i), htailAlign⟩
    · exact ⟨hcap, hinflate, hwork.trans hpow, hperiod.trans (Real.exp_le_exp.mpr hpow),
        hfreeze, hevent, htailSchedule⟩

end Erdos3

end

section

namespace Erdos3

open PhysicalEpochStack

universe u v

theorem PhysicalEpochStack.RecordEvent.rebuild
    {A C limit : ℕ} (hA : 1 ≤ A) (hC : 1 ≤ C)
    (hframes : ∀ t : ℕ, t ≤ limit → PhysicalFrameConstructionBound.{u, v} t C)
    {b : ℝ} (hb : 0 ≤ b)
    {σ : Type u} [Fintype σ] [DecidableEq σ] {s bound m J : ℕ}
    {base : PhysicalEpochSource.{u, v} σ s bound} {stack : PhysicalEpochStack base}
    {selected : σ → ℤ} (hm : 0 < m) (hJ : 0 < J) (event : RecordEvent m J stack) :
    ∀ depth : ℕ, s ≤ limit → ScheduledAt A C b depth stack → AlignedAt m selected stack →
    ∀ anchor : σ → ℤ,
    (∀ i, base.lower i ≤ anchor i ∧ anchor i < base.lower i + base.sides i) →
    (∀ i, anchor i ≡ selected i [ZMOD (m : ℤ)]) →
    (∀ i, Real.exp (physicalEpochBudget A C b (depth + s)) ≤ (base.sides i : ℝ) / (m * J : ℕ)) →
    ∃ next : PhysicalEpochStack base,
      Event stack next ∧ AlignedAt (m * J) anchor next ∧ ScheduledAt A C b depth next := by
  induction event with
  | @head s base frame tail state record moduli drop =>
    intro depth hs hschedule halign anchor hinside hcompat hlarge
    obtain ⟨next, hroot, hcreated, halignNext, hscheduleNext⟩ :=
      exists_scheduled_physical_epoch_stack A C limit hA hC (@hframes) b hb (s + 1)
        hs depth base state (m * J) (Nat.mul_pos hm hJ) anchor hinside moduli
        hschedule.record_le hschedule.inflation hlarge
    cases next with
    | succ newFrame newTail =>
      change newFrame.state = state at hroot
      change newFrame.modulus = m * J ∧ newFrame.anchor = anchor at hcreated
      obtain ⟨r, hr⟩ := record
      have hrecords : newFrame.state.records = r :: frame.state.records := by rw [hroot]; exact hr
      have hmodulus : frame.modulus ∣ newFrame.modulus := by
        rw [hcreated.1]
        exact halign.1.trans (Nat.dvd_mul_right m J)
      have hanchor : ∀ i, newFrame.anchor i ≡ frame.anchor i [ZMOD (frame.modulus : ℤ)] := by
        intro i
        rw [hcreated.2]
        exact (Int.ModEq.of_dvd (by exact_mod_cast halign.1) (hcompat i)).trans (halign.2.1 i)
      exact ⟨.succ newFrame newTail, .head r hrecords hmodulus hanchor tail newTail, halignNext, hscheduleNext⟩
  | @tail s base frame oldTail event ih =>
    intro depth hs hschedule halign anchor hinside hcompat hlarge
    obtain ⟨hr, hi, hw, hp, hf, he, htailSchedule⟩ := hschedule
    obtain ⟨hmframe, haframe, htailAlign⟩ := halign
    have hinsideChild : ∀ i, frame.child.lower i ≤ anchor i ∧ anchor i < frame.child.lower i + frame.child.sides i := by
      simpa only [frame.child_lower, frame.child_sides] using hinside
    have hidx : depth + 1 + s = depth + (s + 1) := by omega
    have hlargeChild : ∀ i, Real.exp (physicalEpochBudget A C b (depth + 1 + s)) ≤
        (frame.child.sides i : ℝ) / (m * J : ℕ) := by
      simpa only [frame.child_sides, hidx] using hlarge
    obtain ⟨newTail, htailEvent, htailAlignNext, htailScheduleNext⟩ :=
      ih (depth + 1) (by omega) htailSchedule htailAlign anchor hinsideChild hcompat hlargeChild
    refine ⟨.succ frame newTail, .tail frame htailEvent, ?_, ?_⟩
    · refine ⟨hmframe.trans (Nat.dvd_mul_right m J), ?_, htailAlignNext⟩
      intro i
      exact (Int.ModEq.of_dvd (by exact_mod_cast hmframe) (hcompat i)).trans (haframe i)
    · exact ⟨hr, hi, hw, hp, hf, he, htailScheduleNext⟩

end Erdos3

end

section

namespace Erdos3

open PhysicalEpochStack

universe u v

theorem exists_scheduled_physical_event_parameters (limit : ℕ) :
    ∃ C A Kf K : ℕ, 2 ≤ C ∧ 1 ≤ A ∧ 2 ≤ Kf ∧ 2 ≤ K ∧
    (∀ b : ℝ, 0 ≤ b → physicalEpochBudget A C b limit ≤ (b + 2) ^ K) ∧
    (∀ t : ℕ, t ≤ limit → PhysicalFrameConstructionBound.{u, v} t C) ∧
    ∀ {σ : Type u} [Fintype σ] [DecidableEq σ] {s bound m a J : ℕ} {gap : ℝ}
      (b : ℝ) (depth : ℕ) (selected : σ → ℤ)
      {base : PhysicalEpochSource.{u, v} σ s bound}
      (stack : PhysicalEpochStack base) (c : PhysicalEpochComparison base m a J gap),
    0 ≤ b → depth + s ≤ limit → ScheduledAt A C b depth stack → AlignedAt m selected stack →
    c.Controlled → (∀ i, c.anchor i ≡ selected i [ZMOD (m : ℤ)]) →
    (m * a * stack.periods.prod).Coprime J →
    (∀ i, ((m * J : ℕ) : ℝ) * Real.exp
      (5 * physicalEpochBudget A C b (depth + s) +
        2 * (physicalEpochBudget A C b (depth + s) + 2) ^ Kf + 16) ≤ (base.sides i : ℝ)) →
    ∀ anchor : σ → ℤ,
    (∀ i, base.lower i ≤ anchor i ∧ anchor i < base.lower i + base.sides i) →
    (∀ i, anchor i ≡ selected i [ZMOD (m : ℤ)]) →
    ∃ next : PhysicalEpochStack base,
      Event stack next ∧ AlignedAt (m * J) anchor next ∧ ScheduledAt A C b depth next := by
  obtain ⟨C, hC, hframes⟩ := exists_uniform_physical_frame_construction limit
  obtain ⟨A, Kf, hA, hKf, hdescent⟩ := exists_physical_stack_record_descent C
  obtain ⟨K, hK, hgrowth⟩ := exists_physicalEpochBudget_power A C limit
  refine ⟨C, A, Kf, K, hC, hA, hKf, hK, hgrowth, @hframes, ?_⟩
  intro σ _ _ s bound m a J gap b depth selected base stack c hb hs hschedule halign hc hanchor hcop hsource
    anchor hinside hcompat
  have hC1 : 1 ≤ C := by omega
  have hevent := hdescent selected stack c (hschedule.budgeted hA hC1 hb) halign hc hanchor hcop hsource
  let U := physicalEpochBudget A C b (depth + s)
  have hU : 0 ≤ U := physicalEpochBudget_nonneg A C hb (depth + s)
  have hNJ : (0 : ℝ) < ((m * J : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos c.selected_pos c.pending_pos
  have hpower : 0 ≤ (U + 2) ^ Kf := by positivity
  have hlarge : ∀ i, Real.exp U ≤ (base.sides i : ℝ) / (m * J : ℕ) := by
    intro i
    apply (le_div_iff₀ hNJ).mpr
    calc
      Real.exp U * ((m * J : ℕ) : ℝ) ≤
          Real.exp (5 * U + 2 * (U + 2) ^ Kf + 16) * ((m * J : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hNJ.le
      _ = ((m * J : ℕ) : ℝ) * Real.exp (5 * U + 2 * (U + 2) ^ Kf + 16) := mul_comm _ _
      _ ≤ (base.sides i : ℝ) := hsource i
  exact PhysicalEpochStack.RecordEvent.rebuild hA hC1 (@hframes) hb
    c.selected_pos c.pending_pos hevent depth (by omega) hschedule halign anchor hinside hcompat hlarge

end Erdos3

end

section

namespace Erdos3

open PhysicalEpochStack

universe u v

structure PhysicalStabilityParameters (limit : ℕ) where
  C : ℕ
  A : ℕ
  Kf : ℕ
  K : ℕ
  C_ge_two : 2 ≤ C
  A_pos : 1 ≤ A
  Kf_ge_two : 2 ≤ Kf
  K_ge_two : 2 ≤ K
  growth : ∀ b : ℝ, 0 ≤ b → physicalEpochBudget A C b limit ≤ (b + 2) ^ K
  frames : ∀ t : ℕ, t ≤ limit → PhysicalFrameConstructionBound.{u, v} t C
  event :
    ∀ {σ : Type u} [Fintype σ] [DecidableEq σ] {s bound m a J : ℕ} {gap : ℝ}
      (b : ℝ) (depth : ℕ) (selected : σ → ℤ)
      {base : PhysicalEpochSource.{u, v} σ s bound}
      (stack : PhysicalEpochStack base) (c : PhysicalEpochComparison base m a J gap),
    0 ≤ b → depth + s ≤ limit → ScheduledAt A C b depth stack → AlignedAt m selected stack →
    c.Controlled → (∀ i, c.anchor i ≡ selected i [ZMOD (m : ℤ)]) →
    (m * a * stack.periods.prod).Coprime J →
    (∀ i, ((m * J : ℕ) : ℝ) * Real.exp
      (5 * physicalEpochBudget A C b (depth + s) +
        2 * (physicalEpochBudget A C b (depth + s) + 2) ^ Kf + 16) ≤ (base.sides i : ℝ)) →
    ∀ anchor : σ → ℤ,
    (∀ i, base.lower i ≤ anchor i ∧ anchor i < base.lower i + base.sides i) →
    (∀ i, anchor i ≡ selected i [ZMOD (m : ℤ)]) →
    ∃ next : PhysicalEpochStack base,
      Event stack next ∧ AlignedAt (m * J) anchor next ∧ ScheduledAt A C b depth next

theorem exists_physical_stability_parameters (limit : ℕ) :
    Nonempty (PhysicalStabilityParameters.{u, v} limit) := by
  obtain ⟨C, A, Kf, K, hC, hA, hKf, hK, hgrowth, hframes, hevent⟩ :=
    exists_scheduled_physical_event_parameters limit
  exact ⟨⟨C, A, Kf, K, hC, hA, hKf, hK, hgrowth, @hframes, @hevent⟩⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineSampleAlphabet
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {q : ℕ} [NeZero q] {J G : Type*} [Fintype J]
  [AddCommGroup G] [Module (ZMod q) G]

noncomputable def residueColumnMap (V : J → G) : (J → ZMod q) →+ G where
  toFun t := ∑ j, t j • V j
  map_zero' := by simp
  map_add' t u := by simp [add_smul, Finset.sum_add_distrib]

omit [NeZero q] in
theorem residueColumnMap_single (V : J → G) (j : J) :
    residueColumnMap (q := q) V (Pi.single j (1 : ZMod q)) = V j := by
  simp [residueColumnMap, Pi.single_apply, ite_smul]

theorem additiveCharacter_zmod_smul (χ : AddChar G ℂ) (t : ZMod q) (x : G) :
    χ (t • x) = χ x ^ t.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val t, Nat.cast_smul_eq_nsmul]
  exact χ.map_nsmul_eq_pow t.val x

theorem residueColumn_character_zero_iff (V : J → G) (χ : AddChar G ℂ) :
    χ.compAddMonoidHom (residueColumnMap (q := q) V) = 0 ↔ ∀ j, χ (V j) = 1 := by
  constructor
  · intro h j
    have hh := DFunLike.congr_fun h (Pi.single j (1 : ZMod q))
    simpa only [AddChar.compAddMonoidHom_apply, residueColumnMap_single, AddChar.zero_apply] using hh
  · intro h
    ext t
    change χ (∑ j, t j • V j) = 1
    exact (additiveCharacterKernel χ).sum_mem (fun j _ => by
      change χ (t j • V j) = 1
      rw [additiveCharacter_zmod_smul, h, one_pow])

theorem residueColumn_character_mean (V : J → G) (χ : AddChar G ℂ) :
    (𝔼 t : J → ZMod q, χ (residueColumnMap (q := q) V t)) =
      if ∀ j, χ (V j) = 1 then 1 else 0 := by
  have h := AddChar.expect_eq_ite (χ.compAddMonoidHom (residueColumnMap (q := q) V))
  simpa only [AddChar.compAddMonoidHom_apply, residueColumn_character_zero_iff] using h

noncomputable def residueColumnAverage (V : J → G) (f : G → ℂ) (x : G) : ℂ :=
  𝔼 t : J → ZMod q, f (x + residueColumnMap (q := q) V t)

variable [Fintype G]

theorem finiteFourierCoeff_residueColumnAverage (V : J → G) (f : G → ℂ) (χ : AddChar G ℂ) :
    finiteFourierCoeff (residueColumnAverage (q := q) V f) χ =
      (if ∀ j, χ (V j) = 1 then 1 else 0) * finiteFourierCoeff f χ := by
  have htranslate (a : G) : finiteFourierCoeff (fun x => f (x + a)) χ =
      χ a * finiteFourierCoeff f χ := by
    have h := finiteFourierCoeff_translate f (-a) χ
    rw [AddChar.map_neg_eq_conj] at h
    simpa only [sub_neg_eq_add, Complex.star_def, starRingEnd_self_apply] using h
  unfold finiteFourierCoeff residueColumnAverage
  simp_rw [Finset.expect_mul]
  rw [Finset.expect_comm]
  change (𝔼 t : J → ZMod q, finiteFourierCoeff (fun x => f (x + residueColumnMap (q := q) V t)) χ) = _
  simp_rw [htranslate]
  rw [← Finset.expect_mul, residueColumn_character_mean]
  rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {J G : Type*} [Fintype J] [AddCommGroup G] [Fintype G]

theorem residueColumn_survival_probability (χ : AddChar G ℂ) :
    (𝔼 V : J → G, if ∀ j, χ (V j) = 1 then (1 : ℝ) else 0) =
      (𝔼 x : G, if χ x = 1 then (1 : ℝ) else 0) ^ Fintype.card J := by
  have hpoint (V : J → G) :
      (if ∀ j, χ (V j) = 1 then (1 : ℝ) else 0) =
        ∏ j, if χ (V j) = 1 then (1 : ℝ) else 0 := by
    by_cases h : ∀ j, χ (V j) = 1
    · simp [h]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
  calc
    _ = 𝔼 V : J → G, ∏ j, if χ (V j) = 1 then (1 : ℝ) else 0 :=
      Finset.expect_congr rfl (fun V _ => hpoint V)
    _ = (∑ x : G, if χ x = 1 then (1 : ℝ) else 0) ^ Fintype.card J /
        (Fintype.card G : ℝ) ^ Fintype.card J := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow]
      congr 1
      simpa using (Fintype.prod_sum
        (fun _j : J => fun x : G => if χ x = 1 then (1 : ℝ) else 0)).symm
    _ = _ := by rw [Fintype.expect_eq_sum_div_card, div_pow]

variable {q : ℕ} [NeZero q] [Module (ZMod q) G]

theorem residueColumnAverage_energy (V : J → G) (f : G → ℂ) :
    (𝔼 x : G, ‖residueColumnAverage (q := q) V f x‖ ^ 2) =
      ∑ χ : AddChar G ℂ,
        (if ∀ j, χ (V j) = 1 then (1 : ℝ) else 0) * ‖finiteFourierCoeff f χ‖ ^ 2 := by
  rw [← finiteFourier_parseval]
  apply Finset.sum_congr rfl
  intro χ _
  rw [finiteFourierCoeff_residueColumnAverage]
  split_ifs <;> simp

theorem residueColumnAverage_mean_energy (f : G → ℂ) :
    (𝔼 V : J → G, 𝔼 x : G, ‖residueColumnAverage (q := q) V f x‖ ^ 2) =
      ∑ χ : AddChar G ℂ,
        (𝔼 x : G, if χ x = 1 then (1 : ℝ) else 0) ^ Fintype.card J *
          ‖finiteFourierCoeff f χ‖ ^ 2 := by
  simp_rw [residueColumnAverage_energy]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  rw [← Finset.expect_mul, residueColumn_survival_probability]

theorem primeAffine_contraction_sq {p a : ℕ} (hp : p.Prime)
    (hG : Fintype.card G = p ^ a) (f : G → ℂ) (hf : (𝔼 x, f x) = 0) :
    (𝔼 V : J → G, 𝔼 x : G, ‖residueColumnAverage (q := q) V f x‖ ^ 2) ≤
      (p : ℝ)⁻¹ ^ Fintype.card J * (𝔼 x : G, ‖f x‖ ^ 2) := by
  rw [residueColumnAverage_mean_energy]
  calc
    _ ≤ ∑ χ : AddChar G ℂ, (p : ℝ)⁻¹ ^ Fintype.card J *
        ‖finiteFourierCoeff f χ‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro χ _
      by_cases hχ : χ = 0
      · subst χ
        have hz : finiteFourierCoeff f 0 = 0 := by
          simpa [finiteFourierCoeff] using hf
        simp [hz]
      · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact pow_le_pow_left₀
          (Finset.expect_nonneg (fun x _ => by split_ifs <;> norm_num))
          (primePowerCharacter_kernel_probability hp hG hχ) _
    _ = _ := by rw [← Finset.mul_sum, finiteFourier_parseval]

theorem primeAffine_contraction {p a : ℕ} (hp : p.Prime)
    (hG : Fintype.card G = p ^ a) (f : G → ℂ) (hf : (𝔼 x, f x) = 0) :
    Real.sqrt (𝔼 V : J → G, 𝔼 x : G, ‖residueColumnAverage (q := q) V f x‖ ^ 2) ≤
      (p : ℝ) ^ (-(Fintype.card J : ℝ) / 2) * Real.sqrt (𝔼 x : G, ‖f x‖ ^ 2) := by
  have hs : Real.sqrt ((p : ℝ)⁻¹ ^ Fintype.card J) =
      (p : ℝ) ^ (-(Fintype.card J : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ = ((p : ℝ) ^ (-(Fintype.card J : ℝ))) ^ (1 / (2 : ℝ)) := by
        rw [Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_natCast, inv_pow]
      _ = (p : ℝ) ^ (-(Fintype.card J : ℝ) * (1 / 2)) :=
        (Real.rpow_mul (Nat.cast_nonneg p) _ _).symm
      _ = _ := by congr 1; ring
  calc
    _ ≤ Real.sqrt ((p : ℝ)⁻¹ ^ Fintype.card J * (𝔼 x : G, ‖f x‖ ^ 2)) :=
      Real.sqrt_le_sqrt (primeAffine_contraction_sq (q := q) hp hG f hf)
    _ = _ := by rw [Real.sqrt_mul (by positivity), hs]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {I J : Type*} [Fintype I] [Fintype J]
  {p a : ℕ} [NeZero (p ^ a)]

theorem primePowerResidue_contraction_sq (hp : p.Prime)
    (f : (I → ZMod (p ^ a)) → ℂ) (hf : (𝔼 x, f x) = 0) :
    (𝔼 V : J → I → ZMod (p ^ a), 𝔼 X : I → ZMod (p ^ a),
      ‖𝔼 t : J → ZMod (p ^ a), f (X + ∑ j, t j • V j)‖ ^ 2) ≤
        (p : ℝ)⁻¹ ^ Fintype.card J * (𝔼 X, ‖f X‖ ^ 2) := by
  have hG : Fintype.card (I → ZMod (p ^ a)) = p ^ (a * Fintype.card I) := by
    simp [pow_mul]
  simpa only [residueColumnAverage, residueColumnMap, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk] using primeAffine_contraction_sq (J := J) (q := p ^ a) hp hG f hf

theorem primePowerResidue_contraction (hp : p.Prime)
    (f : (I → ZMod (p ^ a)) → ℂ) (hf : (𝔼 x, f x) = 0) :
    Real.sqrt (𝔼 V : J → I → ZMod (p ^ a), 𝔼 X : I → ZMod (p ^ a),
      ‖𝔼 t : J → ZMod (p ^ a), f (X + ∑ j, t j • V j)‖ ^ 2) ≤
        (p : ℝ) ^ (-(Fintype.card J : ℝ) / 2) * Real.sqrt (𝔼 X, ‖f X‖ ^ 2) := by
  have hG : Fintype.card (I → ZMod (p ^ a)) = p ^ (a * Fintype.card I) := by
    simp [pow_mul]
  simpa only [residueColumnAverage, residueColumnMap, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk] using primeAffine_contraction (J := J) (q := p ^ a) hp hG f hf

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {q : ℕ} [NeZero q] {J G : Type*} [Fintype J]
  [AddCommGroup G] [Module (ZMod q) G]

noncomputable def residueColumnRealAverage (V : J → G) (f : G → ℝ) (x : G) : ℝ :=
  𝔼 t : J → ZMod q, f (x + residueColumnMap (q := q) V t)

theorem residueColumnAverage_ofReal (V : J → G) (f : G → ℝ) (x : G) :
    residueColumnAverage (q := q) V (fun y => (f y : ℂ)) x =
      (residueColumnRealAverage (q := q) V f x : ℂ) := by
  simp only [residueColumnAverage, residueColumnRealAverage, Fintype.expect_eq_sum_div_card,
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]

variable [Fintype G]

theorem residueColumnRealAverage_mean (V : J → G) (f : G → ℝ) :
    (𝔼 x : G, residueColumnRealAverage (q := q) V f x) = 𝔼 x : G, f x := by
  unfold residueColumnRealAverage
  rw [Finset.expect_comm]
  have hshift (t : J → ZMod q) : (𝔼 x : G, f (x + residueColumnMap (q := q) V t)) = 𝔼 x : G, f x :=
    Fintype.expect_equiv (Equiv.addRight (residueColumnMap (q := q) V t)) _ _ (fun _ => rfl)
  simp only [hshift, Fintype.expect_const]

theorem primeAffine_real_contraction_sq {p a : ℕ} (hp : p.Prime)
    (hG : Fintype.card G = p ^ a) (f : G → ℝ) (hf : (𝔼 x, f x) = 0) :
    (𝔼 V : J → G, 𝔼 x : G, residueColumnRealAverage (q := q) V f x ^ 2) ≤
      (p : ℝ)⁻¹ ^ Fintype.card J * (𝔼 x : G, f x ^ 2) := by
  have hfc : (𝔼 x : G, (f x : ℂ)) = 0 := by
    have hc := congrArg (fun y : ℝ => (y : ℂ)) hf
    simpa only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
      Complex.ofReal_natCast, Complex.ofReal_zero] using hc
  have h := primeAffine_contraction_sq (q := q) (J := J) hp hG (fun x => (f x : ℂ)) hfc
  simpa only [residueColumnAverage_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {q : ℕ} [NeZero q] {J G : Type*} [Fintype J]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype G]

noncomputable def residueAffineSource : FiniteProbabilityWeights ((J → G) × G) :=
  (FiniteProbabilityWeights.uniform (J → G)).prod (FiniteProbabilityWeights.uniform G)

noncomputable def residueAffineKernel (z : (J → G) × G) : FiniteProbabilityWeights G :=
  (FiniteProbabilityWeights.uniform (J → ZMod q)).fiberLaw
    (fun t => z.2 + residueColumnMap (q := q) z.1 t)

theorem residueAffineKernel_mean (z : (J → G) × G) (f : G → ℝ) :
    (residueAffineKernel (q := q) z).mean f = residueColumnRealAverage (q := q) z.1 f z.2 := by
  rw [residueAffineKernel, FiniteProbabilityWeights.fiberLaw_mean, FiniteProbabilityWeights.uniform_mean]
  rfl

theorem residueAffineKernel_preserves_mean (f : G → ℝ) :
    (residueAffineSource (J := J) (G := G)).mean (fun z => (residueAffineKernel (q := q) z).mean f) =
      (FiniteProbabilityWeights.uniform G).mean f := by
  simp only [residueAffineSource, FiniteProbabilityWeights.mean_prod, residueAffineKernel_mean,
    FiniteProbabilityWeights.uniform_mean, residueColumnRealAverage_mean, Fintype.expect_const]

noncomputable def residueAffineCoupling :
    FiniteProbabilityCoupling (residueAffineSource (J := J) (G := G)) (FiniteProbabilityWeights.uniform G) :=
  FiniteProbabilityCoupling.ofKernel _ _ (residueAffineKernel (q := q))
    (residueAffineKernel_preserves_mean (q := q))

theorem residueAffineKernel_centered_sq {p a : ℕ} (hp : p.Prime)
    (hG : Fintype.card G = p ^ a) (f : G → ℝ)
    (hf : (FiniteProbabilityWeights.uniform G).mean f = 0) :
    (residueAffineSource (J := J) (G := G)).mean (fun z => (residueAffineKernel (q := q) z).mean f ^ 2) ≤
      (p : ℝ)⁻¹ ^ Fintype.card J * (FiniteProbabilityWeights.uniform G).mean (fun x => f x ^ 2) := by
  simp only [residueAffineSource, FiniteProbabilityWeights.mean_prod, residueAffineKernel_mean,
    FiniteProbabilityWeights.uniform_mean]
  exact primeAffine_real_contraction_sq hp hG f (by simpa only [FiniteProbabilityWeights.uniform_mean] using hf)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  (p q a : ι → ℕ) [∀ i, NeZero (q i)] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod (q i)) (G i)] [∀ i, Fintype (G i)]
  (hp : ∀ i, (p i).Prime) (hcard : ∀ i, Fintype.card (G i) = p i ^ a i)

include hp hcard

theorem affineCoupling_level_abs_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hcap : ∀ i, (p i : ℝ)⁻¹ ^ Fintype.card J ≤ κ ^ 2)
    (k : ℕ) (w : (∀ i, (J → G i) × G i) → ℝ) (f : (∀ i, G i) → ℝ) :
    let μ := fun i => residueAffineSource (J := J) (G := G i)
    let ν := fun i => FiniteProbabilityWeights.uniform (G i)
    |productCouplingPairing (fun i => residueAffineCoupling (q := q i) (J := J) (G := G i))
      (productANOVATruncation μ (Finset.univ.powersetCard k) w)
      (productANOVATruncation ν (Finset.univ.powersetCard k) f)| ≤
        κ ^ k * Real.sqrt (productANOVAEnergy μ (Finset.univ.powersetCard k) w) *
          Real.sqrt (productANOVAEnergy ν (Finset.univ.powersetCard k) f) := by
  exact productCouplingPairing_level_abs_le _ _ (fun i => residueAffineKernel (q := q i))
    (fun i => (p i : ℝ)⁻¹ ^ Fintype.card J) (fun _ => by positivity)
    (fun i => residueAffineKernel_centered_sq (hp i) (hcard i))
    (fun i => residueAffineKernel_preserves_mean (q := q i)) hκ hcap k w f

theorem affineCoupling_tail_abs_le {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hcap : ∀ i, (p i : ℝ)⁻¹ ^ Fintype.card J ≤ κ ^ 2)
    (r : ℕ) (D : Finset (Finset ι)) (hmin : ∀ S ∈ D, r ≤ S.card)
    (w : (∀ i, (J → G i) × G i) → ℝ) (f : (∀ i, G i) → ℝ) :
    let μ := fun i => residueAffineSource (J := J) (G := G i)
    let ν := fun i => FiniteProbabilityWeights.uniform (G i)
    |productCouplingPairing (fun i => residueAffineCoupling (q := q i) (J := J) (G := G i))
      (productANOVATruncation μ D w) (productANOVATruncation ν D f)| ≤
        κ ^ r * Real.sqrt (productANOVAEnergy μ D w) * Real.sqrt (productANOVAEnergy ν D f) := by
  exact productCouplingPairing_tail_abs_le _ _ (fun i => residueAffineKernel (q := q i))
    (fun i => (p i : ℝ)⁻¹ ^ Fintype.card J) (fun _ => by positivity)
    (fun i => residueAffineKernel_centered_sq (hp i) (hcard i))
    (fun i => residueAffineKernel_preserves_mean (q := q i)) hκ0 hκ1 hcap r D hmin w f

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem productAffine_centered_contraction_sq {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (p q a : ι → ℕ) [∀ i, NeZero (q i)] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod (q i)) (G i)] [∀ i, Fintype (G i)]
    (hp : ∀ i, (p i).Prime) (hcard : ∀ i, Fintype.card (G i) = p i ^ a i)
    (f : (∀ i, G i) → ℝ) :
    (FiniteProbabilityWeights.pi (fun i => residueAffineSource (J := J) (G := G i))).mean
      (fun x => productMatrixApply (fun i => centeredKernelMatrix (FiniteProbabilityWeights.uniform (G i))
        (residueAffineKernel (q := q i) (J := J))) f x ^ 2) ≤
      (∏ i, (p i : ℝ)⁻¹ ^ Fintype.card J) *
        (FiniteProbabilityWeights.pi (fun i => FiniteProbabilityWeights.uniform (G i))).mean
          (fun y => f y ^ 2) := by
  apply productMatrixApply_sq_le _ _ _ (fun i => (p i : ℝ)⁻¹ ^ Fintype.card J) (fun _ => by positivity)
  intro i g
  apply centeredKernelMatrix_sq_le _ _ _ (by positivity)
  intro h hh
  exact residueAffineKernel_centered_sq (hp i) (hcard i) h hh

theorem productAffine_centered_pairing_sq {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (p q a : ι → ℕ) [∀ i, NeZero (q i)] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod (q i)) (G i)] [∀ i, Fintype (G i)]
    (hp : ∀ i, (p i).Prime) (hcard : ∀ i, Fintype.card (G i) = p i ^ a i)
    (w : (∀ i, (J → G i) × G i) → ℝ) (f : (∀ i, G i) → ℝ) :
    ((FiniteProbabilityWeights.pi (fun i => residueAffineSource (J := J) (G := G i))).mean
      (fun x => w x * productMatrixApply (fun i => centeredKernelMatrix (FiniteProbabilityWeights.uniform (G i))
        (residueAffineKernel (q := q i) (J := J))) f x)) ^ 2 ≤
      (∏ i, (p i : ℝ)⁻¹ ^ Fintype.card J) *
        (FiniteProbabilityWeights.pi (fun i => residueAffineSource (J := J) (G := G i))).mean
          (fun x => w x ^ 2) *
        (FiniteProbabilityWeights.pi (fun i => FiniteProbabilityWeights.uniform (G i))).mean
          (fun y => f y ^ 2) := by
  apply productMatrixApply_pairing_sq_le _ _ _ (fun i => (p i : ℝ)⁻¹ ^ Fintype.card J) (fun _ => by positivity)
  intro i g
  apply centeredKernelMatrix_sq_le _ _ _ (by positivity)
  intro h hh
  exact residueAffineKernel_centered_sq (hp i) (hcard i) h hh

theorem productAffine_uniform_centered_sq {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (p q a : ι → ℕ) [∀ i, NeZero (q i)] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod (q i)) (G i)] [∀ i, Fintype (G i)]
    (hp : ∀ i, (p i).Prime) (hcard : ∀ i, Fintype.card (G i) = p i ^ a i)
    {P : ℝ} (hP : 0 < P) (hmin : ∀ i, P ≤ (p i : ℝ)) (f : (∀ i, G i) → ℝ) :
    (FiniteProbabilityWeights.pi (fun i => residueAffineSource (J := J) (G := G i))).mean
      (fun x => productMatrixApply (fun i => centeredKernelMatrix (FiniteProbabilityWeights.uniform (G i))
        (residueAffineKernel (q := q i) (J := J))) f x ^ 2) ≤
      (P⁻¹ ^ Fintype.card J) ^ Fintype.card ι *
        (FiniteProbabilityWeights.pi (fun i => FiniteProbabilityWeights.uniform (G i))).mean
          (fun y => f y ^ 2) := by
  apply (productAffine_centered_contraction_sq p q a hp hcard f).trans
  apply mul_le_mul_of_nonneg_right _ (FiniteProbabilityWeights.mean_nonneg _ (fun y => sq_nonneg (f y)))
  have hi (i : ι) : (p i : ℝ)⁻¹ ≤ P⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hP (hmin i)
  have hh := Finset.prod_le_prod₀ (s := (Finset.univ : Finset ι))
    (fun i _ => pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (p i))) (Fintype.card J))
    (fun i _ => pow_le_pow_left₀ (inv_nonneg.mpr (Nat.cast_nonneg (p i))) (hi i) (Fintype.card J))
  simpa only [Finset.prod_const, Finset.card_univ] using hh

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem primeCoordinateCell_mono {ι σ : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (q : ι → ℕ) {I J : Finset ι}
    {x y : ∀ i, σ → ZMod (q i)} (hIJ : I ⊆ J) (hxy : ∀ i ∈ I, y i = x i) :
    primeCoordinateCell lo N q J y ⊆ primeCoordinateCell lo N q I x := by
  intro z hz
  obtain ⟨hz, heq⟩ := (mem_primeCoordinateCell lo N q J y z).mp hz
  exact (mem_primeCoordinateCell lo N q I x z).mpr ⟨hz, fun i hi => (heq i (hIJ hi)).trans (hxy i hi)⟩

noncomputable def primeCoordinateMean {ι σ : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (q : ι → ℕ)
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) : ℂ :=
  𝔼 z : primeCoordinateCell lo N q I x, f z.val

theorem primeCoordinateMean_eq_physical {ι σ : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (q : ι → ℕ)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) (I : Finset ι) (x : ∀ i, σ → ZMod (q i))
    (u : σ → ℤ) (hu : u ∈ primeCoordinateCell lo N q I x) :
    primeCoordinateMean f lo N q I x = physicalResidueMean f lo N (∏ i ∈ I, q i) u := by
  unfold primeCoordinateMean
  rw [primeCoordinateCell_anchor lo N q I x u hu]
  exact primeCoordinateCell_mean lo N q hcop I u f

noncomputable def PrimeCoordinateStable {ι σ : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (q : ι → ℕ)
    (r : ℕ) (δ : ℝ) (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) : Prop :=
  ∀ J : Finset ι, Disjoint I J → J.card ≤ r → ∀ y : ∀ i, σ → ZMod (q i),
    (∀ i ∈ I, y i = x i) → (primeCoordinateCell lo N q (I ∪ J) y).Nonempty →
    ‖primeCoordinateMean f lo N q I x - primeCoordinateMean f lo N q (I ∪ J) y‖ ≤ δ

theorem primeCoordinateStable_of_empty {ι σ : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (q : ι → ℕ)
    (r : ℕ) (δ : ℝ) (I : Finset ι) (x : ∀ i, σ → ZMod (q i))
    (hempty : ¬ (primeCoordinateCell lo N q I x).Nonempty) : PrimeCoordinateStable f lo N q r δ I x := by
  intro J hIJ hJ y hxy hnonempty
  obtain ⟨z, hz⟩ := hnonempty
  exact False.elim (hempty ⟨z, primeCoordinateCell_mono lo N q Finset.subset_union_left hxy hz⟩)

universe u v

theorem exists_prime_cell_physical_comparison
    {ι : Type*} [DecidableEq ι] {σ : Type u} [Fintype σ] [DecidableEq σ]
    {s bound : ℕ} {gap : ℝ} (base : PhysicalEpochSource.{u, v} σ s bound)
    (T : base.model.Niltest (fun _ : σ => 1)) (horbit : T.orbit = base.fixedMap.orbit)
    (hpositive : T.UnitIntervalValued) (hcomplexity : T.ComplexityLE base.incomingBudget)
    (q : ι → ℕ) (hq : ∀ i, 0 < q i) (hcop : Pairwise (fun i j => (q i).Coprime (q j)))
    (I J : Finset ι) (hIJ : Disjoint I J) (x y : ∀ i, σ → ZMod (q i))
    (hxy : ∀ i ∈ I, y i = x i) (u v : σ → ℤ)
    (hu : u ∈ primeCoordinateCell base.lower base.sides q I x)
    (hv : v ∈ primeCoordinateCell base.lower base.sides q (I ∪ J) y)
    (hgap : 0 < gap) (hgap1 : gap ≤ 1) (hinverse : gap⁻¹ ≤ Real.exp base.incomingBudget)
    (hrecord : 2 ≤ base.recordBudget)
    (hdiscrepancy : gap ≤ ‖primeCoordinateMean T.eval base.lower base.sides q I x -
      primeCoordinateMean T.eval base.lower base.sides q (I ∪ J) y‖) :
    ∃ c : PhysicalEpochComparison base (∏ i ∈ I, q i) 1 (∏ i ∈ J, q i) gap,
      c.Controlled ∧ c.anchor = u ∧ c.refined = v := by
  have hvmem := primeCoordinateCell_mono base.lower base.sides q Finset.subset_union_left hxy hv
  have hanchorCell := primeCoordinateCell_anchor base.lower base.sides q I x u hu
  have hcompat : ∀ i, v i ≡ u i [ZMOD ((∏ j ∈ I, q j : ℕ) : ℤ)] := by
    rw [hanchorCell] at hvmem
    exact ((mem_primeCoordinateCell_anchor base.lower base.sides q hcop I u v).mp hvmem).2
  have huinside := (mem_translatedIntegerBox base.lower base.sides u).mp
    ((mem_primeCoordinateCell base.lower base.sides q I x u).mp hu).1
  have hvinside := (mem_translatedIntegerBox base.lower base.sides v).mp
    ((mem_primeCoordinateCell base.lower base.sides q (I ∪ J) y v).mp hv).1
  have hm : 0 < ∏ i ∈ I, q i := Finset.prod_pos (fun i _ => hq i)
  have hJ : 0 < ∏ i ∈ J, q i := Finset.prod_pos (fun i _ => hq i)
  have hphysical : gap ≤ ‖physicalResidueMean T.eval base.lower base.sides (∏ i ∈ I, q i) u -
      physicalResidueMean T.eval base.lower base.sides ((∏ i ∈ I, q i) * ∏ i ∈ J, q i) v‖ := by
    rw [primeCoordinateMean_eq_physical T.eval base.lower base.sides q hcop I x u hu,
      primeCoordinateMean_eq_physical T.eval base.lower base.sides q hcop (I ∪ J) y v hv,
      Finset.prod_union hIJ] at hdiscrepancy
    exact hdiscrepancy
  obtain ⟨c, hc, hcu, hcv, _, _⟩ := exists_initial_physical_comparison base T horbit hpositive hcomplexity
    hm hJ u v huinside hvinside hcompat hgap hgap1 hinverse hrecord hphysical
  exact ⟨c, hc, hcu, hcv⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def primeCoordinateObservation {ι σ : Type*} (q : ι → ℕ) (z : σ → ℤ) : ∀ i, σ → ZMod (q i) :=
  fun i j => (z j : ZMod (q i))

noncomputable def primeCoordinateReference {ι σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : ι → ℕ) [∀ i, NeZero (q i)] : ∀ i, FiniteProbabilityWeights (σ → ZMod (q i)) :=
  fun i => FiniteProbabilityWeights.uniform (σ → ZMod (q i))

theorem primeCoordinateReference_weight_pos {ι σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : ι → ℕ) [∀ i, NeZero (q i)] (i : ι) (x : σ → ZMod (q i)) :
    0 < (primeCoordinateReference (σ := σ) q i).weight x := by
  dsimp only [primeCoordinateReference, FiniteProbabilityWeights.uniform]
  positivity

noncomputable def primeCoordinateLaw {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ)
    (hbox : (translatedIntegerBox lo N).Nonempty) (q : ι → ℕ) [∀ i, NeZero (q i)] :
    FiniteProbabilityWeights (∀ i, σ → ZMod (q i)) :=
  (FiniteProbabilityWeights.uniformFinset (translatedIntegerBox lo N) hbox).fiberLaw
    (fun z => primeCoordinateObservation q z.val)

noncomputable def primeCoordinateDensity {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ)
    (hbox : (translatedIntegerBox lo N).Nonempty) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (f : (σ → ℤ) → ℝ) : (∀ i, σ → ZMod (q i)) → ℝ :=
  observedProductDensity (primeCoordinateReference (σ := σ) q)
    (FiniteProbabilityWeights.uniformFinset (translatedIntegerBox lo N) hbox)
    (fun z => primeCoordinateObservation q z.val) (fun z => f z.val)

theorem primeCoordinateDensity_nonneg {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ)
    (hbox : (translatedIntegerBox lo N).Nonempty) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (f : (σ → ℤ) → ℝ) (hf : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ f z)
    (x : ∀ i, σ → ZMod (q i)) : 0 ≤ primeCoordinateDensity lo N hbox q f x := by
  unfold primeCoordinateDensity observedProductDensity
  apply finiteWeightDensity_nonneg
  intro y
  apply FiniteProbabilityWeights.fiberMean_nonneg
  intro z
  exact hf z.val z.property

theorem primeCoordinateDensity_one {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ)
    (hbox : (translatedIntegerBox lo N).Nonempty) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (x : ∀ i, σ → ZMod (q i)) :
    primeCoordinateDensity lo N hbox q (fun _ => 1) x =
      (primeCoordinateLaw lo N hbox q).weight x /
        (FiniteProbabilityWeights.pi (primeCoordinateReference (σ := σ) q)).weight x := rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

abbrev ResiduePrimeCoordinateCell {ι σ : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :=
  {z : IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a //
    ∀ i ∈ I, (fun j => ((z j).val : ZMod (q i))) = x i}

noncomputable def residuePrimeCoordinateMean {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) : ℂ := by
  classical
  exact 𝔼 z : ResiduePrimeCoordinateCell lo N M a q I x, f (fun j => (z.val j).val)

noncomputable def ResiduePrimeCoordinateStable {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (r : ℕ) (δ : ℝ) (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) : Prop :=
  ∀ J : Finset ι, Disjoint I J → J.card ≤ r → ∀ y : ∀ i, σ → ZMod (q i),
    (∀ i ∈ I, y i = x i) → Nonempty (ResiduePrimeCoordinateCell lo N M a q (I ∪ J) y) →
    ‖residuePrimeCoordinateMean f lo N M a q I x -
      residuePrimeCoordinateMean f lo N M a q (I ∪ J) y‖ ≤ δ

noncomputable def primeCoordinateCell_subtypeEquiv {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (q : ι → ℕ) (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    primeCoordinateCell lo N q I x ≃
      {z : translatedIntegerBox lo N // ∀ i ∈ I, (fun j => (z.val j : ZMod (q i))) = x i} where
  toFun z := ⟨⟨z.val, ((mem_primeCoordinateCell lo N q I x z.val).mp z.property).1⟩,
    ((mem_primeCoordinateCell lo N q I x z.val).mp z.property).2⟩
  invFun z := ⟨z.val.val, (mem_primeCoordinateCell lo N q I x z.val.val).mpr ⟨z.val.property, z.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

def affineSampleAlphabetEquiv {J I R : Type*} :
    (Option J × I → R) ≃ (J → I → R) × (I → R) where
  toFun z := (fun j i => z (some j, i), fun i => z (none, i))
  invFun z := baseArrayJoin (fun k => z.1 k.1 k.2) z.2
  left_inv z := baseArrayJoin_eta z
  right_inv _ := rfl

theorem affineSampleAlphabet_weight {J I R : Type*} [Fintype J] [Fintype I]
    [Fintype R] [AddCommGroup R] (z : Option J × I → R) :
    (residueAffineSource (J := J) (G := I → R)).weight (affineSampleAlphabetEquiv z) =
      (FiniteProbabilityWeights.uniform (Option J × I → R)).weight z := by
  change (Fintype.card (J → I → R) : ℝ)⁻¹ * (Fintype.card (I → R) : ℝ)⁻¹ =
    (Fintype.card (Option J × I → R) : ℝ)⁻¹
  rw [Fintype.card_congr (affineSampleAlphabetEquiv (J := J) (I := I) (R := R))]
  simp only [Fintype.card_prod, Nat.cast_mul, mul_inv_rev]
  ring

theorem affineSampleAlphabet_mean {J I R : Type*} [Fintype J] [Fintype I]
    [Fintype R] [AddCommGroup R] (f : ((J → I → R) × (I → R)) → ℝ) :
    (FiniteProbabilityWeights.uniform (Option J × I → R)).mean
      (fun z => f (affineSampleAlphabetEquiv z)) =
      (residueAffineSource (J := J) (G := I → R)).mean f :=
  FiniteProbabilityWeights.mean_equiv _ _ affineSampleAlphabetEquiv affineSampleAlphabet_weight f

def affinePrimeCoordinateObservation {ι J I : Type*} (q : ι → ℕ)
    (z : Option J × I → ℤ) : ∀ i, (J → I → ZMod (q i)) × (I → ZMod (q i)) :=
  fun i => affineSampleAlphabetEquiv (primeCoordinateObservation q z i)

theorem affinePrimeCoordinateObservation_apply {ι J I : Type*} (q : ι → ℕ)
    (z : Option J × I → ℤ) (i : ι) :
    affinePrimeCoordinateObservation q z i =
      (fun j k => (z (some j, k) : ZMod (q i)), fun k => (z (none, k) : ZMod (q i))) := rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.BudgetedPhysicalStackPeriods
noncomputable section
namespace OAI

section

namespace Erdos3.PhysicalEpochStack

open scoped BigOperators

universe u v

variable {σ : Type u} [Fintype σ] [DecidableEq σ] {bound s : ℕ}
  {base : PhysicalEpochSource.{u, v} σ s bound}

theorem BudgetedAt.periods_product_le {A C : ℕ} {U : ℝ} {stack : PhysicalEpochStack base}
    (h : BudgetedAt A U C stack) : (stack.periods.prod : ℝ) ≤ Real.exp ((s : ℝ) * U) := by
  induction stack with
  | zero => simp [periods]
  | @succ t base frame tail ih =>
    obtain ⟨_, _, _, hperiod, _, _, ht⟩ := h
    change ((frame.period * tail.periods.prod : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    calc
      (frame.period : ℝ) * tail.periods.prod ≤ Real.exp U * Real.exp ((t : ℝ) * U) :=
        mul_le_mul hperiod (ih ht) (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (((t + 1 : ℕ) : ℝ) * U) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring

theorem BudgetedAt.period_exclusions_card_le {A C : ℕ} {U : ℝ} {stack : PhysicalEpochStack base}
    (h : BudgetedAt A U C stack) {ι : Type*} [Fintype ι]
    (prime : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime) :
    ((periodPrimeCoordinates prime stack.periods.prod).card : ℝ) ≤ 2 * ((s : ℝ) * U) :=
  periodPrimeCoordinates_card_le prime hprime hinj stack.periods_product_pos h.periods_product_le

theorem BudgetedAt.new_period_exclusions_card_le {A C : ℕ} {U : ℝ} {stack : PhysicalEpochStack base}
    (h : BudgetedAt A U C stack) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prime : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime) (selected : Finset ι) :
    (((periodPrimeCoordinates prime stack.periods.prod) \ selected).card : ℝ) ≤ 2 * ((s : ℝ) * U) := by
  have hcard : ((periodPrimeCoordinates prime stack.periods.prod) \ selected).card ≤
      (periodPrimeCoordinates prime stack.periods.prod).card := Finset.card_le_card Finset.sdiff_subset
  exact (Nat.cast_le.mpr hcard).trans (h.period_exclusions_card_le prime hprime hinj)

theorem pending_coprime_selected_periods (stack : PhysicalEpochStack base)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prime power : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    (selected pending : Finset ι)
    (hdisjoint : Disjoint pending (selected ∪ periodPrimeCoordinates prime stack.periods.prod)) :
    ((∏ i ∈ selected, prime i ^ power i) * stack.periods.prod).Coprime
      (∏ i ∈ pending, prime i ^ power i) :=
  (periodPrimeCoordinates_unfixed_coprime prime power hprime hinj stack.periods.prod selected pending hdisjoint).symm

end Erdos3.PhysicalEpochStack

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.PrimeStabilityTree
noncomputable section
namespace OAI

section

namespace Erdos3

open PhysicalEpochStack
open scoped BigOperators

universe u v w

structure PrimeStabilityContext (ι : Type w) (σ : Type u) [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (s bound : ℕ) where
  parameters : PhysicalStabilityParameters.{u, v} s
  base : PhysicalEpochSource.{u, v} σ s bound
  baseline : base.model.Niltest (fun _ : σ => 1)
  orbit : baseline.orbit = base.fixedMap.orbit
  positive : baseline.UnitIntervalValued
  complexity : baseline.ComplexityLE base.incomingBudget
  recordCap : ℝ
  recordCap_nonneg : 0 ≤ recordCap
  record_le_cap : base.recordBudget ≤ recordCap
  inflation : (base.incomingBudget + 2) ^ parameters.A ≤ base.recordBudget
  record_two : 2 ≤ base.recordBudget
  gap : ℝ
  gap_pos : 0 < gap
  gap_le_one : gap ≤ 1
  gap_inverse : gap⁻¹ ≤ Real.exp base.incomingBudget
  prime : ι → ℕ
  power : ι → ℕ
  prime_prime : ∀ i, (prime i).Prime
  prime_injective : Function.Injective prime
  primeBudget : ℝ
  primeBudget_nonneg : 0 ≤ primeBudget
  prime_bound : ∀ i, ((prime i ^ power i : ℕ) : ℝ) ≤ Real.exp primeBudget
  witnessSize : ℕ
  mandatory : Finset ι

namespace PrimeStabilityContext

variable {ι : Type w} {σ : Type u} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {s bound : ℕ}

def moduli (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound) (i : ι) : ℕ :=
  ctx.prime i ^ ctx.power i

def workBudget (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound) : ℝ :=
  physicalEpochBudget ctx.parameters.A ctx.parameters.C ctx.recordCap s

noncomputable def periodCap (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound) : ℕ :=
  ⌈2 * ((s : ℝ) * ctx.workBudget)⌉₊

noncomputable def stepCost (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound) : ℕ :=
  ctx.periodCap + ctx.witnessSize

noncomputable def allowance (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound) : ℕ :=
  ctx.mandatory.card + ctx.stepCost * (bound + 1) ^ s

noncomputable def HasLargeSides (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound) : Prop :=
  ∀ i, Real.exp (ctx.primeBudget * ctx.allowance + 5 * ctx.workBudget +
    2 * (ctx.workBudget + 2) ^ ctx.parameters.Kf + 16) ≤ (ctx.base.sides i : ℝ)

noncomputable def Good (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound)
    (I : Finset ι) (x : ∀ i, σ → ZMod (ctx.moduli i)) : Prop :=
  PrimeCoordinateStable ctx.baseline.eval ctx.base.lower ctx.base.sides ctx.moduli ctx.witnessSize ctx.gap I x

structure State (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound)
    (I : Finset ι) (x : ∀ i, σ → ZMod (ctx.moduli i)) where
  anchor : σ → ℤ
  anchor_mem : anchor ∈ primeCoordinateCell ctx.base.lower ctx.base.sides ctx.moduli I x
  stack : PhysicalEpochStack ctx.base
  scheduled : ScheduledAt ctx.parameters.A ctx.parameters.C ctx.recordCap 0 stack
  aligned : AlignedAt (∏ i ∈ I, ctx.moduli i) anchor stack
  room : I.card + ctx.stepCost * (epochStackRank bound stack.dimensions + 1) ≤ ctx.allowance

noncomputable def State.rank {ctx : PrimeStabilityContext.{u, v, w} ι σ s bound}
    {I : Finset ι} {x : ∀ i, σ → ZMod (ctx.moduli i)} (state : ctx.State I x) : ℕ :=
  epochStackRank bound state.stack.dimensions

theorem moduli_pos (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound) (i : ι) : 0 < ctx.moduli i :=
  pow_pos (ctx.prime_prime i).pos _

theorem moduli_coprime (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound) :
    Pairwise (fun i j => (ctx.moduli i).Coprime (ctx.moduli j)) :=
  selectedPrimePowers_pairwise_coprime ctx.prime ctx.power ctx.prime_prime ctx.prime_injective

theorem workBudget_nonneg (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound) : 0 ≤ ctx.workBudget :=
  physicalEpochBudget_nonneg ctx.parameters.A ctx.parameters.C ctx.recordCap_nonneg s

end PrimeStabilityContext

end Erdos3

end

section

namespace Erdos3.PrimeStabilityContext

open PhysicalEpochStack
open scoped BigOperators

universe u v w

variable {ι : Type w} {σ : Type u} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {s bound : ℕ}

theorem product_pos (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound) (I : Finset ι) :
    0 < ∏ i ∈ I, ctx.moduli i := Finset.prod_pos (fun i _ => ctx.moduli_pos i)

theorem product_le_exp_card (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound) (I : Finset ι) :
    ((∏ i ∈ I, ctx.moduli i : ℕ) : ℝ) ≤ Real.exp (ctx.primeBudget * I.card) := by
  rw [Nat.cast_prod]
  calc
    (∏ i ∈ I, (ctx.moduli i : ℝ)) ≤ ∏ _i ∈ I, Real.exp ctx.primeBudget :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => ctx.prime_bound i)
    _ = Real.exp ((I.card : ℝ) * ctx.primeBudget) := by rw [Finset.prod_const, Real.exp_nat_mul]
    _ = Real.exp (ctx.primeBudget * I.card) := by rw [mul_comm]

theorem node_width (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound) (hlarge : ctx.HasLargeSides)
    (I : Finset ι) (hcard : I.card ≤ ctx.allowance) (j : σ) :
    ((∏ i ∈ I, ctx.moduli i : ℕ) : ℝ) *
      Real.exp (5 * ctx.workBudget + 2 * (ctx.workBudget + 2) ^ ctx.parameters.Kf + 16) ≤ (ctx.base.sides j : ℝ) := by
  have hcardR : (I.card : ℝ) ≤ ctx.allowance := by exact_mod_cast hcard
  have hprod : ((∏ i ∈ I, ctx.moduli i : ℕ) : ℝ) ≤ Real.exp (ctx.primeBudget * ctx.allowance) :=
    (ctx.product_le_exp_card I).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcardR ctx.primeBudget_nonneg))
  calc
    _ ≤ Real.exp (ctx.primeBudget * ctx.allowance) *
        Real.exp (5 * ctx.workBudget + 2 * (ctx.workBudget + 2) ^ ctx.parameters.Kf + 16) :=
      mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)
    _ = Real.exp (ctx.primeBudget * ctx.allowance + 5 * ctx.workBudget +
        2 * (ctx.workBudget + 2) ^ ctx.parameters.Kf + 16) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ (ctx.base.sides j : ℝ) := hlarge j

theorem construction_width (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound) (hlarge : ctx.HasLargeSides)
    (I : Finset ι) (hcard : I.card ≤ ctx.allowance) (j : σ) :
    Real.exp ctx.workBudget ≤ (ctx.base.sides j : ℝ) / (∏ i ∈ I, ctx.moduli i : ℕ) := by
  have hp : (0 : ℝ) < ((∏ i ∈ I, ctx.moduli i : ℕ) : ℝ) := by exact_mod_cast ctx.product_pos I
  have hU := ctx.workBudget_nonneg
  have hpow : 0 ≤ (ctx.workBudget + 2) ^ ctx.parameters.Kf := by positivity
  apply (le_div_iff₀ hp).mpr
  calc
    _ = ((∏ i ∈ I, ctx.moduli i : ℕ) : ℝ) * Real.exp ctx.workBudget := mul_comm _ _
    _ ≤ ((∏ i ∈ I, ctx.moduli i : ℕ) : ℝ) *
        Real.exp (5 * ctx.workBudget + 2 * (ctx.workBudget + 2) ^ ctx.parameters.Kf + 16) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hp.le
    _ ≤ (ctx.base.sides j : ℝ) := ctx.node_width hlarge I hcard j

variable {ctx : PrimeStabilityContext.{u, v, w} ι σ s bound}
  {I : Finset ι} {x : ∀ i, σ → ZMod (ctx.moduli i)}

noncomputable def State.periodBatch (state : ctx.State I x) : Finset ι :=
  periodPrimeCoordinates ctx.prime state.stack.periods.prod \ I

theorem State.periodBatch_disjoint (state : ctx.State I x) : Disjoint I state.periodBatch := by
  apply Finset.disjoint_left.mpr
  intro i hi hp
  exact (Finset.mem_sdiff.mp hp).2 hi

theorem State.periodBatch_card (state : ctx.State I x) : state.periodBatch.card ≤ ctx.periodCap := by
  have hb : BudgetedAt ctx.parameters.A ctx.workBudget ctx.parameters.C state.stack := by
    simpa only [Nat.zero_add, workBudget] using
      state.scheduled.budgeted ctx.parameters.A_pos (by linarith [ctx.parameters.C_ge_two]) ctx.recordCap_nonneg
  have hcard := hb.new_period_exclusions_card_le ctx.prime ctx.prime_prime ctx.prime_injective I
  have hceil : 2 * ((s : ℝ) * ctx.workBudget) ≤ (ctx.periodCap : ℝ) := Nat.le_ceil _
  exact_mod_cast hcard.trans hceil

theorem State.periods_covered (state : ctx.State I x) :
    periodPrimeCoordinates ctx.prime state.stack.periods.prod ⊆ I ∪ state.periodBatch := by
  intro i hi
  by_cases hI : i ∈ I
  · exact Finset.mem_union_left _ hI
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hI⟩)

theorem State.one_step_room (state : ctx.State I x) : I.card + ctx.stepCost ≤ ctx.allowance := by
  have hmul : ctx.stepCost ≤ ctx.stepCost * (state.rank + 1) := by
    have h := Nat.mul_le_mul_left ctx.stepCost (show 1 ≤ state.rank + 1 by omega)
    simpa only [Nat.mul_one] using h
  have hroom : I.card + ctx.stepCost * (state.rank + 1) ≤ ctx.allowance := state.room
  omega

theorem State.room_of_smaller_rank (state : ctx.State I x) (J : Finset ι) (rank : ℕ)
    (hcard : J.card ≤ I.card + ctx.stepCost) (hrank : rank < state.rank) :
    J.card + ctx.stepCost * (rank + 1) ≤ ctx.allowance := by
  have hmul := Nat.mul_le_mul_left ctx.stepCost (Nat.succ_le_of_lt hrank)
  have hroom : I.card + ctx.stepCost * (state.rank + 1) ≤ ctx.allowance := state.room
  nlinarith

theorem State.aligned_refinement (state : ctx.State I x) {J : Finset ι}
    {y : ∀ i, σ → ZMod (ctx.moduli i)} (hIJ : I ⊆ J) (hxy : ∀ i ∈ I, y i = x i)
    (u : σ → ℤ) (hu : u ∈ primeCoordinateCell ctx.base.lower ctx.base.sides ctx.moduli J y) :
    AlignedAt (∏ i ∈ J, ctx.moduli i) u state.stack := by
  apply state.aligned.refine (Finset.prod_dvd_prod_of_subset I J ctx.moduli hIJ)
  have hmem := primeCoordinateCell_mono ctx.base.lower ctx.base.sides ctx.moduli hIJ hxy hu
  rw [primeCoordinateCell_anchor ctx.base.lower ctx.base.sides ctx.moduli I x state.anchor state.anchor_mem] at hmem
  exact ((mem_primeCoordinateCell_anchor ctx.base.lower ctx.base.sides ctx.moduli ctx.moduli_coprime I state.anchor u).mp hmem).2

end Erdos3.PrimeStabilityContext

end

section

namespace Erdos3.PrimeStabilityContext

open PhysicalEpochStack
open scoped BigOperators

universe u v w

variable {ι : Type w} {σ : Type u} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {s bound : ℕ} {ctx : PrimeStabilityContext.{u, v, w} ι σ s bound}
  {I : Finset ι} {x : ∀ i, σ → ZMod (ctx.moduli i)}

theorem State.repair_cell (state : ctx.State I x) (hlarge : ctx.HasLargeSides)
    (L J : Finset ι) (hIL : I ⊆ L) (hLJ : Disjoint L J)
    (hperiods : periodPrimeCoordinates ctx.prime state.stack.periods.prod ⊆ L)
    (hcard : (L ∪ J).card ≤ I.card + ctx.stepCost)
    (y z : ∀ i, σ → ZMod (ctx.moduli i))
    (hy : ∀ i ∈ I, y i = x i) (hz : ∀ i ∈ L, z i = y i)
    (u v : σ → ℤ)
    (hu : u ∈ primeCoordinateCell ctx.base.lower ctx.base.sides ctx.moduli L y)
    (hv : v ∈ primeCoordinateCell ctx.base.lower ctx.base.sides ctx.moduli (L ∪ J) z)
    (hgap : ctx.gap ≤ ‖primeCoordinateMean ctx.baseline.eval ctx.base.lower ctx.base.sides ctx.moduli L y -
      primeCoordinateMean ctx.baseline.eval ctx.base.lower ctx.base.sides ctx.moduli (L ∪ J) z‖)
    (target : ∀ i, σ → ZMod (ctx.moduli i)) (htarget : ∀ i ∈ L, target i = y i)
    (anchor : σ → ℤ)
    (hanchor : anchor ∈ primeCoordinateCell ctx.base.lower ctx.base.sides ctx.moduli (L ∪ J) target) :
    ∃ next : ctx.State (L ∪ J) target, next.rank < state.rank := by
  have halign := state.aligned_refinement hIL hy u hu
  obtain ⟨c, hc, hcu, _⟩ := exists_prime_cell_physical_comparison ctx.base ctx.baseline ctx.orbit
    ctx.positive ctx.complexity ctx.moduli ctx.moduli_pos ctx.moduli_coprime L J hLJ y z hz u v hu hv
    ctx.gap_pos ctx.gap_le_one ctx.gap_inverse ctx.record_two hgap
  have hdisjoint : Disjoint J (L ∪ periodPrimeCoordinates ctx.prime state.stack.periods.prod) :=
    hLJ.symm.mono_right (Finset.union_subset (Finset.Subset.refl _) hperiods)
  have hcop := state.stack.pending_coprime_selected_periods ctx.prime ctx.power ctx.prime_prime
    ctx.prime_injective L J hdisjoint
  have hcardD : (L ∪ J).card ≤ ctx.allowance := hcard.trans state.one_step_room
  have hsource : ∀ j, (((∏ i ∈ L, ctx.moduli i) * (∏ i ∈ J, ctx.moduli i) : ℕ) : ℝ) *
      Real.exp (5 * ctx.workBudget + 2 * (ctx.workBudget + 2) ^ ctx.parameters.Kf + 16) ≤ (ctx.base.sides j : ℝ) := by
    intro j
    simpa only [Finset.prod_union hLJ] using ctx.node_width hlarge (L ∪ J) hcardD j
  have hinside := (mem_translatedIntegerBox ctx.base.lower ctx.base.sides anchor).mp
    ((mem_primeCoordinateCell ctx.base.lower ctx.base.sides ctx.moduli (L ∪ J) target anchor).mp hanchor).1
  have hanchorOld := primeCoordinateCell_mono ctx.base.lower ctx.base.sides ctx.moduli
    Finset.subset_union_left htarget hanchor
  rw [primeCoordinateCell_anchor ctx.base.lower ctx.base.sides ctx.moduli L y u hu] at hanchorOld
  have hcompat := ((mem_primeCoordinateCell_anchor ctx.base.lower ctx.base.sides ctx.moduli
    ctx.moduli_coprime L u anchor).mp hanchorOld).2
  obtain ⟨nextStack, hevent, hnextAlign, hnextSchedule⟩ := ctx.parameters.event ctx.recordCap 0 u
    state.stack c ctx.recordCap_nonneg (by omega) state.scheduled halign hc
    (fun i => by rw [hcu]) (by simpa only [Nat.mul_one, moduli] using hcop)
    (by simpa only [Nat.zero_add, workBudget] using hsource) anchor hinside hcompat
  have hnextAlign' : AlignedAt (∏ i ∈ L ∪ J, ctx.moduli i) anchor nextStack := by
    simpa only [Finset.prod_union hLJ] using hnextAlign
  have hdrop : epochStackRank bound nextStack.dimensions < state.rank := hevent.rank_lt
  let next : ctx.State (L ∪ J) target := {
    anchor := anchor
    anchor_mem := hanchor
    stack := nextStack
    scheduled := hnextSchedule
    aligned := hnextAlign'
    room := state.room_of_smaller_rank (L ∪ J) _ hcard hdrop }
  exact ⟨next, hdrop⟩

end Erdos3.PrimeStabilityContext

end

section

namespace Erdos3.PrimeStabilityContext

open PhysicalEpochStack CoordinateDecisionTree

universe u v w

variable {ι : Type w} {σ : Type u} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {s bound : ℕ} {ctx : PrimeStabilityContext.{u, v, w} ι σ s bound}
  {I : Finset ι} {x : ∀ i, σ → ZMod (ctx.moduli i)}

theorem State.local_tree (state : ctx.State I x) (hlarge : ctx.HasLargeSides) :
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (ctx.moduli i)),
      Valid (fun J y => ctx.Good J y ∨ ∃ next : ctx.State J y, next.rank < state.rank)
        I x tree ctx.stepCost := by
  classical
  let Post := fun (J : Finset ι) (y : ∀ i, σ → ZMod (ctx.moduli i)) =>
    ctx.Good J y ∨ ∃ next : ctx.State J y, next.rank < state.rank
  let batch := state.periodBatch
  have hbatchCard : batch.card ≤ ctx.periodCap := state.periodBatch_card
  have afterPeriods : ∀ y : ∀ i, σ → ZMod (ctx.moduli i), (∀ i ∈ I, y i = x i) →
      ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (ctx.moduli i)),
        Valid Post (I ∪ batch) y tree ctx.witnessSize := by
    intro y hy
    let L := I ∪ batch
    by_cases hgood : ctx.Good L y
    · exact ⟨.leaf, .leaf (Or.inl hgood)⟩
    · have hnonempty : (primeCoordinateCell ctx.base.lower ctx.base.sides ctx.moduli L y).Nonempty := by
        by_contra hempty
        exact hgood (primeCoordinateStable_of_empty ctx.baseline.eval ctx.base.lower ctx.base.sides
          ctx.moduli ctx.witnessSize ctx.gap L y hempty)
      obtain ⟨u, hu⟩ := hnonempty
      have hbad := hgood
      change ¬ PrimeCoordinateStable ctx.baseline.eval ctx.base.lower ctx.base.sides ctx.moduli
        ctx.witnessSize ctx.gap L y at hbad
      unfold PrimeCoordinateStable at hbad
      push Not at hbad
      obtain ⟨J, hLJ, hJ, z, hzy, hznonempty, hgap⟩ := hbad
      obtain ⟨v, hv⟩ := hznonempty
      have hcard : (L ∪ J).card ≤ I.card + ctx.stepCost := by
        have hL : L.card ≤ I.card + batch.card := Finset.card_union_le I batch
        have hLJcard : (L ∪ J).card ≤ L.card + J.card := Finset.card_union_le L J
        change (L ∪ J).card ≤ I.card + (ctx.periodCap + ctx.witnessSize)
        omega
      have hperiods : periodPrimeCoordinates ctx.prime state.stack.periods.prod ⊆ L := state.periods_covered
      have afterWitness : ∀ target : ∀ i, σ → ZMod (ctx.moduli i), (∀ i ∈ L, target i = y i) →
          ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (ctx.moduli i)),
            Valid Post (L ∪ J) target tree 0 := by
        intro target htarget
        by_cases hnonempty : (primeCoordinateCell ctx.base.lower ctx.base.sides ctx.moduli (L ∪ J) target).Nonempty
        · obtain ⟨anchor, hanchor⟩ := hnonempty
          obtain ⟨next, hnext⟩ := state.repair_cell hlarge L J Finset.subset_union_left hLJ hperiods hcard
            y z hy hzy u v hu hv hgap.le target htarget anchor hanchor
          exact ⟨.leaf, .leaf (Or.inr ⟨next, hnext⟩)⟩
        · exact ⟨.leaf, .leaf (Or.inl (primeCoordinateStable_of_empty ctx.baseline.eval ctx.base.lower
            ctx.base.sides ctx.moduli ctx.witnessSize ctx.gap (L ∪ J) target hnonempty))⟩
      obtain ⟨tree, htree⟩ := exists_query_batch Post J 0 L y hLJ afterWitness
      exact ⟨tree, htree.mono (by omega)⟩
  obtain ⟨tree, htree⟩ := exists_query_batch Post batch ctx.witnessSize I x state.periodBatch_disjoint afterPeriods
  exact ⟨tree, htree.mono (by change batch.card + ctx.witnessSize ≤ ctx.periodCap + ctx.witnessSize; omega)⟩

end Erdos3.PrimeStabilityContext

end

section

namespace Erdos3.PrimeStabilityContext

open PhysicalEpochStack CoordinateDecisionTree
open scoped BigOperators

universe u v w

variable {ι : Type w} {σ : Type u} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {s bound : ℕ}

theorem State.stable_tree {ctx : PrimeStabilityContext.{u, v, w} ι σ s bound}
    {I : Finset ι} {x : ∀ i, σ → ZMod (ctx.moduli i)} (state : ctx.State I x) (hlarge : ctx.HasLargeSides) :
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (ctx.moduli i)),
      Valid ctx.Good I x tree (ctx.stepCost * (state.rank + 1)) :=
  exists_of_rank_decreasing_step (fun I x => ctx.State I x) (fun _ _ state => state.rank)
    ctx.Good ctx.stepCost (fun _ _ state => state.local_tree hlarge) I x state

theorem exists_stable_tree (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound) (hlarge : ctx.HasLargeSides) :
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (ctx.moduli i)),
      Valid (fun I x => ctx.mandatory ⊆ I ∧ ctx.Good I x) ∅ (fun _ _ => 0) tree ctx.allowance := by
  classical
  let Final := fun (I : Finset ι) (x : ∀ i, σ → ZMod (ctx.moduli i)) => ctx.mandatory ⊆ I ∧ ctx.Good I x
  let depth := ctx.stepCost * (bound + 1) ^ s
  have afterMandatory : ∀ y : ∀ i, σ → ZMod (ctx.moduli i),
      ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (ctx.moduli i)),
        Valid Final ctx.mandatory y tree depth := by
    intro y
    by_cases hnonempty : (primeCoordinateCell ctx.base.lower ctx.base.sides ctx.moduli ctx.mandatory y).Nonempty
    · obtain ⟨anchor, hanchor⟩ := hnonempty
      have hinside := (mem_translatedIntegerBox ctx.base.lower ctx.base.sides anchor).mp
        ((mem_primeCoordinateCell ctx.base.lower ctx.base.sides ctx.moduli ctx.mandatory y anchor).mp hanchor).1
      have hmandatory : ctx.mandatory.card ≤ ctx.allowance := by
        change ctx.mandatory.card ≤ ctx.mandatory.card + _
        omega
      have hnorm : ∀ i, Real.exp (physicalEpochBudget ctx.parameters.A ctx.parameters.C ctx.recordCap (0 + s)) ≤
          (ctx.base.sides i : ℝ) / (∏ j ∈ ctx.mandatory, ctx.moduli j : ℕ) := by
        intro i
        simpa only [Nat.zero_add, workBudget] using ctx.construction_width hlarge ctx.mandatory hmandatory i
      obtain ⟨stack, _, _, halign, hschedule⟩ :=
        exists_scheduled_physical_epoch_stack ctx.parameters.A ctx.parameters.C s ctx.parameters.A_pos
          (by linarith [ctx.parameters.C_ge_two]) (@PhysicalStabilityParameters.frames _ ctx.parameters)
          ctx.recordCap ctx.recordCap_nonneg s le_rfl 0 ctx.base (PhysicalEpochRecords.empty ctx.base)
          (∏ i ∈ ctx.mandatory, ctx.moduli i) (ctx.product_pos ctx.mandatory) anchor hinside
          (by simp [PhysicalEpochRecords.empty]) ctx.record_le_cap ctx.inflation hnorm
      have hrank : epochStackRank bound stack.dimensions + 1 ≤ (bound + 1) ^ s := by
        have h := epochStackRank_lt bound stack.dimensions stack.dimensions_bounded
        rw [stack.dimensions_length] at h
        omega
      have hroom : ctx.mandatory.card + ctx.stepCost * (epochStackRank bound stack.dimensions + 1) ≤ ctx.allowance :=
        Nat.add_le_add_left (Nat.mul_le_mul_left ctx.stepCost hrank) _
      let initial : ctx.State ctx.mandatory y := ⟨anchor, hanchor, stack, hschedule, halign, hroom⟩
      obtain ⟨tree, htree⟩ := initial.stable_tree hlarge
      exact ⟨tree, (htree.preserve_subset (Finset.Subset.refl _)).mono (Nat.mul_le_mul_left ctx.stepCost hrank)⟩
    · exact ⟨.leaf, .leaf ⟨Finset.Subset.refl _, primeCoordinateStable_of_empty ctx.baseline.eval
        ctx.base.lower ctx.base.sides ctx.moduli ctx.witnessSize ctx.gap ctx.mandatory y hnonempty⟩⟩
  obtain ⟨tree, htree⟩ := exists_query_batch Final ctx.mandatory depth ∅ (fun _ _ => 0)
    (Finset.disjoint_empty_left _) (fun y _ => by simpa only [Finset.empty_union] using afterMandatory y)
  exact ⟨tree, htree⟩

theorem exists_covering_stable_tree (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound) (hlarge : ctx.HasLargeSides) :
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (ctx.moduli i)),
      Valid (fun I x => ctx.mandatory ⊆ I ∧ ctx.Good I x) ∅ (fun _ _ => 0) tree ctx.allowance ∧
      ∀ z ∈ translatedIntegerBox ctx.base.lower ctx.base.sides,
        let leaf := trace tree ∅ (fun _ _ => 0) (fun i j => (z j : ZMod (ctx.moduli i)))
        z ∈ primeCoordinateCell ctx.base.lower ctx.base.sides ctx.moduli leaf.1 leaf.2 ∧
        ctx.mandatory ⊆ leaf.1 ∧ ctx.Good leaf.1 leaf.2 ∧ leaf.1.card ≤ ctx.allowance := by
  obtain ⟨tree, htree⟩ := ctx.exists_stable_tree hlarge
  refine ⟨tree, htree, ?_⟩
  intro z hz
  let input := fun i j => (z j : ZMod (ctx.moduli i))
  have hagree := trace_agrees tree ∅ (fun _ _ => 0) input (by simp)
  have hgood := htree.trace_good input
  have hcard := htree.trace_card_le input
  refine ⟨(mem_primeCoordinateCell _ _ _ _ _ _).mpr ⟨hz, ?_⟩, hgood.1, hgood.2, ?_⟩
  · intro i hi
    exact (hagree i hi).symm
  · simpa only [Finset.card_empty, Nat.zero_add] using hcard

end Erdos3.PrimeStabilityContext

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PrimeStabilityPolynomialBudget
noncomputable section
namespace OAI

section

namespace Erdos3

universe u v w

theorem exists_prime_stability_polynomial_budget (s K Kf : ℕ) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ {ι : Type w} {σ : Type u} [Fintype ι] [DecidableEq ι]
      [Fintype σ] [DecidableEq σ] {bound : ℕ}
      (ctx : PrimeStabilityContext.{u, v, w} ι σ s bound) (Q : ℝ),
      0 ≤ Q → ctx.parameters.K ≤ K → ctx.parameters.Kf ≤ Kf →
      ctx.recordCap ≤ Q → ctx.primeBudget ≤ Q → (ctx.witnessSize : ℝ) ≤ Q →
      (ctx.mandatory.card : ℝ) ≤ Q → (bound : ℝ) ≤ Q →
      (ctx.allowance : ℝ) ≤ (Q + 2) ^ L ∧
      ctx.primeBudget * ctx.allowance + 5 * ctx.workBudget +
        2 * (ctx.workBudget + 2) ^ ctx.parameters.Kf + 16 ≤ (Q + 2) ^ L := by
  let U : Polynomial ℕ := (Polynomial.X + 2) ^ K
  let D : Polynomial ℕ := Polynomial.X +
    (2 * Polynomial.C s * U + 1 + Polynomial.X) * (Polynomial.X + 1) ^ s
  let P : Polynomial ℕ := D + Polynomial.X * D + 5 * U + 2 * (U + 2) ^ Kf + 16
  obtain ⟨L, hL, hbudget⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨L, hL, ?_⟩
  intro ι σ _ _ _ _ bound ctx Q hQ hK hKf hb hp hr hM hd
  let ub : ℝ := (Q + 2) ^ K
  let db : ℝ := Q + (2 * s * ub + 1 + Q) * (Q + 1) ^ s
  have hub : 0 ≤ ub := by dsimp [ub]; positivity
  have hdb : 0 ≤ db := by dsimp [db]; positivity
  have hU0 := ctx.workBudget_nonneg
  have hU : ctx.workBudget ≤ ub := by
    calc
      ctx.workBudget ≤ (ctx.recordCap + 2) ^ ctx.parameters.K :=
        ctx.parameters.growth ctx.recordCap ctx.recordCap_nonneg
      _ ≤ (Q + 2) ^ ctx.parameters.K := pow_le_pow_left₀ (by linarith [ctx.recordCap_nonneg]) (by linarith) _
      _ ≤ (Q + 2) ^ K := pow_le_pow_right₀ (by linarith) hK
  have hperiod : (ctx.periodCap : ℝ) ≤ 2 * ((s : ℝ) * ctx.workBudget) + 1 := by
    exact (Nat.ceil_lt_add_one (show 0 ≤ 2 * ((s : ℝ) * ctx.workBudget) by positivity)).le
  have hcost : (ctx.stepCost : ℝ) ≤ 2 * s * ub + 1 + Q := by
    simp only [PrimeStabilityContext.stepCost, Nat.cast_add]
    have hmul := mul_le_mul_of_nonneg_left hU (show 0 ≤ 2 * (s : ℝ) by positivity)
    nlinarith
  have hD : (ctx.allowance : ℝ) ≤ db := by
    simp only [PrimeStabilityContext.allowance, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    dsimp only [db]
    gcongr
  have hF : (ctx.workBudget + 2) ^ ctx.parameters.Kf ≤ (ub + 2) ^ Kf :=
    (pow_le_pow_left₀ (by linarith) (show ctx.workBudget + 2 ≤ ub + 2 by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) hKf)
  have hsum : db + Q * db + 5 * ub + 2 * (ub + 2) ^ Kf + 16 ≤ (Q + 2) ^ L := by
    simpa [P, D, U, ub, db, Polynomial.eval₂_pow] using hbudget Q hQ
  have hproduct : 0 ≤ Q * db := mul_nonneg hQ hdb
  have hpow : 0 ≤ (ub + 2) ^ Kf := by positivity
  refine ⟨hD.trans (by linarith), ?_⟩
  have hwidth : ctx.primeBudget * ctx.allowance + 5 * ctx.workBudget +
      2 * (ctx.workBudget + 2) ^ ctx.parameters.Kf + 16 ≤ Q * db + 5 * ub + 2 * (ub + 2) ^ Kf + 16 := by
    gcongr
  exact hwidth.trans (by linarith)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CoprimeResiduePhysicalStability
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem residuePrimeCoordinateMean_congr_assignment {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (I : Finset ι) (x y : ∀ i, σ → ZMod (q i)) (hxy : ∀ i ∈ I, x i = y i) :
    residuePrimeCoordinateMean f lo N M a q I x = residuePrimeCoordinateMean f lo N M a q I y := by
  classical
  let e : ResiduePrimeCoordinateCell lo N M a q I x ≃ ResiduePrimeCoordinateCell lo N M a q I y :=
    Equiv.subtypeEquivRight (fun z => ⟨fun hz i hi => (hz i hi).trans (hxy i hi),
      fun hz i hi => (hz i hi).trans (hxy i hi).symm⟩)
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

theorem ResiduePrimeCoordinateStable.congr_assignment {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {f : (σ → ℤ) → ℂ} {lo : σ → ℤ} {N : σ → ℕ} {M : ℕ} {a : σ → ℤ} {q : ι → ℕ}
    {r : ℕ} {δ : ℝ} {I : Finset ι} {x y : ∀ i, σ → ZMod (q i)}
    (h : ResiduePrimeCoordinateStable f lo N M a q r δ I x) (hxy : ∀ i ∈ I, x i = y i) :
    ResiduePrimeCoordinateStable f lo N M a q r δ I y := by
  intro J hIJ hJ z hyz hnonempty
  rw [← residuePrimeCoordinateMean_congr_assignment f lo N M a q I x y hxy]
  exact h J hIJ hJ z (fun i hi => (hyz i hi).trans (hxy i hi).symm) hnonempty

theorem residuePrimeCoordinateStable_of_empty {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (r : ℕ) (δ : ℝ) (I : Finset ι) (x : ∀ i, σ → ZMod (q i))
    (hempty : ¬ Nonempty (ResiduePrimeCoordinateCell lo N M a q I x)) :
    ResiduePrimeCoordinateStable f lo N M a q r δ I x := by
  intro J hIJ hJ y hxy hnonempty
  obtain ⟨z⟩ := hnonempty
  exact False.elim (hempty ⟨⟨z.val, fun i hi =>
    (z.property i (Finset.mem_union_left J hi)).trans (hxy i hi)⟩⟩)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def residuePrimeCoordinateCellEquiv {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (hM : 0 < M) (hcop : ∀ i, M.Coprime (q i)) (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    primeCoordinateCell (fun j => residueIndexLower (lo j) M (a j))
      (fun j => residueIndexLength (lo j) (lo j + N j) M (a j)) q I x ≃
    ResiduePrimeCoordinateCell lo N M a q I
      (fun i => affineResidueCoordinateEquiv M (q i) a (hcop i) (x i)) := by
  refine (primeCoordinateCell_subtypeEquiv _ _ q I x).trans
    ((integerResidueBoxEquiv lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a
      (fun _ => Nat.cast_pos.mpr hM)).subtypeEquiv ?_)
  intro z
  constructor
  · intro hz i hi
    change (fun j => ((a j + (M : ℤ) * z.val j : ℤ) : ZMod (q i))) = _
    rw [← affineResidueCoordinateEquiv_intCast M (q i) a (hcop i)]
    exact congrArg (affineResidueCoordinateEquiv M (q i) a (hcop i)) (hz i hi)
  · intro hz i hi
    apply (affineResidueCoordinateEquiv M (q i) a (hcop i)).injective
    rw [affineResidueCoordinateEquiv_intCast]
    exact hz i hi

theorem residuePrimeCoordinateMean_affine {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (hM : 0 < M) (hcop : ∀ i, M.Coprime (q i)) (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    residuePrimeCoordinateMean f lo N M a q I
      (fun i => affineResidueCoordinateEquiv M (q i) a (hcop i) (x i)) =
    primeCoordinateMean (fun z => f (fun j => a j + (M : ℤ) * z j))
      (fun j => residueIndexLower (lo j) M (a j))
      (fun j => residueIndexLength (lo j) (lo j + N j) M (a j)) q I x := by
  classical
  exact (Fintype.expect_equiv (residuePrimeCoordinateCellEquiv lo N M a q hM hcop I x)
    _ _ (fun _ => rfl)).symm

theorem PrimeCoordinateStable.on_residue_slice {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (hM : 0 < M) (hcop : ∀ i, M.Coprime (q i)) (r : ℕ) (δ : ℝ)
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i))
    (h : PrimeCoordinateStable (fun z => f (fun j => a j + (M : ℤ) * z j))
      (fun j => residueIndexLower (lo j) M (a j))
      (fun j => residueIndexLength (lo j) (lo j + N j) M (a j)) q r δ I x) :
    ResiduePrimeCoordinateStable f lo N M a q r δ I
      (fun i => affineResidueCoordinateEquiv M (q i) a (hcop i) (x i)) := by
  intro J hIJ hJ y hxy hnonempty
  let inv : ∀ i, σ → ZMod (q i) := fun i =>
    (affineResidueCoordinateEquiv M (q i) a (hcop i)).symm (y i)
  have hy : (fun i => affineResidueCoordinateEquiv M (q i) a (hcop i) (inv i)) = y := by
    funext i
    exact Equiv.apply_symm_apply _ _
  have hagree : ∀ i ∈ I, inv i = x i := by
    intro i hi
    dsimp only [inv]
    rw [hxy i hi]
    exact Equiv.symm_apply_apply _ _
  have hne : (primeCoordinateCell (fun j => residueIndexLower (lo j) M (a j))
      (fun j => residueIndexLength (lo j) (lo j + N j) M (a j)) q (I ∪ J) inv).Nonempty := by
    rw [← hy] at hnonempty
    obtain ⟨z⟩ := hnonempty
    exact ⟨((residuePrimeCoordinateCellEquiv lo N M a q hM hcop (I ∪ J) inv).symm z).val,
      ((residuePrimeCoordinateCellEquiv lo N M a q hM hcop (I ∪ J) inv).symm z).property⟩
  rw [residuePrimeCoordinateMean_affine f lo N M a q hM hcop I x]
  have hmean := residuePrimeCoordinateMean_affine f lo N M a q hM hcop (I ∪ J) inv
  rw [hy] at hmean
  rw [hmean]
  exact h J hIJ hJ inv hagree hne

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem residuePrimeCoordinateMean_of_isEmpty {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    residuePrimeCoordinateMean f lo N M a q I x = f (fun j => isEmptyElim j) := by
  classical
  let : Nonempty (ResiduePrimeCoordinateCell lo N M a q I x) :=
    ⟨⟨(fun j => isEmptyElim j), fun _ _ => Subsingleton.elim _ _⟩⟩
  unfold residuePrimeCoordinateMean
  calc
    (𝔼 z : ResiduePrimeCoordinateCell lo N M a q I x, f (fun j => (z.val j).val)) =
        𝔼 _z : ResiduePrimeCoordinateCell lo N M a q I x, f (fun j => isEmptyElim j) := by
      apply Finset.expect_congr rfl
      intro z _
      exact congrArg f (Subsingleton.elim _ _)
    _ = _ := Fintype.expect_const _

theorem residuePrimeCoordinateStable_of_isEmpty {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (r : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    ResiduePrimeCoordinateStable f lo N M a q r δ I x := by
  intro J _ _ y _ _
  rw [residuePrimeCoordinateMean_of_isEmpty, residuePrimeCoordinateMean_of_isEmpty, sub_self, norm_zero]
  exact hδ

theorem exists_residue_stable_tree_of_isEmpty {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (r : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (mandatory : Finset ι) :
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (q i)),
      CoordinateDecisionTree.Valid
        (fun I x => mandatory ⊆ I ∧ ResiduePrimeCoordinateStable f lo N M a q r δ I x)
        ∅ (fun _ _ => 0) tree mandatory.card := by
  have h := CoordinateDecisionTree.exists_query_batch
    (fun I x => mandatory ⊆ I ∧ ResiduePrimeCoordinateStable f lo N M a q r δ I x)
    mandatory 0 ∅ (fun _ _ => 0) (by simp) (by
      intro y _
      refine ⟨.leaf, .leaf ⟨?_, residuePrimeCoordinateStable_of_isEmpty f lo N M a q r δ hδ _ y⟩⟩
      simp only [Finset.empty_union, Finset.Subset.refl])
  simpa only [Nat.add_zero] using h

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

universe u v w

theorem exists_adapted_prime_coordinate_stability (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {ι : Type w} {σ : Type u} {L : Type v}
      [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] [TopologicalSpace (ℝ ⊗[ℚ] L)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)] [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (ω : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i})) →
    ∀ (p δ : ℝ), 2 ≤ p → (d : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
    0 < δ → δ ≤ 1 → δ⁻¹ ≤ Real.exp p →
    ∀ T : D.Niltest (fun _ : σ => 1), T.UnitIntervalValued → T.ComplexityLE p →
    ∀ (prime power : ι → ℕ), (∀ i, (prime i).Prime) → Function.Injective prime →
    (∀ i, ((prime i ^ power i : ℕ) : ℝ) ≤ Real.exp p) →
    ∀ (mandatory : Finset ι) (r : ℕ), (mandatory.card : ℝ) ≤ p → (r : ℝ) ≤ p →
    ∀ (lo : σ → ℤ) (N : σ → ℕ), (∀ i, 0 < N i) →
    (∀ i, Real.exp ((p + 2) ^ E) ≤ (N i : ℝ)) →
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (prime i ^ power i)), ∃ depth : ℕ,
      (depth : ℝ) ≤ (p + 2) ^ E ∧
      CoordinateDecisionTree.Valid
        (fun I x => mandatory ⊆ I ∧ PrimeCoordinateStable T.eval lo N (fun i => prime i ^ power i) r δ I x)
        ∅ (fun _ _ => 0) tree depth := by
  obtain ⟨parameters⟩ := exists_physical_stability_parameters.{u, v} s
  obtain ⟨Lexp, hLexp, hbounds⟩ :=
    exists_prime_stability_polynomial_budget.{u, v, w} s parameters.K parameters.Kf
  let R : Polynomial ℕ := ((Polynomial.X + 2) ^ parameters.A + 2) ^ Lexp
  obtain ⟨E, hE, hpoly⟩ := exists_natPolynomial_fixed_power_budget R
  refine ⟨E, hE, ?_⟩
  intro ι σ L _ _ _ _ _ _ _ _ _ _ d D ω hadapted p δ hp hd hσ hδ hδone hδinv T hpositive hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr lo N hN hlarge
  let b := (p + 2) ^ parameters.A
  have hp0 : 0 ≤ p := by linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hpb : p ≤ b := by
    calc
      p ≤ p + 2 := by linarith
      _ = (p + 2) ^ 1 := (pow_one _).symm
      _ ≤ (p + 2) ^ parameters.A := pow_le_pow_right₀ (by linarith) parameters.A_pos
  let base : PhysicalEpochSource.{u, v} σ s d := {
    Carrier := L
    dimension := d
    dimension_le := le_rfl
    model := D
    weights := ω
    adapted := hadapted
    fixedMap := T
    lower := lo
    sides := N
    sides_pos := hN
    incomingBudget := p
    recordBudget := b
    incoming_nonneg := hp0
    incoming_le_record := hpb
    geometry := hcomplexity.1
    coordinates_le := hσ }
  let ctx : PrimeStabilityContext.{u, v, w} ι σ s d := {
    parameters := parameters
    base := base
    baseline := T
    orbit := rfl
    positive := hpositive
    complexity := hcomplexity
    recordCap := b
    recordCap_nonneg := hb
    record_le_cap := le_rfl
    inflation := le_rfl
    record_two := hp.trans hpb
    gap := δ
    gap_pos := hδ
    gap_le_one := hδone
    gap_inverse := hδinv
    prime := prime
    power := power
    prime_prime := hprime
    prime_injective := hinj
    primeBudget := p
    primeBudget_nonneg := hp0
    prime_bound := hprimeBound
    witnessSize := r
    mandatory := mandatory }
  obtain ⟨hallowance, hwidth⟩ := hbounds ctx b hb le_rfl le_rfl le_rfl hpb (hr.trans hpb) (hmandatory.trans hpb) (hd.trans hpb)
  have hpower : (b + 2) ^ Lexp ≤ (p + 2) ^ E := by
    simpa [R, b, Polynomial.eval₂_pow] using hpoly p hp0
  have hctxLarge : ctx.HasLargeSides := by
    intro i
    exact (Real.exp_le_exp.mpr (hwidth.trans hpower)).trans (hlarge i)
  obtain ⟨tree, htree⟩ := ctx.exists_stable_tree hctxLarge
  exact ⟨tree, ctx.allowance, hallowance.trans hpower, htree⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

universe u v w

theorem exists_prime_coordinate_box_stability (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {ι : Type w} {σ : Type u} {L : Type v}
      [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] [TopologicalSpace (ℝ ⊗[ℚ] L)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)] [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p δ : ℝ),
    2 ≤ p → (Fintype.card σ : ℝ) ≤ p → 0 < δ → δ ≤ 1 → δ⁻¹ ≤ Real.exp p →
    ∀ T : D.Niltest (fun _ : σ => 1), T.UnitIntervalValued → T.ComplexityLE p →
    ∀ (prime power : ι → ℕ), (∀ i, (prime i).Prime) → Function.Injective prime →
    (∀ i, ((prime i ^ power i : ℕ) : ℝ) ≤ Real.exp p) →
    ∀ (mandatory : Finset ι) (r : ℕ), (mandatory.card : ℝ) ≤ p → (r : ℝ) ≤ p →
    ∀ (lo : σ → ℤ) (N : σ → ℕ), (∀ i, 0 < N i) →
    (∀ i, Real.exp ((p + 2) ^ E) ≤ (N i : ℝ)) →
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (prime i ^ power i)), ∃ depth : ℕ,
      (depth : ℝ) ≤ (p + 2) ^ E ∧
      CoordinateDecisionTree.Valid
        (fun I x => mandatory ⊆ I ∧ PrimeCoordinateStable T.eval lo N (fun i => prime i ^ power i) r δ I x)
        ∅ (fun _ _ => 0) tree depth := by
  obtain ⟨C, _, hrebase⟩ := RationalFilteredNilmanifold.exists_controlled_adapted_rebase
  obtain ⟨E₀, _, hstability⟩ := exists_adapted_prime_coordinate_stability.{u, v, w} s
  let P : Polynomial ℕ := ((Polynomial.X + Polynomial.C C) ^ C + 2) ^ E₀
  obtain ⟨E, hE, hpoly⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨E, hE, ?_⟩
  intro ι σ L _ _ _ _ _ _ _ _ _ _ d D p δ hp hσ hδ hδone hδinv T hpositive hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr lo N hN hlarge
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨F, H, hH, hpq, hgeometry, htest, _⟩ := hrebase D hp0 hcomplexity.1
  let q := (p + C) ^ C
  have hpower : (q + 2) ^ E₀ ≤ (p + 2) ^ E := by
    simpa [P, q, Polynomial.eval₂_pow] using hpoly p hp0
  have hnewLarge : ∀ i, Real.exp ((q + 2) ^ E₀) ≤ (N i : ℝ) :=
    fun i => (Real.exp_le_exp.mpr hpower).trans (hlarge i)
  obtain ⟨tree, depth, hdepth, htree⟩ := hstability F.model F.weight F.model_layers q δ (hp.trans hpq)
    hgeometry.1 (hσ.trans hpq) hδ hδone (hδinv.trans (Real.exp_le_exp.mpr hpq))
    (F.rebaseNiltest H hH T) (F.rebaseNiltest_unit_interval H hH T hpositive) (htest T hcomplexity)
    prime power hprime hinj (fun i => (hprimeBound i).trans (Real.exp_le_exp.mpr hpq))
    mandatory r (hmandatory.trans hpq) (hr.trans hpq) lo N hN hnewLarge
  have heval : (F.rebaseNiltest H hH T).eval = T.eval := funext (F.rebaseNiltest_eval H hH T)
  rw [heval] at htree
  exact ⟨tree, depth, hdepth.trans hpower, htree⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

theorem PrimeCoordinateStable.mono_tolerance
    {ι σ : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {f : (σ → ℤ) → ℂ} {lo : σ → ℤ} {N : σ → ℕ} {q : ι → ℕ}
    {r : ℕ} {δ ε : ℝ} {I : Finset ι} {x : ∀ i, σ → ZMod (q i)}
    (h : PrimeCoordinateStable f lo N q r δ I x) (hδε : δ ≤ ε) :
    PrimeCoordinateStable f lo N q r ε I x := by
  intro J hIJ hJ y hxy hnonempty
  exact (h J hIJ hJ y hxy hnonempty).trans hδε

universe u v w

theorem exists_prime_coordinate_box_stability_pos (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {ι : Type w} {σ : Type u} {L : Type v}
      [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] [TopologicalSpace (ℝ ⊗[ℚ] L)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)] [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p δ : ℝ),
    2 ≤ p → (Fintype.card σ : ℝ) ≤ p → 0 < δ → δ⁻¹ ≤ Real.exp p →
    ∀ T : D.Niltest (fun _ : σ => 1), T.UnitIntervalValued → T.ComplexityLE p →
    ∀ (prime power : ι → ℕ), (∀ i, (prime i).Prime) → Function.Injective prime →
    (∀ i, ((prime i ^ power i : ℕ) : ℝ) ≤ Real.exp p) →
    ∀ (mandatory : Finset ι) (r : ℕ), (mandatory.card : ℝ) ≤ p → (r : ℝ) ≤ p →
    ∀ (lo : σ → ℤ) (N : σ → ℕ), (∀ i, 0 < N i) →
    (∀ i, Real.exp ((p + 2) ^ E) ≤ (N i : ℝ)) →
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (prime i ^ power i)), ∃ depth : ℕ,
      (depth : ℝ) ≤ (p + 2) ^ E ∧
      CoordinateDecisionTree.Valid
        (fun I x => mandatory ⊆ I ∧ PrimeCoordinateStable T.eval lo N (fun i => prime i ^ power i) r δ I x)
        ∅ (fun _ _ => 0) tree depth := by
  obtain ⟨E, hE, hstability⟩ := exists_prime_coordinate_box_stability.{u, v, w} s
  refine ⟨E, hE, ?_⟩
  intro ι σ L _ _ _ _ _ _ _ _ _ _ d D p δ hp hσ hδ hδinv T hpositive hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr lo N hN hlarge
  let ε := min δ 1
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hεone : ε ≤ 1 := min_le_right _ _
  have hεinv : ε⁻¹ ≤ Real.exp p := by
    by_cases hsmall : δ ≤ 1
    · simpa only [ε, min_eq_left hsmall] using hδinv
    · have hlargeδ : 1 ≤ δ := le_of_lt (lt_of_not_ge hsmall)
      simpa only [ε, min_eq_right hlargeδ, inv_one] using Real.one_le_exp (show 0 ≤ p by linarith)
  obtain ⟨tree, depth, hdepth, htree⟩ := hstability D p ε hp hσ hε hεone hεinv T hpositive hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr lo N hN hlarge
  refine ⟨tree, depth, hdepth, htree.map ?_⟩
  intro I x hleaf
  exact ⟨hleaf.1, hleaf.2.mono_tolerance (min_le_left δ 1)⟩

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

universe u v w

theorem exists_coprime_residue_prime_stability (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {ι : Type w} {σ : Type u} {L : Type v}
      [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] [TopologicalSpace (ℝ ⊗[ℚ] L)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)] [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p δ : ℝ),
    2 ≤ p → (Fintype.card σ : ℝ) ≤ p → 0 < δ → δ⁻¹ ≤ Real.exp p →
    ∀ T : D.Niltest (fun _ : σ => 1), T.UnitIntervalValued → T.ComplexityLE p →
    ∀ (prime power : ι → ℕ), (∀ i, (prime i).Prime) → Function.Injective prime →
    (∀ i, ((prime i ^ power i : ℕ) : ℝ) ≤ Real.exp p) →
    ∀ (mandatory : Finset ι) (r : ℕ), (mandatory.card : ℝ) ≤ p → (r : ℝ) ≤ p →
    ∀ (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ), 0 < M →
    (∀ i, M.Coprime (prime i ^ power i)) →
    (∀ j, Real.exp ((p + 2) ^ E) ≤
      (residueIndexLength (lo j) (lo j + N j) M (a j) : ℝ)) →
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (prime i ^ power i)), ∃ depth : ℕ,
      (depth : ℝ) ≤ (p + 2) ^ E ∧
      CoordinateDecisionTree.Valid
        (fun I x => mandatory ⊆ I ∧
          ResiduePrimeCoordinateStable T.eval lo N M a (fun i => prime i ^ power i) r δ I x)
        ∅ (fun _ _ => 0) tree depth := by
  obtain ⟨E, hE, hstability⟩ := exists_prime_coordinate_box_stability_pos.{u, v, w} s
  refine ⟨E, hE, ?_⟩
  intro ι σ L _ _ _ _ _ _ _ _ _ _ d D p δ hp hσ hδ hδinv T hpositive hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr lo N M a hM hcop hlarge
  let q : ι → ℕ := fun i => prime i ^ power i
  let S := T.scalarAffinePullback (M : ℤ) (fun j => (a j : ℚ))
  have hSpos : S.UnitIntervalValued := hpositive
  have hScomplexity : S.ComplexityLE p := hcomplexity
  have hN : ∀ j, 0 < residueIndexLength (lo j) (lo j + N j) M (a j) := by
    intro j
    exact_mod_cast (Real.exp_pos ((p + 2) ^ E)).trans_le (hlarge j)
  obtain ⟨tree, depth, hdepth, htree⟩ := hstability D p δ hp hσ hδ hδinv S hSpos hScomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr
    (fun j => residueIndexLower (lo j) M (a j))
    (fun j => residueIndexLength (lo j) (lo j + N j) M (a j)) hN hlarge
  have heval : S.eval = (fun z => T.eval (fun j => a j + (M : ℤ) * z j)) := by
    funext z
    simpa only [S, add_comm] using T.scalarAffinePullback_eval_integer (M : ℤ) a z
  rw [heval] at htree
  let e : ∀ i, (σ → ZMod (q i)) ≃ (σ → ZMod (q i)) :=
    fun i => affineResidueCoordinateEquiv M (q i) a (hcop i)
  have hrelabeled := htree.relabel e
  have hresult : CoordinateDecisionTree.Valid
      (fun I x => mandatory ⊆ I ∧ ResiduePrimeCoordinateStable T.eval lo N M a q r δ I x)
      ∅ (CoordinateDecisionTree.relabelAssignment e (fun _ _ => 0)) (tree.relabel e) depth := by
    apply hrelabeled.map
    intro I x hx
    refine ⟨hx.1, ?_⟩
    have hs := PrimeCoordinateStable.on_residue_slice T.eval lo N M a q hM hcop r δ I
      (CoordinateDecisionTree.relabelAssignment (fun i => (e i).symm) x) hx.2
    simpa only [CoordinateDecisionTree.relabelAssignment, e, Equiv.apply_symm_apply] using hs
  refine ⟨tree.relabel e, depth, hdepth, hresult.congr_assignment ?_ (fun _ _ => 0) ?_⟩
  · intro I x y hxy hx
    exact ⟨hx.1, hx.2.congr_assignment hxy⟩
  · intro i hi
    exact False.elim (Finset.notMem_empty i hi)

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

universe u v w

theorem exists_coprime_residue_physical_stability (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {ι : Type w} {σ : Type u} {L : Type v}
      [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
      [LieRing L] [LieAlgebra ℚ L] [TopologicalSpace (ℝ ⊗[ℚ] L)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)] [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p δ : ℝ),
    2 ≤ p → (Fintype.card σ : ℝ) ≤ p → 0 < δ → δ⁻¹ ≤ Real.exp p →
    ∀ T : D.Niltest (fun _ : σ => 1), T.UnitIntervalValued → T.ComplexityLE p →
    ∀ (prime power : ι → ℕ), (∀ i, (prime i).Prime) → Function.Injective prime →
    (∀ i, ((prime i ^ power i : ℕ) : ℝ) ≤ Real.exp p) →
    ∀ (mandatory : Finset ι) (r : ℕ), (mandatory.card : ℝ) ≤ p → (r : ℝ) ≤ p →
    ∀ (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ), 0 < M → (M : ℝ) ≤ Real.exp p →
    (∀ i, M.Coprime (prime i ^ power i)) →
    (∀ j, Real.exp ((p + 2) ^ E) ≤ (N j : ℝ)) →
    ∃ tree : CoordinateDecisionTree ι (fun i => σ → ZMod (prime i ^ power i)), ∃ depth : ℕ,
      (depth : ℝ) ≤ (p + 2) ^ E ∧
      CoordinateDecisionTree.Valid
        (fun I x => mandatory ⊆ I ∧
          ResiduePrimeCoordinateStable T.eval lo N M a (fun i => prime i ^ power i) r δ I x)
        ∅ (fun _ _ => 0) tree depth := by
  obtain ⟨E₀, _, hstability⟩ := exists_coprime_residue_prime_stability.{u, v, w} s
  let P : Polynomial ℕ := Polynomial.X + (Polynomial.X + 2) ^ E₀ + 2
  obtain ⟨E, hE, hpoly⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨E, hE, ?_⟩
  intro ι σ L _ _ _ _ _ _ _ _ _ _ d D p δ hp hσ hδ hδinv T hpositive hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr lo N M a hM hmodulus hcop hlarge
  have hp0 : 0 ≤ p := by linarith
  have hpower : p + (p + 2) ^ E₀ + 2 ≤ (p + 2) ^ E := by
    simpa [P, Polynomial.eval₂_pow] using hpoly p hp0
  have hparameters : ∀ j, Real.exp ((p + 2) ^ E₀) ≤
      (residueIndexLength (lo j) (lo j + N j) M (a j) : ℝ) := by
    intro j
    apply residueIndexLength_large_of_exp (lo j) (a j) (N j) M p ((p + 2) ^ E₀)
      hM (by positivity) hmodulus
    exact (Real.exp_le_exp.mpr hpower).trans (hlarge j)
  obtain ⟨tree, depth, hdepth, htree⟩ := hstability D p δ hp hσ hδ hδinv T hpositive hcomplexity
    prime power hprime hinj hprimeBound mandatory r hmandatory hr lo N M a hM hcop hparameters
  exact ⟨tree, depth, hdepth.trans (by linarith), htree⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResiduePrimeDensityError
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_prime_coordinate_integer_anchor {ι σ : Type*} [DecidableEq ι]
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (hcop : Pairwise (fun i j => (q i).Coprime (q j)))
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    ∃ u : σ → ℤ, ∀ i ∈ I, (fun j => (u j : ZMod (q i))) = x i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨v, hv⟩ := ih
    have hc : (q i).Coprime (∏ k ∈ I, q k) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro k hk
      apply hcop
      intro heq
      exact hi (heq ▸ hk)
    have hu : ∀ j : σ, ∃ u : ℤ,
        u ≡ ((x i j).val : ℤ) [ZMOD (q i : ℤ)] ∧ u ≡ v j [ZMOD ((∏ k ∈ I, q k : ℕ) : ℤ)] := by
      intro j
      exact exists_integer_coprime_residues hc (x i j).val (v j)
    choose u hu using hu
    refine ⟨u, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with hki | hk
    · subst k
      funext j
      have h := (ZMod.intCast_eq_intCast_iff (u j) ((x i j).val : ℤ) (q i)).mpr (hu j).1
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using h
    · funext j
      have hd : (q k : ℤ) ∣ ((∏ l ∈ I, q l : ℕ) : ℤ) := by
        exact_mod_cast Finset.dvd_prod_of_mem q hk
      have h := (ZMod.intCast_eq_intCast_iff (u j) (v j) (q k)).mpr ((hu j).2.of_dvd hd)
      exact h.trans (congrFun (hv k hk) j)

theorem primeCoordinateCell_eq_integer_anchor {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (q : ι → ℕ) (I : Finset ι)
    (x : ∀ i, σ → ZMod (q i)) (u : σ → ℤ)
    (hu : ∀ i ∈ I, (fun j => (u j : ZMod (q i))) = x i) :
    primeCoordinateCell lo N q I x =
      primeCoordinateCell lo N q I (fun i j => (u j : ZMod (q i))) := by
  ext z
  simp only [mem_primeCoordinateCell]
  constructor
  · rintro ⟨hz, hx⟩
    exact ⟨hz, fun i hi => (hx i hi).trans (hu i hi).symm⟩
  · rintro ⟨hz, hx⟩
    exact ⟨hz, fun i hi => (hx i hi).trans (hu i hi)⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def primeCoordinateMassRatio {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) : ℝ :=
  ((primeCoordinateCell lo N q I x).card : ℝ) / (translatedIntegerBox lo N).card /
    productFiberMass (FiniteProbabilityWeights.pi (primeCoordinateReference (σ := σ) q)).weight I x

theorem primeCoordinate_weighted_fiber {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ)
    (hbox : (translatedIntegerBox lo N).Nonempty) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (f : (σ → ℤ) → ℝ) (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    (FiniteProbabilityWeights.uniformFinset (translatedIntegerBox lo N) hbox).mean
      (fun z => f z.val * productFiberIndicator I x (primeCoordinateObservation q z.val)) =
      ((primeCoordinateCell lo N q I x).card : ℝ) / (translatedIntegerBox lo N).card *
        (𝔼 z : primeCoordinateCell lo N q I x, f z.val) := by
  classical
  let P : (σ → ℤ) → Prop := fun z => ∀ i ∈ I, (fun j => (z j : ZMod (q i))) = x i
  have hcell : primeCoordinateCell lo N q I x = (translatedIntegerBox lo N).filter P := by
    ext z
    simp only [mem_primeCoordinateCell, Finset.mem_filter, P]
  rw [hcell]
  calc
    _ = (FiniteProbabilityWeights.uniformFinset (translatedIntegerBox lo N) hbox).mean
        (fun z => if P z.val then f z.val else 0) := by
      congr 1
      funext z
      have ho : primeCoordinateObservation q z.val =
          (fun i j => (z.val j : ZMod (q i))) := rfl
      rw [ho]
      by_cases hp : P z.val
      · change (∀ i ∈ I, (fun j => (z.val j : ZMod (q i))) = x i) at hp
        dsimp only [productFiberIndicator, P]
        rw [ite_eq_left hp, ite_eq_left hp, mul_one]
      · change ¬ (∀ i ∈ I, (fun j => (z.val j : ZMod (q i))) = x i) at hp
        dsimp only [productFiberIndicator, P]
        rw [ite_eq_right hp, ite_eq_right hp, mul_zero]
    _ = _ := uniformFinset_restricted_mean (translatedIntegerBox lo N) hbox P f

theorem primeCoordinateDensity_conditional {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ)
    (hbox : (translatedIntegerBox lo N).Nonempty) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (f : (σ → ℤ) → ℝ) (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    productConditionalMean (primeCoordinateReference (σ := σ) q) I
      (primeCoordinateDensity lo N hbox q f) x =
      primeCoordinateMassRatio lo N q I x * (𝔼 z : primeCoordinateCell lo N q I x, f z.val) := by
  unfold primeCoordinateDensity
  rw [observedProductDensity_conditional _ (primeCoordinateReference_weight_pos q)]
  rw [primeCoordinate_weighted_fiber lo N hbox q f I x]
  unfold primeCoordinateMassRatio
  ring

theorem primeCoordinateReference_fiber {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (q : ι → ℕ) [∀ i, NeZero (q i)]
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    productFiberMass (FiniteProbabilityWeights.pi (primeCoordinateReference (σ := σ) q)).weight I x =
      (((∏ i ∈ I, q i : ℕ) : ℝ) ^ Fintype.card σ)⁻¹ := by
  change productFiberMass (FiniteProbabilityWeights.pi
    (fun i => FiniteProbabilityWeights.uniform (σ → ZMod (q i)))).weight I x = _
  rw [productFiberMass_uniform]
  simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_prod,
    Finset.prod_inv_distrib, Finset.prod_pow]

theorem primeCoordinateMassRatio_eq_count {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    primeCoordinateMassRatio lo N q I x =
      ((∏ i ∈ I, q i : ℕ) : ℝ) ^ Fintype.card σ *
        (primeCoordinateCell lo N q I x).card / (translatedIntegerBox lo N).card := by
  rw [primeCoordinateMassRatio, primeCoordinateReference_fiber, div_inv_eq_mul]
  ring

theorem primeCoordinateDensity_conditional_one {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ)
    (hbox : (translatedIntegerBox lo N).Nonempty) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    productConditionalMean (primeCoordinateReference (σ := σ) q) I
      (primeCoordinateDensity lo N hbox q (fun _ => 1)) x = primeCoordinateMassRatio lo N q I x := by
  classical
  rw [primeCoordinateDensity_conditional]
  by_cases hne : (primeCoordinateCell lo N q I x).Nonempty
  · let : Nonempty (primeCoordinateCell lo N q I x) := hne.to_subtype
    rw [Fintype.expect_const, mul_one]
  · have hempty : primeCoordinateCell lo N q I x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [primeCoordinateMassRatio, hempty, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem primeCoordinateCell_card_residue {ι σ : Type*} [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (q : ι → ℕ)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) (I : Finset ι)
    (x : ∀ i, σ → ZMod (q i)) (u : σ → ℤ)
    (hu : ∀ i ∈ I, (fun j => (u j : ZMod (q i))) = x i) :
    (primeCoordinateCell lo N q I x).card =
      rectangularResidueCount lo (fun j => lo j + N j) (fun _ => ((∏ i ∈ I, q i : ℕ) : ℤ)) u := by
  rw [primeCoordinateCell_eq_integer_anchor lo N q I x u hu]
  have hc := Fintype.card_congr (primeCoordinateCellEquiv lo N q hcop I u)
  rw [Fintype.card_coe] at hc
  exact hc.trans (rectangularResidueCount_eq_card _ _ _ _).symm

theorem primeCoordinateMassRatio_close {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (hN : ∀ j, 0 < N j)
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) (I : Finset ι)
    (x : ∀ i, σ → ZMod (q i))
    (hsmall : (∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) / N j) ≤ 1 / 2) :
    |primeCoordinateMassRatio lo N q I x - 1| ≤
      2 * ∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) / N j := by
  obtain ⟨u, hu⟩ := exists_prime_coordinate_integer_anchor q hcop I x
  have hM : 0 < ∏ i ∈ I, q i := Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (q i)))
  have herr := rectangularResidueCount_relative_error lo (fun j => lo j + N j)
    (fun _ => ((∏ i ∈ I, q i : ℕ) : ℤ)) u
    (fun j => by have hj := hN j; omega) (fun _ => Nat.cast_pos.mpr hM)
    (by simpa only [add_sub_cancel_left, Int.cast_natCast] using hsmall)
  have hcell := primeCoordinateCell_card_residue lo N q hcop I x u hu
  have hvolume : integerRectangleVolume lo (fun j => lo j + N j) =
      ((translatedIntegerBox lo N).card : ℝ) := by
    simp only [integerRectangleVolume, add_sub_cancel_left, Int.cast_natCast,
      translatedIntegerBox, card_translateSupport, card_integerBox, Nat.cast_prod]
  rw [hvolume, ← hcell] at herr
  simp only [Finset.prod_const, Finset.card_univ, add_sub_cancel_left, Int.cast_natCast] at herr
  have hV : (0 : ℝ) < (translatedIntegerBox lo N).card := by
    simp only [translatedIntegerBox, card_translateSupport, card_integerBox, Nat.cast_prod]
    exact Finset.prod_pos (fun j _ => Nat.cast_pos.mpr (hN j))
  rw [primeCoordinateMassRatio_eq_count]
  calc
    _ = |((∏ i ∈ I, q i : ℕ) : ℝ) ^ Fintype.card σ * (primeCoordinateCell lo N q I x).card -
        (translatedIntegerBox lo N).card| / (translatedIntegerBox lo N).card := by
      rw [← abs_of_pos hV, ← abs_div]
      congr 1
      rw [abs_of_pos hV]
      field_simp
    _ ≤ _ := (div_le_iff₀ hV).mpr herr

theorem primeCoordinateDensity_productMarginalsClose {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (hN : ∀ j, 0 < N j)
    (hbox : (translatedIntegerBox lo N).Nonempty) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) (r : ℕ) (η : ℝ)
    (hsmall : ∀ I : Finset ι, I.card ≤ r → (∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) / N j) ≤ 1 / 2)
    (herror : ∀ I : Finset ι, I.card ≤ r → 2 * (∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) / N j) ≤ η) :
    ProductMarginalsClose (primeCoordinateReference (σ := σ) q)
      (primeCoordinateDensity lo N hbox q (fun _ => 1)) η r := by
  intro I hI x _
  rw [primeCoordinateDensity_conditional_one]
  exact (primeCoordinateMassRatio_close lo N hN q hcop I x (hsmall I hI)).trans (herror I hI)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def residuePrimeCoordinateLaw {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] : FiniteProbabilityWeights (∀ i, σ → ZMod (q i)) := by
  let := hne
  exact (FiniteProbabilityWeights.uniform
    (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a)).fiberLaw
      (fun z => primeCoordinateObservation q (fun j => (z j).val))

noncomputable def residuePrimeCoordinateDensity {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (f : (σ → ℤ) → ℝ) : (∀ i, σ → ZMod (q i)) → ℝ := by
  let := hne
  exact observedProductDensity (primeCoordinateReference (σ := σ) q)
    (FiniteProbabilityWeights.uniform
      (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (fun z => primeCoordinateObservation q (fun j => (z j).val)) (fun z => f (fun j => (z j).val))

noncomputable def residuePrimeCoordinateMassRatio {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) : ℝ :=
  (Fintype.card (ResiduePrimeCoordinateCell lo N M a q I x) : ℝ) /
    Fintype.card (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a) /
    productFiberMass (FiniteProbabilityWeights.pi (primeCoordinateReference (σ := σ) q)).weight I x

theorem residuePrimeCoordinateDensity_conditional {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (f : (σ → ℤ) → ℝ)
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    productConditionalMean (primeCoordinateReference (σ := σ) q) I
      (residuePrimeCoordinateDensity lo N M a hne q f) x =
      residuePrimeCoordinateMassRatio lo N M a q I x *
        (𝔼 z : ResiduePrimeCoordinateCell lo N M a q I x, f (fun j => (z.val j).val)) := by
  let := hne
  exact uniform_observedProductDensity_conditional
    (Ω := IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a)
    (primeCoordinateReference (σ := σ) q)
    (primeCoordinateReference_weight_pos q)
    (fun z => primeCoordinateObservation q (fun j => (z j).val)) (fun z => f (fun j => (z j).val)) I x

theorem residuePrimeCoordinateMassRatio_eq_count {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    residuePrimeCoordinateMassRatio lo N M a q I x =
      ((∏ i ∈ I, q i : ℕ) : ℝ) ^ Fintype.card σ *
        Fintype.card (ResiduePrimeCoordinateCell lo N M a q I x) /
        Fintype.card (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a) := by
  rw [residuePrimeCoordinateMassRatio, primeCoordinateReference_fiber, div_inv_eq_mul]
  ring

theorem residuePrimeCoordinateDensity_conditional_one {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    productConditionalMean (primeCoordinateReference (σ := σ) q) I
      (residuePrimeCoordinateDensity lo N M a hne q (fun _ => 1)) x =
      residuePrimeCoordinateMassRatio lo N M a q I x := by
  classical
  rw [residuePrimeCoordinateDensity_conditional]
  by_cases hc : Nonempty (ResiduePrimeCoordinateCell lo N M a q I x)
  · let := hc
    rw [Fintype.expect_const, mul_one]
  · have hempty : IsEmpty (ResiduePrimeCoordinateCell lo N M a q I x) := not_nonempty_iff.mp hc
    let := hempty
    simp only [residuePrimeCoordinateMassRatio, Fintype.card_of_isEmpty, Nat.cast_zero,
      zero_div, zero_mul]

theorem residuePrimeCoordinateDensity_one {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (x : ∀ i, σ → ZMod (q i)) :
    residuePrimeCoordinateDensity lo N M a hne q (fun _ => 1) x =
      (residuePrimeCoordinateLaw lo N M a hne q).weight x /
        (FiniteProbabilityWeights.pi (primeCoordinateReference (σ := σ) q)).weight x := rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem primeCoordinateMean_re {ι σ : Type*} [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ)
    (q : ι → ℕ) (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    (primeCoordinateMean f lo N q I x).re = 𝔼 z : primeCoordinateCell lo N q I x, (f z.val).re := by
  simp only [primeCoordinateMean, Fintype.expect_eq_sum_div_card, Complex.div_natCast_re, Complex.re_sum]

theorem primeCoordinateRealMean_bound {ι σ : Type*} [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (f : (σ → ℤ) → ℝ) (lo : σ → ℤ) (N : σ → ℕ)
    (q : ι → ℕ) (I : Finset ι) (x : ∀ i, σ → ZMod (q i))
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ z ∈ translatedIntegerBox lo N, |f z| ≤ C) :
    |𝔼 z : primeCoordinateCell lo N q I x, f z.val| ≤ C := by
  classical
  by_cases hne : (primeCoordinateCell lo N q I x).Nonempty
  · let : Nonempty (primeCoordinateCell lo N q I x) := hne.to_subtype
    rw [← FiniteProbabilityWeights.uniform_mean]
    apply FiniteProbabilityWeights.abs_mean_le_on_support
    intro z _
    exact hf z.val ((mem_primeCoordinateCell lo N q I x z.val).mp z.property).1
  · have hempty : primeCoordinateCell lo N q I x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [hempty, Fintype.expect_eq_sum_div_card, Fintype.card_coe, Finset.card_empty,
      Nat.cast_zero, div_zero, abs_zero]
    exact hC

theorem primeCoordinateDensity_conditional_error {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (hN : ∀ j, 0 < N j)
    (hbox : (translatedIntegerBox lo N).Nonempty) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (hcop : Pairwise (fun i j => (q i).Coprime (q j)))
    (f : (σ → ℤ) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ z ∈ translatedIntegerBox lo N, |f z| ≤ C)
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i))
    (hsmall : (∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) / N j) ≤ 1 / 2) :
    |productConditionalMean (primeCoordinateReference (σ := σ) q) I
      (primeCoordinateDensity lo N hbox q f) x - (𝔼 z : primeCoordinateCell lo N q I x, f z.val)| ≤
      (2 * ∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) / N j) * C := by
  rw [primeCoordinateDensity_conditional]
  rw [← sub_one_mul, abs_mul]
  exact mul_le_mul (primeCoordinateMassRatio_close lo N hN q hcop I x hsmall)
    (primeCoordinateRealMean_bound f lo N q I x C hC hf) (abs_nonneg _) (by positivity)

theorem primeCoordinateDensity_sectionMarginalsClose {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (hN : ∀ j, 0 < N j)
    (hbox : (translatedIntegerBox lo N).Nonempty) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) (r : ℕ) (η : ℝ)
    (hsmall : ∀ I : Finset ι, I.card ≤ r → (∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) / N j) ≤ 1 / 2)
    (herror : ∀ I : Finset ι, I.card ≤ r → 2 * (∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) / N j) ≤ η)
    (T A : Finset ι) (hAT : A ⊆ T) (hAr : A.card ≤ r) (z : ∀ i, σ → ZMod (q i)) :
    ProductMarginalsClose (primeCoordinateReference (σ := σ) q)
      (productSectionAverage (primeCoordinateReference (σ := σ) q) T A z
        (primeCoordinateDensity lo N hbox q (fun _ => 1))) η (r - A.card) := by
  apply ProductMarginalsClose.section (primeCoordinateReference (σ := σ) q)
    (primeCoordinateDensity_productMarginalsClose lo N hN hbox q hcop r η hsmall herror)
    T A hAT hAr z
  exact (Finset.prod_pos (fun i _ => primeCoordinateReference_weight_pos q i (z i))).ne'

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def normalizedResiduePrimeDensity {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (f : (σ → ℤ) → ℝ) (scale : ℝ)
    (x : ∀ i, σ → ZMod (q i)) : ℝ :=
  scale⁻¹ * residuePrimeCoordinateDensity lo N M a hne q f x

theorem normalizedResiduePrimeDensity_low_degree {ι σ : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (moduli : ι → ℕ) [∀ i, NeZero (moduli i)] (f : (σ → ℤ) → ℝ)
    (hf : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ f z ∧ f z ≤ 1)
    (scale : ℝ) (hscale : 0 < scale) {cap η P : ℝ} (hcap : 0 ≤ cap) (hinv : scale⁻¹ ≤ cap)
    {k r q : ℕ} (hkr : k ≤ r) (hq : 2 ≤ q) (heven : Even q) (hη : 0 ≤ η)
    (hrP : (r : ℝ) ≤ P) (hlog : Real.log (2 + cap) ≤ P)
    (hPq : P ≤ (q : ℝ)) (hqP : (q : ℝ) ≤ P + 2)
    (hsmall : η ≤ (1 / 2) * (((2 : ℝ) ^ (r + 1) * (2 + (Fintype.card ι : ℝ)) ^ r * (2 + cap)) ^ q)⁻¹)
    (hclose : ProductMarginalsClose (primeCoordinateReference (σ := σ) moduli)
      (residuePrimeCoordinateDensity lo N M a hne moduli (fun _ => 1)) η (r * (q + 1)))
    (hbound : ProductBoundedMarginals (primeCoordinateReference (σ := σ) moduli)
      (normalizedResiduePrimeDensity lo N M a hne moduli f scale) 1 r) :
    Real.sqrt (productANOVAEnergy (primeCoordinateReference (σ := σ) moduli)
      (Finset.univ.powersetCard k) (normalizedResiduePrimeDensity lo N M a hne moduli f scale)) ≤
      (16 * (P + 2)) ^ (2 * k) := by
  let := hne
  apply normalizedObservedDensity_low_degree (primeCoordinateReference (σ := σ) moduli)
    (FiniteProbabilityWeights.uniform
      (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (fun z => primeCoordinateObservation moduli (fun j => (z j).val))
    (fun z => f (fun j => (z j).val)) _ scale hscale hcap hinv hkr hq heven hη
    hrP hlog hPq hqP hsmall hclose hbound
  intro z
  apply hf
  apply (mem_translatedIntegerBox lo N _).mpr
  intro j
  exact Finset.mem_Ico.mp ((Finset.mem_filter.mp (z j).property).1)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
  (hne : Nonempty (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a))
  (q : ι → ℕ) [∀ i, NeZero (q i)]

theorem residuePrimeCoordinateMassRatio_close_of_marginals {eta : ℝ} {A : ℕ}
    (hclose : ProductMarginalsClose (primeCoordinateReference (σ := σ) q)
      (residuePrimeCoordinateDensity lo N M a hne q (fun _ => 1)) eta A)
    (K : Finset ι) (hK : K.card ≤ A) (base : ∀ i, σ → ZMod (q i)) :
    |residuePrimeCoordinateMassRatio lo N M a q K base - 1| ≤ eta := by
  have h := hclose K hK base
    (Finset.prod_pos (fun i _ => primeCoordinateReference_weight_pos q i (base i))).ne'
  rwa [residuePrimeCoordinateDensity_conditional_one] at h

theorem residuePrimeCoordinateCell_nonempty_of_marginals {eta : ℝ} {A : ℕ}
    (hclose : ProductMarginalsClose (primeCoordinateReference (σ := σ) q)
      (residuePrimeCoordinateDensity lo N M a hne q (fun _ => 1)) eta A)
    (heta : eta < 1) (K : Finset ι) (hK : K.card ≤ A) (base : ∀ i, σ → ZMod (q i)) :
    Nonempty (ResiduePrimeCoordinateCell lo N M a q K base) := by
  classical
  by_contra hempty
  let : IsEmpty (ResiduePrimeCoordinateCell lo N M a q K base) := not_nonempty_iff.mp hempty
  have h := residuePrimeCoordinateMassRatio_close_of_marginals lo N M a hne q hclose K hK base
  simp only [residuePrimeCoordinateMassRatio, Fintype.card_of_isEmpty, Nat.cast_zero,
    zero_div, zero_sub, abs_neg, abs_one] at h
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem residuePrimeCoordinateMassRatio_affine {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hM : 0 < M) (hcop : ∀ i, M.Coprime (q i))
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    residuePrimeCoordinateMassRatio lo N M a q I
      (fun i => affineResidueCoordinateEquiv M (q i) a (hcop i) (x i)) =
    primeCoordinateMassRatio (fun j => residueIndexLower (lo j) M (a j))
      (fun j => residueIndexLength (lo j) (lo j + N j) M (a j)) q I x := by
  have hc := Fintype.card_congr (residuePrimeCoordinateCellEquiv lo N M a q hM hcop I x)
  have hb := Fintype.card_congr (integerResidueBoxEquiv lo (fun j => lo j + N j)
    (fun _ => (M : ℤ)) a (fun _ => Nat.cast_pos.mpr hM))
  rw [Fintype.card_coe] at hc hb
  rw [residuePrimeCoordinateMassRatio_eq_count, primeCoordinateMassRatio_eq_count, ← hc, ← hb]

theorem residuePrimeCoordinateMassRatio_close {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hM : 0 < M) (hcop : ∀ i, M.Coprime (q i))
    (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i))
    (hsmall : (∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) /
      residueIndexLength (lo j) (lo j + N j) M (a j)) ≤ 1 / 2) :
    |residuePrimeCoordinateMassRatio lo N M a q I x - 1| ≤
      2 * ∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) /
        residueIndexLength (lo j) (lo j + N j) M (a j) := by
  let inv : ∀ i, σ → ZMod (q i) :=
    fun i => (affineResidueCoordinateEquiv M (q i) a (hcop i)).symm (x i)
  have hx : (fun i => affineResidueCoordinateEquiv M (q i) a (hcop i) (inv i)) = x := by
    funext i
    exact Equiv.apply_symm_apply _ _
  have hlength := integerResidueBox_lengths_pos lo (fun j => lo j + N j)
    (fun _ => (M : ℤ)) a (fun _ => Nat.cast_pos.mpr hM) hne
  rw [← hx, residuePrimeCoordinateMassRatio_affine lo N M a q hM hcop I inv]
  exact primeCoordinateMassRatio_close _ _ hlength q hpair I inv hsmall

theorem residuePrimeCoordinateCell_nonempty_of_small {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hM : 0 < M) (hcop : ∀ i, M.Coprime (q i))
    (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i))
    (hsmall : (∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) /
      residueIndexLength (lo j) (lo j + N j) M (a j)) < 1 / 2) :
    Nonempty (ResiduePrimeCoordinateCell lo N M a q I x) := by
  classical
  by_contra hc
  let : IsEmpty (ResiduePrimeCoordinateCell lo N M a q I x) := not_nonempty_iff.mp hc
  have he := residuePrimeCoordinateMassRatio_close lo N M a hne q hM hcop hpair I x hsmall.le
  simp only [residuePrimeCoordinateMassRatio, Fintype.card_of_isEmpty, Nat.cast_zero,
    zero_div, zero_sub, abs_neg, abs_one] at he
  linarith

theorem residuePrimeCoordinateDensity_productMarginalsClose {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hM : 0 < M) (hcop : ∀ i, M.Coprime (q i))
    (hpair : Pairwise (fun i j => (q i).Coprime (q j))) (r : ℕ) (η : ℝ)
    (hsmall : ∀ I : Finset ι, I.card ≤ r → (∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) /
      residueIndexLength (lo j) (lo j + N j) M (a j)) ≤ 1 / 2)
    (herror : ∀ I : Finset ι, I.card ≤ r → 2 * (∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) /
      residueIndexLength (lo j) (lo j + N j) M (a j)) ≤ η) :
    ProductMarginalsClose (primeCoordinateReference (σ := σ) q)
      (residuePrimeCoordinateDensity lo N M a hne q (fun _ => 1)) η r := by
  intro I hI x _
  rw [residuePrimeCoordinateDensity_conditional_one]
  exact (residuePrimeCoordinateMassRatio_close lo N M a hne q hM hcop hpair I x
    (hsmall I hI)).trans (herror I hI)

theorem residuePrimeCoordinateDensity_sectionMarginalsClose {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hM : 0 < M) (hcop : ∀ i, M.Coprime (q i))
    (hpair : Pairwise (fun i j => (q i).Coprime (q j))) (r : ℕ) (η : ℝ)
    (hsmall : ∀ I : Finset ι, I.card ≤ r → (∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) /
      residueIndexLength (lo j) (lo j + N j) M (a j)) ≤ 1 / 2)
    (herror : ∀ I : Finset ι, I.card ≤ r → 2 * (∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) /
      residueIndexLength (lo j) (lo j + N j) M (a j)) ≤ η)
    (T A : Finset ι) (hAT : A ⊆ T) (hAr : A.card ≤ r) (z : ∀ i, σ → ZMod (q i)) :
    ProductMarginalsClose (primeCoordinateReference (σ := σ) q)
      (productSectionAverage (primeCoordinateReference (σ := σ) q) T A z
        (residuePrimeCoordinateDensity lo N M a hne q (fun _ => 1))) η (r - A.card) := by
  apply ProductMarginalsClose.section (primeCoordinateReference (σ := σ) q)
    (residuePrimeCoordinateDensity_productMarginalsClose lo N M a hne q hM hcop hpair r η hsmall herror)
    T A hAT hAr z
  exact (Finset.prod_pos (fun i _ => primeCoordinateReference_weight_pos q i (z i))).ne'

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem residuePrimeCoordinateMean_re {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ)
    (M : ℕ) (a : σ → ℤ) (q : ι → ℕ) (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) :
    (residuePrimeCoordinateMean f lo N M a q I x).re =
      𝔼 z : ResiduePrimeCoordinateCell lo N M a q I x, (f (fun j => (z.val j).val)).re := by
  simp only [residuePrimeCoordinateMean, Fintype.expect_eq_sum_div_card,
    Complex.div_natCast_re, Complex.re_sum]
  congr 3 <;> exact Subsingleton.elim _ _

theorem residuePrimeCoordinateRealMean_bound {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (f : (σ → ℤ) → ℝ) (lo : σ → ℤ) (N : σ → ℕ)
    (M : ℕ) (a : σ → ℤ) (q : ι → ℕ) (I : Finset ι) (x : ∀ i, σ → ZMod (q i))
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ z ∈ translatedIntegerBox lo N, |f z| ≤ C) :
    |𝔼 z : ResiduePrimeCoordinateCell lo N M a q I x, f (fun j => (z.val j).val)| ≤ C := by
  classical
  by_cases hne : Nonempty (ResiduePrimeCoordinateCell lo N M a q I x)
  · let := hne
    rw [← FiniteProbabilityWeights.uniform_mean]
    apply FiniteProbabilityWeights.abs_mean_le_on_support
    intro z _
    apply hf
    apply (mem_translatedIntegerBox lo N _).mpr
    intro j
    exact Finset.mem_Ico.mp ((Finset.mem_filter.mp (z.val j).property).1)
  · let : IsEmpty (ResiduePrimeCoordinateCell lo N M a q I x) := not_nonempty_iff.mp hne
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_of_isEmpty, Nat.cast_zero,
      div_zero, abs_zero]
    exact hC

theorem residuePrimeCoordinateDensity_conditional_error {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hM : 0 < M) (hcop : ∀ i, M.Coprime (q i))
    (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (f : (σ → ℤ) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ z ∈ translatedIntegerBox lo N, |f z| ≤ C)
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i))
    (hsmall : (∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) /
      residueIndexLength (lo j) (lo j + N j) M (a j)) ≤ 1 / 2) :
    |productConditionalMean (primeCoordinateReference (σ := σ) q) I
      (residuePrimeCoordinateDensity lo N M a hne q f) x -
        (𝔼 z : ResiduePrimeCoordinateCell lo N M a q I x, f (fun j => (z.val j).val))| ≤
      (2 * ∑ j, ((∏ i ∈ I, q i : ℕ) : ℝ) /
        residueIndexLength (lo j) (lo j + N j) M (a j)) * C := by
  rw [residuePrimeCoordinateDensity_conditional, ← sub_one_mul, abs_mul]
  exact mul_le_mul (residuePrimeCoordinateMassRatio_close lo N M a hne q hM hcop hpair I x hsmall)
    (residuePrimeCoordinateRealMean_bound f lo N M a q I x C hC hf) (abs_nonneg _) (by positivity)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueSliceUpperFailure
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def affineStabilityTolerance (T : ℝ) : ℝ := Real.exp (-(T + 4))

noncomputable def affineIncrementTolerance (L T : ℝ) : ℝ := Real.exp (-(L + T + 4))

theorem affineComparisonTolerance_bounds {L T level : ℝ}
    (hT : 0 ≤ T) (hlower : Real.exp (-L) ≤ level) :
    0 < Real.exp (-T) ∧ Real.exp (-T) ≤ 1 ∧
    (Real.exp (-T))⁻¹ ≤ Real.exp T ∧ 0 < level ∧
    0 < affineStabilityTolerance T ∧ affineStabilityTolerance T ≤ Real.exp (-T) / 8 ∧
    0 < affineIncrementTolerance L T ∧ affineIncrementTolerance L T ≤ level * Real.exp (-T) / 8 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith), ?_,
    (Real.exp_pos _).trans_le hlower, Real.exp_pos _, ?_, Real.exp_pos _, ?_⟩
  · simp only [Real.exp_neg, inv_inv, le_refl]
  · exact exp_neg_le_exp_neg_div_eight le_rfl
  · calc
      affineIncrementTolerance L T ≤ Real.exp (-(L + T)) / 8 := exp_neg_le_exp_neg_div_eight le_rfl
      _ ≤ level * Real.exp (-T) / 8 := by
        rw [neg_add, Real.exp_add]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlower (Real.exp_pos _).le) (by norm_num)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem modEq_nat_lcm_iff (m n : ℕ) (a b : ℤ) :
    a ≡ b [ZMOD (m.lcm n : ℤ)] ↔ a ≡ b [ZMOD (m : ℤ)] ∧ a ≡ b [ZMOD (n : ℤ)] := by
  constructor
  · intro h
    exact ⟨h.of_dvd (by exact_mod_cast Nat.dvd_lcm_left m n),
      h.of_dvd (by exact_mod_cast Nat.dvd_lcm_right m n)⟩
  · rintro ⟨hm, hn⟩
    exact Int.modEq_iff_dvd.mpr (Int.coe_lcm_dvd hm.dvd hn.dvd)

theorem residuePrimeCoordinate_constraints_lcm {ι σ : Type*} [DecidableEq ι]
    (M : ℕ) (a u z : σ → ℤ) (q : ι → ℕ)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j)))
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i))
    (huM : ∀ j, u j ≡ a j [ZMOD (M : ℤ)])
    (hux : ∀ i ∈ I, (fun j => (u j : ZMod (q i))) = x i) :
    ((∀ j, z j ≡ a j [ZMOD (M : ℤ)]) ∧
      (∀ i ∈ I, (fun j => (z j : ZMod (q i))) = x i)) ↔
    ∀ j, z j ≡ u j [ZMOD (M.lcm (∏ i ∈ I, q i) : ℤ)] := by
  constructor
  · rintro ⟨hzM, hzx⟩ j
    apply (modEq_nat_lcm_iff M (∏ i ∈ I, q i) (z j) (u j)).mpr
    refine ⟨(hzM j).trans (huM j).symm, ?_⟩
    apply (modEq_selected_prod_iff q hcop I (z j) (u j)).mpr
    intro i hi
    apply (ZMod.intCast_eq_intCast_iff (z j) (u j) (q i)).mp
    exact congrFun ((hzx i hi).trans (hux i hi).symm) j
  · intro hz
    have hparts := fun j => (modEq_nat_lcm_iff M (∏ i ∈ I, q i) (z j) (u j)).mp (hz j)
    refine ⟨fun j => (hparts j).1.trans (huM j), ?_⟩
    intro i hi
    calc
      (fun j => (z j : ZMod (q i))) = (fun j => (u j : ZMod (q i))) := by
        funext j
        exact (ZMod.intCast_eq_intCast_iff (z j) (u j) (q i)).mpr
          ((modEq_selected_prod_iff q hcop I (z j) (u j)).mp (hparts j).2 i hi)
      _ = x i := hux i hi

noncomputable def residuePrimeCoordinateCell_lcmEquiv {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j)))
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) (u : ResiduePrimeCoordinateCell lo N M a q I x) :
    ResiduePrimeCoordinateCell lo N M a q I x ≃
      IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M.lcm (∏ i ∈ I, q i) : ℤ))
        (fun j => (u.val j).val) := by
  let uv := fun j => (u.val j).val
  have huM : ∀ j, uv j ≡ a j [ZMOD (M : ℤ)] :=
    fun j => (Finset.mem_filter.mp (u.val j).property).2
  have hc := fun z => residuePrimeCoordinate_constraints_lcm M a uv z q hcop I x huM u.property
  exact {
    toFun := fun z j => ⟨(z.val j).val, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (z.val j).property).1,
        (hc _).mp ⟨fun k => (Finset.mem_filter.mp (z.val k).property).2, z.property⟩ j⟩⟩
    invFun := fun z => ⟨fun j => ⟨(z j).val, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (z j).property).1,
        ((hc _).mpr (fun k => (Finset.mem_filter.mp (z k).property).2)).1 j⟩⟩,
      ((hc _).mpr (fun k => (Finset.mem_filter.mp (z k).property).2)).2⟩
    left_inv := fun z => by apply Subtype.ext; funext j; apply Subtype.ext; rfl
    right_inv := fun z => by funext j; apply Subtype.ext; rfl }

theorem residuePrimeCoordinateMean_lcm {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j)))
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) (u : ResiduePrimeCoordinateCell lo N M a q I x) :
    residuePrimeCoordinateMean f lo N M a q I x =
      physicalResidueMean f lo N (M.lcm (∏ i ∈ I, q i)) (fun j => (u.val j).val) := by
  classical
  exact Fintype.expect_equiv (residuePrimeCoordinateCell_lcmEquiv lo N M a q hcop I x u)
    _ _ (fun _ => rfl)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem primeCoordinateProduct_le_exp {ι : Type*} [DecidableEq ι]
    (q : ι → ℕ) (I : Finset ι) (p : ℝ) (hq : ∀ i, (q i : ℝ) ≤ Real.exp p) :
    ((∏ i ∈ I, q i : ℕ) : ℝ) ≤ Real.exp (p * I.card) := by
  rw [Nat.cast_prod]
  calc
    (∏ i ∈ I, (q i : ℝ)) ≤ ∏ _i ∈ I, Real.exp p :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hq i)
    _ = Real.exp ((I.card : ℝ) * p) := by rw [Finset.prod_const, Real.exp_nat_mul]
    _ = Real.exp (p * I.card) := by rw [mul_comm]

theorem residuePrimeModulus_le_exp {ι : Type*} [DecidableEq ι]
    (q : ι → ℕ) (hqpos : ∀ i, 0 < q i) (I : Finset ι) (M : ℕ) (hM : 0 < M)
    (A B D : ℝ) (hB : 0 ≤ B) (hmodulus : (M : ℝ) ≤ Real.exp A)
    (hq : ∀ i, (q i : ℝ) ≤ Real.exp B) (hcard : (I.card : ℝ) ≤ D) :
    ((M.lcm (∏ i ∈ I, q i) : ℕ) : ℝ) ≤ Real.exp (A + B * D) := by
  have hp := primeCoordinateProduct_le_exp q I B hq
  have hp' := hp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcard hB))
  have hprodpos : 0 < ∏ i ∈ I, q i := Finset.prod_pos (fun i _ => hqpos i)
  have hlcm : ((M.lcm (∏ i ∈ I, q i) : ℕ) : ℝ) ≤ (M : ℝ) * ((∏ i ∈ I, q i : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hM hprodpos) (Nat.lcm_dvd_mul M _)
  calc
    _ ≤ (M : ℝ) * ((∏ i ∈ I, q i : ℕ) : ℝ) := hlcm
    _ ≤ Real.exp A * Real.exp (B * D) := mul_le_mul hmodulus hp' (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (A + B * D) := (Real.exp_add _ _).symm

theorem residuePrimeCell_log_cost {ι σ : Type*} [DecidableEq ι]
    (H N : σ → ℕ) (lo u : σ → ℤ) (M : ℕ) (hM : 0 < M)
    (q : ι → ℕ) (hqpos : ∀ i, 0 < q i) (I : Finset ι) (A B C D : ℝ)
    (hB : 0 ≤ B) (hmodulus : (M : ℝ) ≤ Real.exp A) (hq : ∀ i, (q i : ℝ) ≤ Real.exp B)
    (hcard : (I.card : ℝ) ≤ D) (hwidth : ∀ j, Real.exp (-C) * (H j : ℝ) ≤ (N j : ℝ))
    (hlarge : ∀ j, Real.exp (C + (A + B * D) + 2) ≤ (H j : ℝ)) :
    ResidueSliceLogCostLE H lo N (M.lcm (∏ i ∈ I, q i)) u (C + (A + B * D) + 2) := by
  have hpositive : 0 < M.lcm (∏ i ∈ I, q i) := by
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero hM.ne' (Finset.prod_pos (fun i _ => hqpos i)).ne')
  apply residueSliceLogCostLE_of_bounds H N lo u _ C (A + B * D) hpositive
    (residuePrimeModulus_le_exp q hqpos I M hM A B D hB hmodulus hq hcard) hwidth
  intro j
  calc
    Real.exp (A + B * D + 2) = Real.exp (-C) * Real.exp (C + (A + B * D) + 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-C) * (H j : ℝ) := mul_le_mul_of_nonneg_left (hlarge j) (Real.exp_pos _).le
    _ ≤ (N j : ℝ) := hwidth j

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def residuePrimeCoordinateOutsideEquiv {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j)))
    (K : Finset ι) (base : ∀ i, σ → ZMod (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (S : Finset {i // i ∉ K}) (x : ∀ i, σ → ZMod (q i)) (hx : ∀ i ∈ K, x i = base i) :
    ResiduePrimeCoordinateCell lo N M a q (K ∪ S.image Subtype.val) x ≃
      ResiduePrimeCoordinateCell lo N (M.lcm (∏ i ∈ K, q i)) (fun j => (u.val j).val)
        (fun i : {i // i ∉ K} => q i.val) S (fun i => x i.val) := by
  let uv := fun j => (u.val j).val
  have huM : ∀ j, uv j ≡ a j [ZMOD (M : ℤ)] :=
    fun j => (Finset.mem_filter.mp (u.val j).property).2
  have hux : ∀ i ∈ K, (fun j => (uv j : ZMod (q i))) = x i :=
    fun i hi => (u.property i hi).trans (hx i hi).symm
  have hc := fun z => residuePrimeCoordinate_constraints_lcm M a uv z q hcop K x huM hux
  exact {
    toFun := fun z => ⟨fun j => ⟨(z.val j).val, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (z.val j).property).1,
        (hc _).mp ⟨fun k => (Finset.mem_filter.mp (z.val k).property).2,
          fun i hi => z.property i (Finset.mem_union_left _ hi)⟩ j⟩⟩,
      fun i hi => z.property i.val (Finset.mem_union_right K (Finset.mem_image.mpr ⟨i, hi, rfl⟩))⟩
    invFun := fun z => ⟨fun j => ⟨(z.val j).val, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (z.val j).property).1,
        ((hc _).mpr (fun k => (Finset.mem_filter.mp (z.val k).property).2)).1 j⟩⟩, by
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact ((hc _).mpr (fun k => (Finset.mem_filter.mp (z.val k).property).2)).2 i hi
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact z.property j hj⟩
    left_inv := fun z => by apply Subtype.ext; funext j; apply Subtype.ext; rfl
    right_inv := fun z => by apply Subtype.ext; funext j; apply Subtype.ext; rfl }

theorem residuePrimeCoordinateMean_outside {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j)))
    (K : Finset ι) (base : ∀ i, σ → ZMod (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (S : Finset {i // i ∉ K}) (x : ∀ i, σ → ZMod (q i)) (hx : ∀ i ∈ K, x i = base i) :
    residuePrimeCoordinateMean f lo N M a q (K ∪ S.image Subtype.val) x =
      residuePrimeCoordinateMean f lo N (M.lcm (∏ i ∈ K, q i)) (fun j => (u.val j).val)
        (fun i : {i // i ∉ K} => q i.val) S (fun i => x i.val) := by
  classical
  exact Fintype.expect_equiv (residuePrimeCoordinateOutsideEquiv lo N M a q hcop K base u S x hx)
    _ _ (fun _ => rfl)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def ResidueSliceUpperComparison {σ : Type*} [Fintype σ] [DecidableEq σ]
    (h g : (σ → ℤ) → ℂ) (parent : σ → ℤ) (H : σ → ℕ) (P level ε : ℝ) : Prop :=
  ∀ (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (u : σ → ℤ), 0 < M →
    PhysicalSubbox parent H lo N → ResidueSliceLogCostLE H lo N M u P →
    (physicalResidueMean h lo N M u).re ≤ level * (physicalResidueMean g lo N M u).re + ε

theorem ResidueSliceUpperComparison.on_prime_cell {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {parent lo a : σ → ℤ} {H N : σ → ℕ} {P level ε : ℝ}
    (hupper : ResidueSliceUpperComparison h g parent H P level ε)
    (hbox : PhysicalSubbox parent H lo N) (M : ℕ) (hM : 0 < M)
    (q : ι → ℕ) (hqpos : ∀ i, 0 < q i) (hcop : Pairwise (fun i j => (q i).Coprime (q j)))
    (I : Finset ι) (x : ∀ i, σ → ZMod (q i))
    (hcost : ∀ u : σ → ℤ, ResidueSliceLogCostLE H lo N (M.lcm (∏ i ∈ I, q i)) u P)
    (hne : Nonempty (ResiduePrimeCoordinateCell lo N M a q I x)) :
    (residuePrimeCoordinateMean h lo N M a q I x).re ≤
      level * (residuePrimeCoordinateMean g lo N M a q I x).re + ε := by
  obtain ⟨u⟩ := hne
  have hpositive : 0 < M.lcm (∏ i ∈ I, q i) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero hM.ne' (Finset.prod_pos (fun i _ => hqpos i)).ne')
  have hslice := hupper lo N _ (fun j => (u.val j).val) hpositive hbox (hcost _)
  rw [residuePrimeCoordinateMean_lcm h lo N M a q hcop I x u,
    residuePrimeCoordinateMean_lcm g lo N M a q hcop I x u]
  exact hslice

theorem ResiduePrimeCoordinateStable.refinement_upper_bound {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
    {r : ℕ} {δ level ε : ℝ} {I : Finset ι} {x : ∀ i, σ → ZMod (q i)}
    (hstable : ResiduePrimeCoordinateStable g lo N M a q r δ I x) (hlevel : 0 ≤ level)
    (J : Finset ι) (hIJ : Disjoint I J) (hJ : J.card ≤ r)
    (y : ∀ i, σ → ZMod (q i)) (hxy : ∀ i ∈ I, y i = x i)
    (hne : Nonempty (ResiduePrimeCoordinateCell lo N M a q (I ∪ J) y))
    (hupper : (residuePrimeCoordinateMean h lo N M a q (I ∪ J) y).re ≤
      level * (residuePrimeCoordinateMean g lo N M a q (I ∪ J) y).re + ε) :
    (residuePrimeCoordinateMean h lo N M a q (I ∪ J) y).re ≤
      level * (residuePrimeCoordinateMean g lo N M a q I x).re + ε + level * δ := by
  have hs := hstable J hIJ hJ y hxy hne
  have hr := (Complex.abs_re_le_norm (residuePrimeCoordinateMean g lo N M a q I x -
    residuePrimeCoordinateMean g lo N M a q (I ∪ J) y)).trans hs
  rw [Complex.sub_re] at hr
  have hmean : (residuePrimeCoordinateMean g lo N M a q (I ∪ J) y).re ≤
      (residuePrimeCoordinateMean g lo N M a q I x).re + δ := by
    have hh := (abs_le.mp hr).1
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hmean hlevel
  nlinarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem ResiduePrimeCoordinateStable.of_outside {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j)))
    (K : Finset ι) (base : ∀ i, σ → ZMod (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (r : ℕ) (δ : ℝ) (S : Finset {i // i ∉ K})
    (x : ∀ i, σ → ZMod (q i)) (hx : ∀ i ∈ K, x i = base i)
    (hstable : ResiduePrimeCoordinateStable f lo N (M.lcm (∏ i ∈ K, q i))
      (fun j => (u.val j).val) (fun i : {i // i ∉ K} => q i.val) r δ S (fun i => x i.val)) :
    ResiduePrimeCoordinateStable f lo N M a q r δ (K ∪ S.image Subtype.val) x := by
  classical
  intro J hdisjoint hcard y hagree hnonempty
  let J' : Finset {i // i ∉ K} := J.subtype (fun i => i ∉ K)
  have hout : ∀ i ∈ J, i ∉ K := by
    intro i hi hK
    exact Finset.disjoint_left.mp hdisjoint (Finset.mem_union_left _ hK) hi
  have himage : J'.image Subtype.val = J := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_subtype.mp hj
    · intro hi
      exact Finset.mem_image.mpr ⟨⟨i, hout i hi⟩, Finset.mem_subtype.mpr hi, rfl⟩
  have hcard' : J'.card ≤ r := by
    have heq : J'.card = J.card := by
      rw [← himage, Finset.card_image_of_injective J' Subtype.val_injective]
    exact heq ▸ hcard
  have hdisjoint' : Disjoint S J' := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Finset.disjoint_left.mp hdisjoint
      (Finset.mem_union_right K (Finset.mem_image.mpr ⟨i, hi, rfl⟩)) (Finset.mem_subtype.mp hj)
  have hbasey : ∀ i ∈ K, y i = base i :=
    fun i hi => (hagree i (Finset.mem_union_left _ hi)).trans (hx i hi)
  have hunion : (K ∪ S.image Subtype.val) ∪ J = K ∪ (S ∪ J').image Subtype.val := by
    rw [Finset.image_union, himage, Finset.union_assoc]
  have hnonempty' : Nonempty (ResiduePrimeCoordinateCell lo N (M.lcm (∏ i ∈ K, q i))
      (fun j => (u.val j).val) (fun i : {i // i ∉ K} => q i.val) (S ∪ J') (fun i => y i.val)) := by
    rw [hunion] at hnonempty
    obtain ⟨z⟩ := hnonempty
    exact ⟨residuePrimeCoordinateOutsideEquiv lo N M a q hcop K base u (S ∪ J') y hbasey z⟩
  rw [residuePrimeCoordinateMean_outside f lo N M a q hcop K base u S x hx, hunion,
    residuePrimeCoordinateMean_outside f lo N M a q hcop K base u (S ∪ J') y hbasey]
  apply hstable J' hdisjoint' hcard' (fun i => y i.val) _ hnonempty'
  intro i hi
  exact hagree i.val (Finset.mem_union_right K (Finset.mem_image.mpr ⟨i, hi, rfl⟩))

theorem ResiduePrimeCoordinateStable.lift_outside {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (f : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j)))
    (K : Finset ι) (base : ∀ i, σ → ZMod (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (r : ℕ) (δ : ℝ) (S : Finset {i // i ∉ K})
    (x : ∀ i : {i // i ∉ K}, σ → ZMod (q i.val))
    (hstable : ResiduePrimeCoordinateStable f lo N (M.lcm (∏ i ∈ K, q i))
      (fun j => (u.val j).val) (fun i : {i // i ∉ K} => q i.val) r δ S x) :
    ResiduePrimeCoordinateStable f lo N M a q r δ (K ∪ S.image Subtype.val)
      (CoordinateDecisionTree.outsideAssignment K base x) := by
  apply ResiduePrimeCoordinateStable.of_outside f lo N M a q hcop K base u r δ S
    (CoordinateDecisionTree.outsideAssignment K base x)
  · intro i hi
    simp only [CoordinateDecisionTree.outsideAssignment, hi, dite_true]
  · have heq : (fun i : {i // i ∉ K} =>
        CoordinateDecisionTree.outsideAssignment K base x i.val) = x := by
      funext i
      simp only [CoordinateDecisionTree.outsideAssignment, i.property, dite_false]
    rw [heq]
    exact hstable

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem primeCoordinate_error_le_exp {ι σ : Type*} [DecidableEq ι] [Fintype σ]
    (moduli : ι → ℕ) (L : σ → ℕ) (R : ℕ) (B C D : ℝ) (hB : 0 ≤ B)
    (hmoduli : ∀ i, (moduli i : ℝ) ≤ Real.exp B)
    (hdim : (Fintype.card σ : ℝ) ≤ Real.exp C)
    (hlength : ∀ k, Real.exp (B * R + D + C + 1) ≤ (L k : ℝ))
    (S : Finset ι) (hS : S.card ≤ R) :
    2 * (∑ k, ((∏ i ∈ S, moduli i : ℕ) : ℝ) / L k) ≤ Real.exp (-D) := by
  have hprod : ((∏ i ∈ S, moduli i : ℕ) : ℝ) ≤ Real.exp (B * R) :=
    (primeCoordinateProduct_le_exp moduli S B hmoduli).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS) hB))
  have hterm (k : σ) : ((∏ i ∈ S, moduli i : ℕ) : ℝ) / L k ≤ Real.exp (-D - C - 1) := by
    have hL : (0 : ℝ) < L k := (Real.exp_pos _).trans_le (hlength k)
    apply (div_le_iff₀ hL).mpr
    calc
      _ ≤ Real.exp (B * R) := hprod
      _ = Real.exp (-D - C - 1) * Real.exp (B * R + D + C + 1) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlength k) (Real.exp_pos _).le
  have hs := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset σ)) => hterm k)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ 2 * ((Fintype.card σ : ℝ) * Real.exp (-D - C - 1)) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ Real.exp 1 * (Real.exp C * Real.exp (-D - C - 1)) :=
      mul_le_mul htwo (mul_le_mul_of_nonneg_right hdim (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-D) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

theorem residuePrimeDensity_close_of_lengths {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a))
    (moduli : ι → ℕ) [∀ i, NeZero (moduli i)] (hM : 0 < M)
    (hcop : ∀ i, M.Coprime (moduli i)) (hpair : Pairwise (fun i l => (moduli i).Coprime (moduli l)))
    (R : ℕ) (B C D η : ℝ) (hB : 0 ≤ B) (hη : η ≤ 1) (herror : Real.exp (-D) ≤ η)
    (hmoduli : ∀ i, (moduli i : ℝ) ≤ Real.exp B) (hdim : (Fintype.card σ : ℝ) ≤ Real.exp C)
    (hlength : ∀ k, Real.exp (B * R + D + C + 1) ≤
      (residueIndexLength (lo k) (lo k + N k) M (a k) : ℝ)) :
    ProductMarginalsClose (primeCoordinateReference (σ := σ) moduli)
      (residuePrimeCoordinateDensity lo N M a hne moduli (fun _ => 1)) η R := by
  have herr (S : Finset ι) (hS : S.card ≤ R) :=
    (primeCoordinate_error_le_exp moduli (fun k => residueIndexLength (lo k) (lo k + N k) M (a k))
      R B C D hB hmoduli hdim hlength S hS).trans herror
  apply residuePrimeCoordinateDensity_productMarginalsClose lo N M a hne moduli hM hcop hpair R η
  · intro S hS
    have he := herr S hS
    linarith
  · exact herr

end Erdos3

end

section

namespace Erdos3

theorem ResidueSliceUpperComparison.restrict_budget_and_error {I : Type*}
    [Fintype I] [DecidableEq I] {h g : (I → ℤ) → ℂ} {lo : I → ℤ} {N : I → ℕ}
    {originalBudget referenceBudget level originalError referenceError : ℝ}
    (hupper : ResidueSliceUpperComparison h g lo N originalBudget level originalError)
    (hbudget : referenceBudget ≤ originalBudget) (herror : originalError ≤ referenceError) :
    ResidueSliceUpperComparison h g lo N referenceBudget level referenceError := by
  intro cellLo cellN M a hM hsub hcost
  exact (hupper cellLo cellN M a hM hsub (hcost.mono hbudget)).trans (by linarith)

theorem ResidueSliceUpperComparison.from_exponential_budget {I : Type*}
    [Fintype I] [DecidableEq I] {h g : (I → ℤ) → ℂ} {lo : I → ℤ} {N : I → ℕ}
    {originalBudget referenceBudget level densityLog tail : ℝ}
    (hupper : ResidueSliceUpperComparison h g lo N originalBudget level (Real.exp (-originalBudget)))
    (hbudget : referenceBudget ≤ originalBudget) (hprecision : densityLog + tail + 4 ≤ originalBudget) :
    ResidueSliceUpperComparison h g lo N referenceBudget level (affineIncrementTolerance densityLog tail) := by
  exact hupper.restrict_budget_and_error hbudget (Real.exp_le_exp.mpr (by linarith))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem not_residueSliceUpperComparison_iff_exists_residue_slice
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {parent : σ → ℤ} {H : σ → ℕ} {P level ε : ℝ} :
    ¬ ResidueSliceUpperComparison h g parent H P level ε ↔
      ∃ (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (u : σ → ℤ),
        0 < M ∧ PhysicalSubbox parent H lo N ∧ ResidueSliceLogCostLE H lo N M u P ∧
          ε < (physicalResidueMean h lo N M u).re -
            level * (physicalResidueMean g lo N M u).re := by
  classical
  simp only [ResidueSliceUpperComparison, not_forall, not_le]
  constructor
  · rintro ⟨lo, N, M, u, hM, hbox, hcost, hscore⟩
    exact ⟨lo, N, M, u, hM, hbox, hcost, by linarith⟩
  · rintro ⟨lo, N, M, u, hM, hbox, hcost, hscore⟩
    exact ⟨lo, N, M, u, hM, hbox, hcost, by linarith⟩

theorem exists_residue_slice_of_not_upper
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {parent : σ → ℤ} {H : σ → ℕ} {P level ε : ℝ}
    (hfailure : ¬ ResidueSliceUpperComparison h g parent H P level ε) :
    ∃ (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (u : σ → ℤ),
      0 < M ∧ PhysicalSubbox parent H lo N ∧ ResidueSliceLogCostLE H lo N M u P ∧
        ε < (physicalResidueMean h lo N M u).re -
          level * (physicalResidueMean g lo N M u).re :=
  not_residueSliceUpperComparison_iff_exists_residue_slice.mp hfailure

theorem ResidueSliceLogCostLE.lengths_pos {σ : Type*}
    {H N : σ → ℕ} {lo u : σ → ℤ} {M : ℕ} {P : ℝ}
    (hcost : ResidueSliceLogCostLE H lo N M u P) (hH : ∀ j, 0 < H j) :
    ∀ j, 0 < residueIndexLength (lo j) (lo j + N j) M (u j) := by
  intro j
  have hp : (0 : ℝ) < Real.exp (-P) * (H j : ℝ) :=
    mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr (hH j))
  exact Nat.cast_pos.mp (hp.trans_le (hcost j))

theorem ResidueSliceLogCostLE.nonempty {σ : Type*}
    {H N : σ → ℕ} {lo u : σ → ℤ} {M : ℕ} {P : ℝ}
    (hcost : ResidueSliceLogCostLE H lo N M u P) (hH : ∀ j, 0 < H j) (hM : 0 < M) :
    Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) u) := by
  classical
  have hpos := hcost.lengths_pos hH
  have hne (j : σ) : Nonempty ↥(Finset.filter (fun x => x ≡ u j [ZMOD (M : ℤ)])
      (Finset.Ico (lo j) (lo j + N j))) := by
    have hj := hpos j
    rw [residueIndexLength_eq_card _ _ _ _ (Nat.cast_pos.mpr hM)] at hj
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hj
    exact ⟨⟨x, hx⟩⟩
  exact ⟨fun j => Classical.choice (hne j)⟩

theorem exists_nonempty_residue_slice_of_not_upper
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {parent : σ → ℤ} {H : σ → ℕ} {P level ε : ℝ}
    (hε : 0 ≤ ε) (hfailure : ¬ ResidueSliceUpperComparison h g parent H P level ε) :
    ∃ (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (u : σ → ℤ),
      0 < M ∧ PhysicalSubbox parent H lo N ∧ ResidueSliceLogCostLE H lo N M u P ∧
        Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) u) ∧
        (∀ j, 0 < residueIndexLength (lo j) (lo j + N j) M (u j)) ∧
        ε < (physicalResidueMean h lo N M u).re -
          level * (physicalResidueMean g lo N M u).re := by
  classical
  obtain ⟨lo, N, M, u, hM, hbox, hcost, hscore⟩ := exists_residue_slice_of_not_upper hfailure
  have hne : Nonempty (IntegerResidueBox lo (fun j => lo j + N j) (fun _ => (M : ℤ)) u) := by
    by_contra hempty
    have := not_nonempty_iff.mp hempty
    have hh : physicalResidueMean h lo N M u = 0 := by simp [physicalResidueMean]
    have hg : physicalResidueMean g lo N M u = 0 := by simp [physicalResidueMean]
    rw [hh, hg] at hscore
    simp only [Complex.zero_re, mul_zero, sub_zero] at hscore
    exact (not_lt_of_ge hε) hscore
  refine ⟨lo, N, M, u, hM, hbox, hcost, hne, ?_, hscore⟩
  exact integerResidueBox_lengths_pos _ _ _ _ (fun _ => Nat.cast_pos.mpr hM) hne

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.BoundedPrimeResidual
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι σ : Type*} (q : ι → ℕ) (I : Finset ι)
  (hpair : Pairwise (fun i j => (q i).Coprime (q j)))

noncomputable def selectedPrimeCRT :
    ZMod (∏ i : I, q i.val) ≃+* (∀ i : I, ZMod (q i.val)) :=
  ZMod.prodEquivPi (fun i : I => q i.val)
    (fun i j hij => hpair (by intro h; exact hij (Subtype.ext h)))

noncomputable def primeCoordinatesMod (m : ℕ) (hd : m ∣ ∏ i : I, q i.val) :
    (∀ i, σ → ZMod (q i)) →+ (σ → ZMod m) where
  toFun x k := (ZMod.castHom hd (ZMod m))
    ((selectedPrimeCRT q I hpair).symm (fun i : I => x i.val k))
  map_zero' := by
    ext k
    change (ZMod.castHom hd (ZMod m)) ((selectedPrimeCRT q I hpair).symm 0) = 0
    rw [map_zero, map_zero]
  map_add' := by
    intro x y
    ext k
    change (ZMod.castHom hd (ZMod m)) ((selectedPrimeCRT q I hpair).symm
      ((fun i : I => x i.val k) + (fun i : I => y i.val k))) = _
    rw [map_add, map_add]
    rfl

theorem primeCoordinatesMod_agree (m : ℕ) (hd : m ∣ ∏ i : I, q i.val)
    (x y : ∀ i, σ → ZMod (q i)) (hxy : ∀ i ∈ I, x i = y i) :
    primeCoordinatesMod q I hpair m hd x = primeCoordinatesMod q I hpair m hd y := by
  ext k
  change (ZMod.castHom hd (ZMod m)) ((selectedPrimeCRT q I hpair).symm (fun i : I => x i.val k)) =
    (ZMod.castHom hd (ZMod m)) ((selectedPrimeCRT q I hpair).symm (fun i : I => y i.val k))
  congr 2
  funext i
  exact congrFun (hxy i.val i.property) k

theorem primeCoordinatesMod_integer (m : ℕ) (hd : m ∣ ∏ i : I, q i.val) (u : σ → ℤ) :
    primeCoordinatesMod q I hpair m hd (primeCoordinateObservation q u) = (fun k => (u k : ZMod m)) := by
  ext k
  change (ZMod.castHom hd (ZMod m))
    ((selectedPrimeCRT q I hpair).symm (u k : ∀ i : I, ZMod (q i.val))) = _
  rw [map_intCast, map_intCast]

theorem primeCoordinatesMod_surjective (m : ℕ) [NeZero m] (hd : m ∣ ∏ i : I, q i.val) :
    Function.Surjective (primeCoordinatesMod (σ := σ) q I hpair m hd) := by
  intro y
  refine ⟨primeCoordinateObservation q (fun k => ((y k).val : ℤ)), ?_⟩
  rw [primeCoordinatesMod_integer]
  funext k
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def coarseResidueIndicator {ι σ : Type*}
    (q : ι → ℕ) (I : Finset ι) (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (m : ℕ) (hd : m ∣ ∏ i : I, q i.val) (r : σ → ZMod m) (x : ∀ i, σ → ZMod (q i)) : ℝ :=
  if primeCoordinatesMod q I hpair m hd x = r then 1 else 0

section

variable {ι σ : Type*} (q : ι → ℕ) (I : Finset ι)
  (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
  (m : ℕ) (hd : m ∣ ∏ i : I, q i.val) (r : σ → ZMod m)

theorem coarseResidueIndicator_depends :
    ProductDependsOn I (coarseResidueIndicator q I hpair m hd r) := by
  intro x y hxy
  unfold coarseResidueIndicator
  rw [primeCoordinatesMod_agree q I hpair m hd x y hxy]

theorem coarseResidueIndicator_abs (x : ∀ i, σ → ZMod (q i)) :
    |coarseResidueIndicator q I hpair m hd r x| = coarseResidueIndicator q I hpair m hd r x := by
  unfold coarseResidueIndicator
  split_ifs <;> norm_num

theorem coarseResidueIndicator_integer (u : σ → ℤ) :
    coarseResidueIndicator q I hpair m hd r (primeCoordinateObservation q u) =
      if (fun k => (u k : ZMod m)) = r then (1 : ℝ) else 0 := by
  simp only [coarseResidueIndicator, primeCoordinatesMod_integer]

end

theorem primeCoordinateReference_uniform {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (q : ι → ℕ) [∀ i, NeZero (q i)] :
    FiniteProbabilityWeights.pi (primeCoordinateReference (σ := σ) q) =
      FiniteProbabilityWeights.uniform (∀ i, σ → ZMod (q i)) := by
  apply FiniteProbabilityWeights.eq_of_weight_eq
  intro x
  change (∏ i, (Fintype.card (σ → ZMod (q i)) : ℝ)⁻¹) =
    (Fintype.card (∀ i, σ → ZMod (q i)) : ℝ)⁻¹
  rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib]

theorem coarseResidueIndicator_mean {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (q : ι → ℕ) [∀ i, NeZero (q i)] (I : Finset ι)
    (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (m : ℕ) [NeZero m] (hd : m ∣ ∏ i : I, q i.val) (r : σ → ZMod m) :
    (FiniteProbabilityWeights.pi (primeCoordinateReference (σ := σ) q)).mean
      (coarseResidueIndicator q I hpair m hd r) = ((m : ℝ) ^ Fintype.card σ)⁻¹ := by
  rw [primeCoordinateReference_uniform]
  have h := uniform_mean_surjective_hom_fiber (primeCoordinatesMod (σ := σ) q I hpair m hd)
    (primeCoordinatesMod_surjective q I hpair m hd) r
  convert h using 1
  · congr 1
  · simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def residueTruncationCap (ι : Type*) [Fintype ι] [DecidableEq ι]
    (b : ℕ) (eta : ℝ) : ℝ :=
  ((lowDegreeCoordinateSets ι b).card : ℝ) * (2 : ℝ) ^ b * (1 + eta)

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
  (hne : Nonempty (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a))
  (q : ι → ℕ) [∀ i, NeZero (q i)]

noncomputable def residuePhysicalTruncation (b : ℕ) (f : (σ → ℤ) → ℝ) (u : σ → ℤ) : ℝ :=
  productANOVATruncation (primeCoordinateReference (σ := σ) q) (lowDegreeCoordinateSets ι b)
    (residuePrimeCoordinateDensity lo N M a hne q f) (primeCoordinateObservation q u)

def ResiduePhysicalTruncationControl (b : ℕ) (f : (σ → ℤ) → ℝ) (eta : ℝ) : Prop :=
  let low := residuePhysicalTruncation lo N M a hne q b f
  let cap := residueTruncationCap ι b eta
  (𝔼 z : IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a,
    low (fun k => (z k).val) ^ 2) ≤ 2 + 3 * eta * cap ^ 2 ∧
  (𝔼 z : IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a,
    (f (fun k => (z k).val) - low (fun k => (z k).val)) ^ 2) ≤ 1 + eta * cap ^ 2 ∧
  ∀ (I : Finset ι), I.card ≤ b → ∀ test : (∀ i, σ → ZMod (q i)) → ℝ, ProductDependsOn I test →
    |𝔼 z : IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a,
      (f (fun k => (z k).val) - low (fun k => (z k).val)) *
        test (primeCoordinateObservation q (fun k => (z k).val))| ≤
      eta * cap * (FiniteProbabilityWeights.pi (primeCoordinateReference (σ := σ) q)).mean
        (fun x => |test x|)

theorem residuePhysicalTruncation_control (b : ℕ) (f : (σ → ℤ) → ℝ)
    (hf : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ f z ∧ f z ≤ 1) {eta : ℝ} (heta : 0 ≤ eta)
    (hclose : ProductMarginalsClose (primeCoordinateReference (σ := σ) q)
      (residuePrimeCoordinateDensity lo N M a hne q (fun _ => 1)) eta (2 * b)) :
    ResiduePhysicalTruncationControl lo N M a hne q b f eta := by
  let := hne
  let p := FiniteProbabilityWeights.uniform
    (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a)
  let F := fun z : IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a =>
    primeCoordinateObservation q (fun k => (z k).val)
  let w := fun z : IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a =>
    f (fun k => (z k).val)
  have hw (z) : 0 ≤ w z ∧ w z ≤ 1 := by
    apply hf
    apply (mem_translatedIntegerBox lo N _).mpr
    intro k
    exact Finset.mem_Ico.mp ((Finset.mem_filter.mp (z k).property).1)
  have h := observed_unit_truncation_control (primeCoordinateReference (σ := σ) q) p F
    (primeCoordinateReference_weight_pos q) (fun _ _ => 0) w hw (lowDegreeCoordinateSets ι b)
    heta (fun S hS => (mem_lowDegreeCoordinateSets ι b S).mp hS) hclose
  dsimp only [ResiduePhysicalTruncationControl]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [residuePhysicalTruncation, residueTruncationCap, residuePrimeCoordinateDensity,
      p, F, w, FiniteProbabilityWeights.uniform_mean] using h.1
  · simpa only [residuePhysicalTruncation, residueTruncationCap, residuePrimeCoordinateDensity,
      p, F, w, FiniteProbabilityWeights.uniform_mean] using h.2.1
  · intro I hI test htest
    have ht := h.2.2 I hI
      (fun S hS => (mem_lowDegreeCoordinateSets ι b S).mpr ((Finset.card_le_card hS).trans hI)) test htest
    simpa only [residuePhysicalTruncation, residueTruncationCap, residuePrimeCoordinateDensity,
      p, F, w, FiniteProbabilityWeights.uniform_mean] using ht

theorem residuePhysicalTruncation_control_of_lengths (b : ℕ) (f : (σ → ℤ) → ℝ)
    (hf : ∀ z ∈ translatedIntegerBox lo N, 0 ≤ f z ∧ f z ≤ 1)
    (hM : 0 < M) (hcop : ∀ i, M.Coprime (q i)) (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (modLog dimLog accLog eta : ℝ) (hmodLog : 0 ≤ modLog) (heta : eta ≤ 1)
    (hacc : Real.exp (-accLog) ≤ eta) (hmoduli : ∀ i, (q i : ℝ) ≤ Real.exp modLog)
    (hdim : (Fintype.card σ : ℝ) ≤ Real.exp dimLog)
    (hlength : ∀ k, Real.exp (modLog * (2 * b : ℕ) + accLog + dimLog + 1) ≤
      (residueIndexLength (lo k) (lo k + N k) M (a k) : ℝ)) :
    ResiduePhysicalTruncationControl lo N M a hne q b f eta := by
  have hclose := residuePrimeDensity_close_of_lengths lo N M a hne q hM hcop hpair
    (2 * b) modLog dimLog accLog eta hmodLog heta hacc hmoduli hdim hlength
  exact residuePhysicalTruncation_control lo N M a hne q b f hf ((Real.exp_pos _).le.trans hacc) hclose

theorem residuePhysicalTruncation_atom_error {b : ℕ} {f : (σ → ℤ) → ℝ} {eta : ℝ}
    (h : ResiduePhysicalTruncationControl lo N M a hne q b f eta)
    (I : Finset ι) (hI : I.card ≤ b) (base : ∀ i, σ → ZMod (q i)) :
    |𝔼 z : IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a,
      (f (fun k => (z k).val) - residuePhysicalTruncation lo N M a hne q b f (fun k => (z k).val)) *
        productFiberIndicator I base (primeCoordinateObservation q (fun k => (z k).val))| ≤
      eta * residueTruncationCap ι b eta * (((∏ i ∈ I, q i : ℕ) : ℝ) ^ Fintype.card σ)⁻¹ := by
  have ht := h.2.2 I hI (productFiberIndicator I base) (productFiberIndicator_depends I base)
  have hind : (fun x => |productFiberIndicator I base x|) = productFiberIndicator I base := by
    funext x
    unfold productFiberIndicator
    split_ifs <;> norm_num
  rw [hind] at ht
  change _ ≤ eta * residueTruncationCap ι b eta *
    productFiberMass (FiniteProbabilityWeights.pi (primeCoordinateReference (σ := σ) q)).weight I base at ht
  rw [primeCoordinateReference_fiber] at ht
  exact ht

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem residuePhysicalTruncation_modulus_error {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    {b : ℕ} {f : (σ → ℤ) → ℝ} {eta : ℝ}
    (h : ResiduePhysicalTruncationControl lo N M a hne q b f eta)
    (I : Finset ι) (hI : I.card ≤ b) (m : ℕ) [NeZero m]
    (hd : m ∣ ∏ i ∈ I, q i) (r : σ → ZMod m) :
    |𝔼 z : IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a,
      (f (fun k => (z k).val) - residuePhysicalTruncation lo N M a hne q b f (fun k => (z k).val)) *
        (if (fun k => ((z k).val : ZMod m)) = r then (1 : ℝ) else 0)| ≤
      eta * residueTruncationCap ι b eta * ((m : ℝ) ^ Fintype.card σ)⁻¹ := by
  have hd' : m ∣ ∏ i : I, q i.val := by simpa only [Finset.prod_coe_sort] using hd
  have ht := h.2.2 I hI (coarseResidueIndicator q I hpair m hd' r)
    (coarseResidueIndicator_depends q I hpair m hd' r)
  simp_rw [coarseResidueIndicator_integer, coarseResidueIndicator_abs] at ht
  rw [coarseResidueIndicator_mean] at ht
  convert ht using 1
  congr 3
  funext z
  split_ifs <;> rfl

theorem residuePhysicalTruncation_small_modulus_error {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a))
    (prime power : ι → ℕ) [∀ i, NeZero (prime i ^ power i)]
    (hprime : ∀ i, (prime i).Prime) (hinj : Function.Injective prime)
    {b : ℕ} {f : (σ → ℤ) → ℝ} {eta : ℝ}
    (h : ResiduePhysicalTruncationControl lo N M a hne (fun i => prime i ^ power i) b f eta)
    (m : ℕ) [NeZero m] (hm : m ∣ ∏ i, prime i ^ power i) (hmb : m ≤ 2 ^ b)
    (r : σ → ZMod m) :
    |𝔼 z : IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a,
      (f (fun k => (z k).val) - residuePhysicalTruncation lo N M a hne
        (fun i => prime i ^ power i) b f (fun k => (z k).val)) *
        (if (fun k => ((z k).val : ZMod m)) = r then (1 : ℝ) else 0)| ≤
      eta * residueTruncationCap ι b eta * ((m : ℝ) ^ Fintype.card σ)⁻¹ := by
  exact residuePhysicalTruncation_modulus_error lo N M a hne (fun i => prime i ^ power i)
    (selectedPrimePowers_pairwise_coprime prime power hprime hinj) h (periodPrimeCoordinates prime m)
    (periodPrimeCoordinates_card_le_of_le_pow prime hprime hinj (Nat.pos_of_ne_zero (NeZero.ne m)) hmb)
    m (periodPrimeCoordinates_modulus_dvd_product prime power hprime m hm) r

end Erdos3

end

section

namespace Erdos3

open scoped Classical

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

theorem residuePrimeCoordinateDensity_congr_on_box
    (lo : I → ℤ) (N : I → ℕ) (M : ℕ) (a : I → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (f g : (I → ℤ) → ℝ)
    (hfg : ∀ z ∈ translatedIntegerBox lo N, f z = g z) :
    residuePrimeCoordinateDensity lo N M a hne q f =
      residuePrimeCoordinateDensity lo N M a hne q g := by
  have heq : (fun z : IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) a =>
      f (fun i => (z i).val)) = (fun z => g (fun i => (z i).val)) := by
    funext z
    apply hfg
    apply (mem_translatedIntegerBox lo N _).mpr
    intro i
    exact Finset.mem_Ico.mp (Finset.mem_filter.mp (z i).property).1
  unfold residuePrimeCoordinateDensity
  dsimp only
  rw [heq]

theorem residuePhysicalTruncation_congr_on_box
    (lo : I → ℤ) (N : I → ℕ) (M : ℕ) (a : I → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (b : ℕ) (f g : (I → ℤ) → ℝ)
    (hfg : ∀ z ∈ translatedIntegerBox lo N, f z = g z) :
    residuePhysicalTruncation lo N M a hne q b f =
      residuePhysicalTruncation lo N M a hne q b g := by
  funext x
  unfold residuePhysicalTruncation
  rw [residuePrimeCoordinateDensity_congr_on_box lo N M a hne q f g hfg]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem boundedPrimePhysicalTruncation_modulus_error {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Q : ℕ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a))
    {b : ℕ} {f : (σ → ℤ) → ℝ} {eta : ℝ} (hQb : Q ≤ 2 ^ b)
    (h : ResiduePhysicalTruncationControl lo N M a hne (boundedPrimePower Q) b f eta)
    (m : ℕ) [NeZero m] (hmQ : m ≤ Q) (r : σ → ZMod m) :
    |𝔼 z : IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a,
      (f (fun k => (z k).val) - residuePhysicalTruncation lo N M a hne
        (boundedPrimePower Q) b f (fun k => (z k).val)) *
        (if (fun k => ((z k).val : ZMod m)) = r then (1 : ℝ) else 0)| ≤
      eta * residueTruncationCap (BoundedPrime Q) b eta * ((m : ℝ) ^ Fintype.card σ)⁻¹ := by
  let : ∀ i : BoundedPrime Q, NeZero (boundedPrime Q i ^ boundedPrimeExponent Q i) :=
    fun i => ⟨(boundedPrimePower_pos Q i).ne'⟩
  exact residuePhysicalTruncation_small_modulus_error lo N M a hne
    (boundedPrime Q) (boundedPrimeExponent Q) (boundedPrime_prime Q) (boundedPrime_injective Q) h m
    (boundedPrimeProduct_captures (Nat.pos_of_ne_zero (NeZero.ne m)) hmQ) (hmQ.trans hQb) r

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalCellResidual
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem physical_cell_residual_energy {X A ι σ : Type*}
    [Fintype X] [Nonempty X] [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (C : X → A) (c : A) (e : X → ℝ)
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (b : ℕ) (f : (σ → ℤ) → ℝ) (eta : ℝ)
    (hcontrol : ResiduePhysicalTruncationControl lo N M a hne q b f eta)
    (E : {x // C x = c} ≃ IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a)
    (he : ∀ x : {x // C x = c}, e x.val =
      f (fun k => (E x k).val) - residuePhysicalTruncation lo N M a hne q b f (fun k => (E x k).val)) :
    finiteCellMean (FiniteProbabilityWeights.uniform X) C (fun x => e x ^ 2) c ≤
      (1 + eta * residueTruncationCap ι b eta ^ 2) * (finiteCellWeights (FiniteProbabilityWeights.uniform X) C).weight c := by
  have hmean := Fintype.expect_equiv E (fun x => e x.val ^ 2)
    (fun z => (f (fun k => (z k).val) - residuePhysicalTruncation lo N M a hne q b f
      (fun k => (z k).val)) ^ 2) (fun x => by rw [he x])
  rw [finiteCellMean_uniform_weighted, hmean]
  exact (mul_le_mul_of_nonneg_left hcontrol.2.1
    ((finiteCellWeights (FiniteProbabilityWeights.uniform X) C).nonneg c)).trans_eq (mul_comm _ _)

theorem physical_cell_residual_residue {X A ι σ : Type*}
    [Fintype X] [Nonempty X] [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (C : X → A) (c : A) (e : X → ℝ)
    (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (hne : Nonempty (IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a))
    (q : ι → ℕ) [∀ i, NeZero (q i)] (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (b : ℕ) (f : (σ → ℤ) → ℝ) (eta : ℝ)
    (hcontrol : ResiduePhysicalTruncationControl lo N M a hne q b f eta)
    (E : {x // C x = c} ≃ IntegerResidueBox lo (fun k => lo k + N k) (fun _ => (M : ℤ)) a)
    (he : ∀ x : {x // C x = c}, e x.val =
      f (fun k => (E x k).val) - residuePhysicalTruncation lo N M a hne q b f (fun k => (E x k).val))
    (J : Finset ι) (hJ : J.card ≤ b) (m : ℕ) [NeZero m] (hm : m ∣ ∏ i ∈ J, q i)
    (F : X → σ → ZMod m) (hF : ∀ x : {x // C x = c},
      F x.val = integerVectorResidue m (fun k => (E x k).val)) (r : σ → ZMod m) :
    |finiteCellResidueMean (FiniteProbabilityWeights.uniform X) C F e c r| ≤
      (finiteCellWeights (FiniteProbabilityWeights.uniform X) C).weight c *
        (eta * residueTruncationCap ι b eta / Fintype.card (σ → ZMod m)) := by
  classical
  apply uniform_cell_residue_bound
  have hmean := Fintype.expect_equiv E (fun x => if F x.val = r then e x.val else 0)
    (fun z => (f (fun k => (z k).val) - residuePhysicalTruncation lo N M a hne q b f
      (fun k => (z k).val)) * (if (fun k => ((z k).val : ZMod m)) = r then (1 : ℝ) else 0))
    (fun x => by
      rw [he x, hF x]
      change (if (fun k => ((E x k).val : ZMod m)) = r then _ else 0) = _
      split_ifs <;> simp)
  rw [hmean]
  have h := residuePhysicalTruncation_modulus_error lo N M a hne q hpair hcontrol J hJ m hm r
  simpa only [integerVectorResidue_card, Nat.cast_pow, div_eq_mul_inv] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PhysicalBoxControl
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {I ι : Type*} [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]

noncomputable def physicalBoxTruncation (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hpos : ∀ i c, 0 < (P i).length c)
    (q : ι → ℕ) [∀ j, NeZero (q j)] (b : ℕ) (f : (I → ℤ) → ℝ) (x : I → ℤ) : ℝ :=
  if hx : x ∈ translatedIntegerBox lo N then
    let c := physicalBoxCell lo N P ⟨x, hx⟩
    residuePhysicalTruncation (fun i => intervalCellLower (lo i) (P i) (c i))
      (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c) q b f x
  else 0

noncomputable def physicalBoxResidual (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hpos : ∀ i c, 0 < (P i).length c)
    (q : ι → ℕ) [∀ j, NeZero (q j)] (b : ℕ) (f : (I → ℤ) → ℝ) (x : I → ℤ) : ℝ :=
  if x ∈ translatedIntegerBox lo N then f x - physicalBoxTruncation lo N P hpos q b f x else 0

theorem physicalBoxResidual_zero_off (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hpos : ∀ i c, 0 < (P i).length c)
    (q : ι → ℕ) [∀ j, NeZero (q j)] (b : ℕ) (f : (I → ℤ) → ℝ)
    (x : I → ℤ) (hx : x ∉ translatedIntegerBox lo N) :
    physicalBoxResidual lo N P hpos q b f x = 0 := by
  simp only [physicalBoxResidual, ite_eq_right hx]

theorem physicalBoxResidual_eq_sub (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hpos : ∀ i c, 0 < (P i).length c)
    (q : ι → ℕ) [∀ j, NeZero (q j)] (b : ℕ) (f : (I → ℤ) → ℝ)
    (hf : ∀ x ∉ translatedIntegerBox lo N, f x = 0) (x : I → ℤ) :
    physicalBoxResidual lo N P hpos q b f x = f x - physicalBoxTruncation lo N P hpos q b f x := by
  by_cases hx : x ∈ translatedIntegerBox lo N
  · simp only [physicalBoxResidual, ite_eq_left hx]
  · simp only [physicalBoxResidual, physicalBoxTruncation, ite_eq_right hx, dite_eq_right hx, hf x hx, sub_zero]

theorem physicalBoxResidual_on_cell (lo : I → ℤ) (N : I → ℕ)
    (P : ∀ i, FiniteProgressionPartition (N i)) (hpos : ∀ i c, 0 < (P i).length c)
    (q : ι → ℕ) [∀ j, NeZero (q j)] (b : ℕ) (f : (I → ℤ) → ℝ)
    (c : ∀ i, (P i).Label) (x : {x : translatedIntegerBox lo N // physicalBoxCell lo N P x = c}) :
    physicalBoxResidual lo N P hpos q b f x.val.val = f x.val.val -
      residuePhysicalTruncation (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c) q b f x.val.val := by
  simp only [physicalBoxResidual, ite_eq_left x.val.property,
    physicalBoxTruncation, dite_eq_left x.val.property]
  rw [x.property]

theorem physicalBoxResidual_cell_energy (lo : I → ℤ) (N : I → ℕ)
    [Nonempty (translatedIntegerBox lo N)]
    (P : ∀ i, FiniteProgressionPartition (N i)) (hstep : ∀ i c, (P i).step c = 1)
    (hpos : ∀ i c, 0 < (P i).length c) (q : ι → ℕ) [∀ j, NeZero (q j)]
    (b : ℕ) (f : (I → ℤ) → ℝ) (eta : ℝ) (c : ∀ i, (P i).Label)
    (hc : ResiduePhysicalTruncationControl (fun i => intervalCellLower (lo i) (P i) (c i))
      (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c) q b f eta) :
    finiteCellMean (FiniteProbabilityWeights.uniform (translatedIntegerBox lo N)) (physicalBoxCell lo N P)
      (fun x => physicalBoxResidual lo N P hpos q b f x.val ^ 2) c ≤
      (1 + eta * residueTruncationCap ι b eta ^ 2) *
        (finiteCellWeights (FiniteProbabilityWeights.uniform (translatedIntegerBox lo N)) (physicalBoxCell lo N P)).weight c := by
  exact physical_cell_residual_energy (physicalBoxCell lo N P) c
    (fun x => physicalBoxResidual lo N P hpos q b f x.val) _ _ 1 (fun _ => 0)
    (physicalBoxCell_nonempty lo N P hpos c) q b f eta hc (physicalBoxCellEquiv lo N P hstep hpos c)
    (physicalBoxResidual_on_cell lo N P hpos q b f c)

theorem physicalBoxResidual_energy (lo : I → ℤ) (N : I → ℕ)
    [Nonempty (translatedIntegerBox lo N)]
    (P : ∀ i, FiniteProgressionPartition (N i)) (hstep : ∀ i c, (P i).step c = 1)
    (hpos : ∀ i c, 0 < (P i).length c) (q : ι → ℕ) [∀ j, NeZero (q j)]
    (b : ℕ) (f : (I → ℤ) → ℝ) (eta : ℝ)
    (hc : ∀ c : (∀ i, (P i).Label), ResiduePhysicalTruncationControl (fun i => intervalCellLower (lo i) (P i) (c i))
      (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c) q b f eta) :
    (FiniteProbabilityWeights.uniform (translatedIntegerBox lo N)).mean
      (fun x => physicalBoxResidual lo N P hpos q b f x.val ^ 2) ≤
      1 + eta * residueTruncationCap ι b eta ^ 2 := by
  exact finite_cell_energy_aggregate (FiniteProbabilityWeights.uniform (translatedIntegerBox lo N))
    (physicalBoxCell lo N P) (fun x => physicalBoxResidual lo N P hpos q b f x.val)
    (fun c => physicalBoxResidual_cell_energy lo N P hstep hpos q b f eta c (hc c))

theorem physicalBoxResidual_cell_residue (lo : I → ℤ) (N : I → ℕ)
    [Nonempty (translatedIntegerBox lo N)]
    (P : ∀ i, FiniteProgressionPartition (N i)) (hstep : ∀ i c, (P i).step c = 1)
    (hpos : ∀ i c, 0 < (P i).length c) (q : ι → ℕ) [∀ j, NeZero (q j)]
    (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (b : ℕ) (f : (I → ℤ) → ℝ) (eta : ℝ) (c : ∀ i, (P i).Label)
    (hc : ResiduePhysicalTruncationControl (fun i => intervalCellLower (lo i) (P i) (c i))
      (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c) q b f eta)
    (J : Finset ι) (hJ : J.card ≤ b) (m : ℕ) [NeZero m] (hm : m ∣ ∏ j ∈ J, q j) (r : I → ZMod m) :
    |finiteCellResidueMean (FiniteProbabilityWeights.uniform (translatedIntegerBox lo N)) (physicalBoxCell lo N P)
      (fun x => integerVectorResidue m x.val) (fun x => physicalBoxResidual lo N P hpos q b f x.val) c r| ≤
      (finiteCellWeights (FiniteProbabilityWeights.uniform (translatedIntegerBox lo N)) (physicalBoxCell lo N P)).weight c *
        (eta * residueTruncationCap ι b eta / (m : ℝ) ^ Fintype.card I) := by
  have h := physical_cell_residual_residue (physicalBoxCell lo N P) c
    (fun x => physicalBoxResidual lo N P hpos q b f x.val) _ _ 1 (fun _ => 0)
    (physicalBoxCell_nonempty lo N P hpos c) q hpair b f eta hc (physicalBoxCellEquiv lo N P hstep hpos c)
    (physicalBoxResidual_on_cell lo N P hpos q b f c) J hJ m hm
    (fun x => integerVectorResidue m x.val) (fun _ => rfl) r
  simpa only [integerVectorResidue_card, Nat.cast_pow] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem residueIndexLength_one_zero (a : ℤ) (N : ℕ) :
    residueIndexLength a (a + N) 1 0 = N := by
  rw [residueIndexLength_eq_card a (a + N) 1 0 (by norm_num)]
  simp [Int.modEq_one]

theorem residueTruncationCap_nonneg (ι : Type*) [Fintype ι] [DecidableEq ι]
    (b : ℕ) {eta : ℝ} (heta : 0 ≤ eta) : 0 ≤ residueTruncationCap ι b eta := by
  unfold residueTruncationCap
  positivity

theorem physicalBoxResidual_control_of_lengths {I ι : Type*}
    [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
    (lo : I → ℤ) (N : I → ℕ) (P : ∀ i, FiniteProgressionPartition (N i))
    (hstep : ∀ i c, (P i).step c = 1) (hpos : ∀ i c, 0 < (P i).length c)
    (q : ι → ℕ) [∀ j, NeZero (q j)] (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (b : ℕ) (f : (I → ℤ) → ℝ) (hf : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ f x ∧ f x ≤ 1)
    (modLog dimLog accLog eta : ℝ) (hmodLog : 0 ≤ modLog) (heta : eta ≤ 1)
    (hacc : Real.exp (-accLog) ≤ eta) (hmoduli : ∀ j, (q j : ℝ) ≤ Real.exp modLog)
    (hdim : (Fintype.card I : ℝ) ≤ Real.exp dimLog)
    (hlength : ∀ i c, Real.exp (modLog * (2 * b : ℕ) + accLog + dimLog + 1) ≤ ((P i).length c : ℝ))
    (c : ∀ i, (P i).Label) :
    ResiduePhysicalTruncationControl (fun i => intervalCellLower (lo i) (P i) (c i))
      (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c) q b f eta := by
  apply residuePhysicalTruncation_control_of_lengths _ _ 1 (fun _ => 0)
    (physicalBoxCell_nonempty lo N P hpos c) q b f
    (fun x hx => hf x (physicalBoxCell_subset lo N P hstep hpos c hx))
    (by decide) (by simp) hpair modLog dimLog accLog eta hmodLog heta hacc hmoduli hdim
  intro i
  simpa only [Nat.cast_one, residueIndexLength_one_zero] using hlength i (c i)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalResidualCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem physical_box_residual_correlation {J I ι : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    (H : I → ℝ) {L C κ δ : ℝ} (Q : ℕ) (hH : ∀ i, 0 < H i)
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : ∀ j, |(t j : ℝ) / L| ≤ C) (hu : ∀ j, |(u j : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|) (hQ : affinePairModulus t u ≤ Q)
    (hmesh : ∀ i, ((u k - t k).natAbs : ℝ) * L / H i ≤ δ)
    (hsmall : (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k}) * smoothPairRowLipschitz k * δ ≤ 1 / 2)
    (origin : Option J × I → ℤ)
    (hZ : 0 < shiftedSmoothProductMass (fun z => (origin z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1))
    (lo : I → ℤ) (N : I → ℕ) [Nonempty (translatedIntegerBox lo N)]
    (hside : ∀ i, (affinePairModulus t u : ℝ) ≤ (N i : ℝ))
    (P : ∀ i, FiniteProgressionPartition (N i)) (hstep : ∀ i c, (P i).step c = 1)
    (hpos : ∀ i c, 0 < (P i).length c)
    (q : ι → ℕ) [∀ j, NeZero (q j)] (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (degree : ℕ) (f g : (I → ℤ) → ℝ) (eta ρ : ℝ) (heta : 0 ≤ eta) (hρ : 0 ≤ ρ)
    (hgrid : ∀ i c, ((P i).length c : ℝ) ≤ ρ * H i)
    (hcf : ∀ c : (∀ i, (P i).Label),
      ResiduePhysicalTruncationControl (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c) q degree f eta)
    (hcg : ∀ c : (∀ i, (P i).Label),
      ResiduePhysicalTruncationControl (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c) q degree g eta)
    (S : Finset ι) (hS : S.card ≤ degree) (hm : affinePairModulus t u ∣ ∏ j ∈ S, q j) :
    |(smoothSourceFiniteWeights (fun z => (origin z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1)
      (fun z => smoothPairCoefficientScale_pos (hH z.2) (zero_lt_one.trans_le hL) z.1) hZ).mean
      (fun z => physicalBoxResidual lo N P hpos q degree f (smoothAffineSample t z.val) *
        physicalBoxResidual lo N P hpos q degree g (smoothAffineSample u z.val))| ≤
      ((translatedIntegerBox lo N).card : ℝ) ^ 2 / (∏ i, H i ^ 2) *
        ((smoothPairKernelCap (Fintype.card I) k C κ : ℝ) * (eta * residueTruncationCap ι degree eta) ^ 2 +
          (fullSmoothPairError (Fintype.card I) k Q C κ δ +
            (smoothPairKernelLip (Fintype.card I) k C κ : ℝ) * ρ) *
              (2 : ℝ) ^ Fintype.card I * (1 + eta * residueTruncationCap ι degree eta ^ 2)) := by
  let : NeZero (affinePairModulus t u) := ⟨(affinePairModulus_pos t u k hne).ne'⟩
  let e : (I → ℤ) → ℝ := physicalBoxResidual lo N P hpos q degree f
  let d : (I → ℤ) → ℝ := physicalBoxResidual lo N P hpos q degree g
  let cell : (∀ i, (P i).Label) → (∀ i, (P i).Label) → (I → ZMod (affinePairModulus t u)) → ℝ :=
    fun c c' _ => shiftedPairLocationKernel t u k hne H L hH (zero_lt_one.trans_le hL) origin
      (fun i => intervalCellLower (lo i) (P i) (c i)) (fun i => intervalCellLower (lo i) (P i) (c' i))
  have hlen (i : I) : lo i < lo i + (N i : ℤ) := by
    have hmpos : (0 : ℝ) < affinePairModulus t u := by exact_mod_cast affinePairModulus_pos t u k hne
    have hN : 0 < N i := by exact_mod_cast hmpos.trans_le (hside i)
    exact lt_add_of_pos_right _ (by exact_mod_cast hN)
  have hw (i : I) : (affinePairModulus t u : ℝ) ≤ ((lo i + N i - lo i : ℤ) : ℝ) := by
    simpa only [add_sub_cancel_left, Int.cast_natCast] using hside i
  have hbound := box_smooth_pair_correlation
    (alpha := eta * residueTruncationCap ι degree eta) (beta := eta * residueTruncationCap ι degree eta)
    t u k hne H Q hH hL hC hκ hδ hδ1
    ht hu hgap hQ hmesh hsmall origin hZ lo (fun i => lo i + N i) lo (fun i => lo i + N i)
    hlen hlen hw hw (translatedIntegerBox lo N) (translatedIntegerBox lo N)
    (translatedIntegerBox_eq_piFinset lo N) (translatedIntegerBox_eq_piFinset lo N)
    e d (physicalBoxResidual_zero_off lo N P hpos q degree f)
    (physicalBoxResidual_zero_off lo N P hpos q degree g)
    (physicalBoxCell lo N P) (physicalBoxCell lo N P) cell
    (mul_nonneg heta (residueTruncationCap_nonneg ι degree heta))
    (smoothPairKernelCap (Fintype.card I) k C κ).coe_nonneg
    (mul_nonneg (smoothPairKernelLip (Fintype.card I) k C κ).coe_nonneg hρ)
    (fun c r => by
      simpa only [mul_div_assoc] using
        physicalBoxResidual_cell_residue lo N P hstep hpos q hpair degree f eta c (hcf c) S hS _ hm r)
    (fun c r => by
      simpa only [mul_div_assoc] using
        physicalBoxResidual_cell_residue lo N P hstep hpos q hpair degree g eta c (hcg c) S hS _ hm r)
    (fun c c' _ => shiftedPairLocationKernel_cap t u k hne H L hH (zero_lt_one.trans_le hL)
      hC hκ (ht k) (hu k) hgap origin _ _)
    (fun x y _ => physicalBox_pair_kernel_grid_error t u k hne H L hH (zero_lt_one.trans_le hL)
      hC hκ hρ (ht k) (hu k) hgap origin lo N P hstep hgrid x y)
  have he := physicalBoxResidual_energy lo N P hstep hpos q degree f eta hcf
  have hd := physicalBoxResidual_energy lo N P hstep hpos q degree g eta hcg
  have herr : 0 ≤ fullSmoothPairError (Fintype.card I) k Q C κ δ +
      (smoothPairKernelLip (Fintype.card I) k C κ : ℝ) * ρ :=
    add_nonneg (fullSmoothPairError_nonneg _ k Q C κ δ hδ)
      (mul_nonneg (NNReal.coe_nonneg _) hρ)
  apply hbound.trans
  calc
    _ ≤ ((translatedIntegerBox lo N).card : ℝ) * (translatedIntegerBox lo N).card / (∏ i, H i ^ 2) *
      ((smoothPairKernelCap (Fintype.card I) k C κ : ℝ) * (eta * residueTruncationCap ι degree eta) *
        (eta * residueTruncationCap ι degree eta) +
       (fullSmoothPairError (Fintype.card I) k Q C κ δ +
          (smoothPairKernelLip (Fintype.card I) k C κ : ℝ) * ρ) *
        ((2 : ℝ) ^ Fintype.card I / 2 * ((1 + eta * residueTruncationCap ι degree eta ^ 2) +
          (1 + eta * residueTruncationCap ι degree eta ^ 2)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ herr
      exact mul_le_mul_of_nonneg_left (add_le_add he hd) (by positivity)
    _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PhysicalGridCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem normalizedGridLength_bounds (N : ℕ) (H ρ : ℝ)
    (hlarge : 4 ≤ ρ * H) (hwhole : ρ * H ≤ 2 * (N : ℝ)) :
    0 < ⌊ρ * H / 2⌋₊ ∧ ⌊ρ * H / 2⌋₊ ≤ N ∧
      ρ * H / 4 ≤ (⌊ρ * H / 2⌋₊ : ℝ) ∧ (⌊ρ * H / 2⌋₊ : ℝ) ≤ ρ * H / 2 := by
  have hpos : 0 < ⌊ρ * H / 2⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hN : ⌊ρ * H / 2⌋₊ ≤ N := Nat.floor_le_of_le (by linarith)
  have hup : (⌊ρ * H / 2⌋₊ : ℝ) ≤ ρ * H / 2 := Nat.floor_le (by linarith)
  have hnext := Nat.lt_floor_add_one (ρ * H / 2)
  exact ⟨hpos, hN, by linarith, hup⟩

noncomputable def normalizedBoxPartitions {I : Type*} (N : I → ℕ) (H : I → ℝ) (ρ : ℝ)
    (hlarge : ∀ i, 4 ≤ ρ * H i) (hwhole : ∀ i, ρ * H i ≤ 2 * (N i : ℝ)) :
    ∀ i, FiniteProgressionPartition (N i) :=
  comparableBoxPartitions N (fun i => ⌊ρ * H i / 2⌋₊)
    (fun i => (normalizedGridLength_bounds (N i) (H i) ρ (hlarge i) (hwhole i)).1)
    (fun i => (normalizedGridLength_bounds (N i) (H i) ρ (hlarge i) (hwhole i)).2.1)

theorem normalizedBoxPartitions_step {I : Type*} (N : I → ℕ) (H : I → ℝ) (ρ : ℝ)
    (hlarge : ∀ i, 4 ≤ ρ * H i) (hwhole : ∀ i, ρ * H i ≤ 2 * (N i : ℝ))
    (i : I) (c : (normalizedBoxPartitions N H ρ hlarge hwhole i).Label) :
    (normalizedBoxPartitions N H ρ hlarge hwhole i).step c = 1 := rfl

theorem normalizedBoxPartitions_positive {I : Type*} (N : I → ℕ) (H : I → ℝ) (ρ : ℝ)
    (hlarge : ∀ i, 4 ≤ ρ * H i) (hwhole : ∀ i, ρ * H i ≤ 2 * (N i : ℝ))
    (i : I) (c : (normalizedBoxPartitions N H ρ hlarge hwhole i).Label) :
    0 < (normalizedBoxPartitions N H ρ hlarge hwhole i).length c := by
  exact (normalizedGridLength_bounds (N i) (H i) ρ (hlarge i) (hwhole i)).1.trans_le
    (comparableBoxPartitions_length N _ _ _ i c).1

theorem normalizedBoxPartitions_lengths {I : Type*} (N : I → ℕ) (H : I → ℝ) (ρ : ℝ)
    (hlarge : ∀ i, 4 ≤ ρ * H i) (hwhole : ∀ i, ρ * H i ≤ 2 * (N i : ℝ))
    (i : I) (c : (normalizedBoxPartitions N H ρ hlarge hwhole i).Label) :
    ρ * H i / 4 ≤ ((normalizedBoxPartitions N H ρ hlarge hwhole i).length c : ℝ) ∧
      ((normalizedBoxPartitions N H ρ hlarge hwhole i).length c : ℝ) ≤ ρ * H i := by
  obtain ⟨_, _, hlo, hup⟩ := normalizedGridLength_bounds (N i) (H i) ρ (hlarge i) (hwhole i)
  have hl := comparableBoxPartitions_length N (fun j => ⌊ρ * H j / 2⌋₊)
    (fun j => (normalizedGridLength_bounds (N j) (H j) ρ (hlarge j) (hwhole j)).1)
    (fun j => (normalizedGridLength_bounds (N j) (H j) ρ (hlarge j) (hwhole j)).2.1) i c
  have hl' : (⌊ρ * H i / 2⌋₊ : ℝ) ≤
      ((normalizedBoxPartitions N H ρ hlarge hwhole i).length c : ℝ) := by exact_mod_cast hl.1
  have hu' : ((normalizedBoxPartitions N H ρ hlarge hwhole i).length c : ℝ) <
      2 * (⌊ρ * H i / 2⌋₊ : ℝ) := by exact_mod_cast hl.2
  exact ⟨hlo.trans hl', by linarith⟩

theorem normalizedBoxPartitions_card {I : Type*} [Fintype I] [DecidableEq I]
    (N : I → ℕ) (H : I → ℝ) (ρ : ℝ)
    (hlarge : ∀ i, 4 ≤ ρ * H i) (hwhole : ∀ i, ρ * H i ≤ 2 * (N i : ℝ)) :
    Fintype.card (∀ i, (normalizedBoxPartitions N H ρ hlarge hwhole i).Label) =
      ∏ i, N i / ⌊ρ * H i / 2⌋₊ := comparableBoxPartitions_card N _ _ _

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem normalized_physical_residual_correlation {J I ι : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    (H : I → ℝ) {L C κ δ : ℝ} (Q : ℕ) (hH : ∀ i, 0 < H i)
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : ∀ j, |(t j : ℝ) / L| ≤ C) (hu : ∀ j, |(u j : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|) (hQ : affinePairModulus t u ≤ Q)
    (hmesh : ∀ i, ((u k - t k).natAbs : ℝ) * L / H i ≤ δ)
    (hsmall : (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k}) * smoothPairRowLipschitz k * δ ≤ 1 / 2)
    (origin : Option J × I → ℤ)
    (hZ : 0 < shiftedSmoothProductMass (fun z => (origin z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1))
    (lo : I → ℤ) (N : I → ℕ) (hside : ∀ i, (Q : ℝ) ≤ (N i : ℝ))
    (q : ι → ℕ) [∀ j, NeZero (q j)] (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (degree : ℕ) (f g : (I → ℤ) → ℝ)
    (hf : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ g x ∧ g x ≤ 1)
    (eta ρ modLog dimLog accLog : ℝ) (hρ : 0 ≤ ρ) (heta : eta ≤ 1)
    (hmodLog : 0 ≤ modLog) (hacc : Real.exp (-accLog) ≤ eta)
    (hmoduli : ∀ j, (q j : ℝ) ≤ Real.exp modLog)
    (hdim : (Fintype.card I : ℝ) ≤ Real.exp dimLog)
    (hlarge : ∀ i, 4 ≤ ρ * H i) (hwhole : ∀ i, ρ * H i ≤ 2 * (N i : ℝ))
    (hlength : ∀ i, Real.exp (modLog * (2 * degree : ℕ) + accLog + dimLog + 1) ≤ ρ * H i / 4)
    (S : Finset ι) (hS : S.card ≤ degree) (hm : affinePairModulus t u ∣ ∏ j ∈ S, q j) :
    let P := normalizedBoxPartitions N H ρ hlarge hwhole
    let hpos := normalizedBoxPartitions_positive N H ρ hlarge hwhole
    |(smoothSourceFiniteWeights (fun z => (origin z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1)
      (fun z => smoothPairCoefficientScale_pos (hH z.2) (zero_lt_one.trans_le hL) z.1) hZ).mean
      (fun z => physicalBoxResidual lo N P hpos q degree f (smoothAffineSample t z.val) *
        physicalBoxResidual lo N P hpos q degree g (smoothAffineSample u z.val))| ≤
      ((translatedIntegerBox lo N).card : ℝ) ^ 2 / (∏ i, H i ^ 2) *
        ((smoothPairKernelCap (Fintype.card I) k C κ : ℝ) * (eta * residueTruncationCap ι degree eta) ^ 2 +
          (fullSmoothPairError (Fintype.card I) k Q C κ δ +
            (smoothPairKernelLip (Fintype.card I) k C κ : ℝ) * ρ) *
              (2 : ℝ) ^ Fintype.card I * (1 + eta * residueTruncationCap ι degree eta ^ 2)) := by
  let P : ∀ i, FiniteProgressionPartition (N i) := normalizedBoxPartitions N H ρ hlarge hwhole
  let hpos : ∀ i c, 0 < (P i).length c := normalizedBoxPartitions_positive N H ρ hlarge hwhole
  have hstep : ∀ i c, (P i).step c = 1 := normalizedBoxPartitions_step N H ρ hlarge hwhole
  have hN (i : I) : 0 < N i := by
    have hr : (0 : ℝ) < N i := by linarith [hlarge i, hwhole i]
    exact_mod_cast hr
  let : Nonempty (translatedIntegerBox lo N) := ⟨⟨lo, (mem_translatedIntegerBox lo N lo).mpr
    (fun i => ⟨le_rfl, lt_add_of_pos_right _ (by exact_mod_cast hN i)⟩)⟩⟩
  have hwidth (i : I) : (affinePairModulus t u : ℝ) ≤ (N i : ℝ) :=
    (by exact_mod_cast hQ : (affinePairModulus t u : ℝ) ≤ Q).trans (hside i)
  have hlength' (i : I) (c : (P i).Label) :
      Real.exp (modLog * (2 * degree : ℕ) + accLog + dimLog + 1) ≤ ((P i).length c : ℝ) :=
    (hlength i).trans (normalizedBoxPartitions_lengths N H ρ hlarge hwhole i c).1
  have hcf (c : ∀ i, (P i).Label) :
      ResiduePhysicalTruncationControl (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c) q degree f eta :=
    physicalBoxResidual_control_of_lengths lo N P hstep hpos q hpair degree f hf
      modLog dimLog accLog eta hmodLog heta hacc hmoduli hdim hlength' c
  have hcg (c : ∀ i, (P i).Label) :
      ResiduePhysicalTruncationControl (fun i => intervalCellLower (lo i) (P i) (c i))
        (fun i => (P i).length (c i)) 1 (fun _ => 0) (physicalBoxCell_nonempty lo N P hpos c) q degree g eta :=
    physicalBoxResidual_control_of_lengths lo N P hstep hpos q hpair degree g hg
      modLog dimLog accLog eta hmodLog heta hacc hmoduli hdim hlength' c
  exact physical_box_residual_correlation t u k hne H Q hH hL hC hκ hδ hδ1 ht hu hgap hQ hmesh hsmall
    origin hZ lo N hwidth P hstep hpos q hpair degree f g eta ρ ((Real.exp_pos _).le.trans hacc) hρ
    (fun i c => (normalizedBoxPartitions_lengths N H ρ hlarge hwhole i c).2) hcf hcg S hS hm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PhysicalBoundaryBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem translated_box_volume_ratio {I : Type*} [Fintype I] [DecidableEq I]
    (lo : I → ℤ) (N : I → ℕ) (H : I → ℝ) :
    (translatedIntegerBox lo N).card / (∏ i, H i) = ∏ i, (N i : ℝ) / H i := by
  simp only [translatedIntegerBox, card_translateSupport, card_integerBox, Nat.cast_prod, Finset.prod_div_distrib]

theorem translated_box_volume_ratio_le {I : Type*} [Fintype I] [DecidableEq I]
    (lo : I → ℤ) (N : I → ℕ) (H : I → ℝ) (hH : ∀ i, 0 < H i)
    {A : ℝ} (hside : ∀ i, (N i : ℝ) ≤ A * H i) :
    (translatedIntegerBox lo N).card / (∏ i, H i) ≤ A ^ Fintype.card I := by
  rw [translated_box_volume_ratio]
  calc
    _ ≤ ∏ _i : I, A := Finset.prod_le_prod₀
      (fun i _ => div_nonneg (Nat.cast_nonneg _) (hH i).le)
      (fun i _ => (div_le_iff₀ (hH i)).mpr (hside i))
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ]

theorem translated_box_pair_volume_le {I : Type*} [Fintype I] [DecidableEq I]
    (lo : I → ℤ) (N : I → ℕ) (H : I → ℝ) (hH : ∀ i, 0 < H i)
    {A : ℝ} (hside : ∀ i, (N i : ℝ) ≤ A * H i) :
    ((translatedIntegerBox lo N).card : ℝ) ^ 2 / (∏ i, H i ^ 2) ≤ A ^ (2 * Fintype.card I) := by
  rw [Finset.prod_pow, ← div_pow]
  have h := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun i _ => (hH i).le)))
    (translated_box_volume_ratio_le lo N H hH hside) 2
  simpa only [← pow_mul, Nat.mul_comm] using h

theorem normalizedBoxPartitions_card_le {I : Type*} [Fintype I] [DecidableEq I]
    (N : I → ℕ) (H : I → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hlarge : ∀ i, 4 ≤ ρ * H i) (hwhole : ∀ i, ρ * H i ≤ 2 * (N i : ℝ))
    {A : ℝ} (hA : 0 ≤ A) (hside : ∀ i, (N i : ℝ) ≤ A * H i) :
    (Fintype.card (∀ i, (normalizedBoxPartitions N H ρ hlarge hwhole i).Label) : ℝ) ≤
      (4 * A / ρ) ^ Fintype.card I := by
  have hi (i : I) : ((N i / ⌊ρ * H i / 2⌋₊ : ℕ) : ℝ) ≤ 4 * A / ρ := by
    obtain ⟨hpos, _, hlo, _⟩ := normalizedGridLength_bounds (N i) (H i) ρ (hlarge i) (hwhole i)
    have hp : (0 : ℝ) < ⌊ρ * H i / 2⌋₊ := by exact_mod_cast hpos
    have hq : ((N i / ⌊ρ * H i / 2⌋₊ : ℕ) : ℝ) * (⌊ρ * H i / 2⌋₊ : ℝ) ≤ N i := by
      exact_mod_cast Nat.div_mul_le_self (N i) ⌊ρ * H i / 2⌋₊
    apply ((le_div_iff₀ hp).mpr hq).trans
    apply (div_le_div_iff₀ hp hρ).mpr
    calc
      (N i : ℝ) * ρ ≤ (A * H i) * ρ := mul_le_mul_of_nonneg_right (hside i) hρ.le
      _ = (4 * A) * (ρ * H i / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  rw [normalizedBoxPartitions_card, Nat.cast_prod]
  calc
    _ ≤ ∏ _i : I, 4 * A / ρ := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hi i)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem normalizedBoxPartitions_coordinate_card_le {I : Type*}
    (N : I → ℕ) (H : I → ℝ) (rho : ℝ) (hrho : 0 < rho)
    (hlarge : ∀ i, 4 ≤ rho * H i) (hwhole : ∀ i, rho * H i ≤ 2 * (N i : ℝ))
    {A : ℝ} (hA : 0 ≤ A) (hside : ∀ i, (N i : ℝ) ≤ A * H i) (i : I) :
    (Fintype.card (normalizedBoxPartitions N H rho hlarge hwhole i).Label : ℝ) ≤ 4 * A / rho := by
  have hcard : Fintype.card (normalizedBoxPartitions N H rho hlarge hwhole i).Label =
      N i / ⌊rho * H i / 2⌋₊ :=
    FiniteProgressionPartition.mergedIntervals_card (N i) ⌊rho * H i / 2⌋₊
      (normalizedGridLength_bounds (N i) (H i) rho (hlarge i) (hwhole i)).1
      (normalizedGridLength_bounds (N i) (H i) rho (hlarge i) (hwhole i)).2.1
  rw [hcard]
  obtain ⟨hpos, _, hlo, _⟩ := normalizedGridLength_bounds (N i) (H i) rho (hlarge i) (hwhole i)
  have hp : (0 : ℝ) < ⌊rho * H i / 2⌋₊ := by exact_mod_cast hpos
  have hq : ((N i / ⌊rho * H i / 2⌋₊ : ℕ) : ℝ) * (⌊rho * H i / 2⌋₊ : ℝ) ≤ N i := by
    exact_mod_cast Nat.div_mul_le_self (N i) ⌊rho * H i / 2⌋₊
  apply ((le_div_iff₀ hp).mpr hq).trans
  apply (div_le_div_iff₀ hp hrho).mpr
  calc
    (N i : ℝ) * rho ≤ (A * H i) * rho := mul_le_mul_of_nonneg_right (hside i) hrho.le
    _ = (4 * A) * (rho * H i / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

theorem rounded_boundary_ratio_le {delta H c width : ℝ}
    (hdelta : 0 < delta) (hH : 0 < H) (hc : 0 < c)
    (hlarge : 1 ≤ delta * H) (hwidth : c * H ≤ width) :
    (2 * (⌈delta * H⌉₊ : ℝ) + 1) / width ≤ 5 * delta / c := by
  have hW : 0 < width := (mul_pos hc hH).trans_le hwidth
  have hceil := (Nat.ceil_lt_add_one (mul_pos hdelta hH).le).le
  have hnum : 2 * (⌈delta * H⌉₊ : ℝ) + 1 ≤ 5 * delta * H := by nlinarith
  apply (div_le_div_iff₀ hW hc).mpr
  calc
    _ ≤ (5 * delta * H) * c := mul_le_mul_of_nonneg_right hnum hc.le
    _ = (5 * delta) * (c * H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hwidth (by positivity)

theorem normalized_physical_boundary_budget_le {I : Type*} [Fintype I] [DecidableEq I]
    (N : I → ℕ) (H width : I → ℝ) (rho : ℝ) (hrho : 0 < rho) (hH : ∀ i, 0 < H i)
    (hlarge : ∀ i, 4 ≤ rho * H i) (hwhole : ∀ i, rho * H i ≤ 2 * (N i : ℝ))
    {A c delta : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hdelta : 0 < delta)
    (hside : ∀ i, (N i : ℝ) ≤ A * H i)
    (hround : ∀ i, 1 ≤ delta * H i) (hwidth : ∀ i, c * H i ≤ width i) :
    physicalBoundaryBudget N (normalizedBoxPartitions N H rho hlarge hwhole)
      (fun i => ⌈delta * H i⌉₊) width ≤
      40 * (Fintype.card I : ℝ) * A * delta / (rho * c) := by
  unfold physicalBoundaryBudget
  calc
    _ ≤ ∑ _i : I, (2 * (4 * A / rho)) * (5 * delta / c) := by
      apply Finset.sum_le_sum
      intro i _
      have hn := normalizedBoxPartitions_coordinate_card_le N H rho hrho hlarge hwhole hA hside i
      have hw := rounded_boundary_ratio_le hdelta (hH i) hc (hround i) (hwidth i)
      have hW : 0 < width i := (mul_pos hc (hH i)).trans_le (hwidth i)
      calc
        _ = (2 * (Fintype.card (normalizedBoxPartitions N H rho hlarge hwhole i).Label : ℝ)) *
            ((2 * (⌈delta * H i⌉₊ : ℝ) + 1) / width i) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num)) hw (by positivity) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.BoundedPrimeGridCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem boundedPrime_small_support (Q degree m : ℕ) (hm : 0 < m) (hmQ : m ≤ Q) (hQdegree : Q ≤ 2 ^ degree) :
    ∃ S : Finset (BoundedPrime Q), S.card ≤ degree ∧ m ∣ ∏ j ∈ S, boundedPrimePower Q j := by
  refine ⟨periodPrimeCoordinates (boundedPrime Q) m, ?_, ?_⟩
  · exact periodPrimeCoordinates_card_le_of_le_pow (boundedPrime Q) (boundedPrime_prime Q)
      (boundedPrime_injective Q) hm (hmQ.trans hQdegree)
  · exact periodPrimeCoordinates_modulus_dvd_product (boundedPrime Q) (boundedPrimeExponent Q)
      (boundedPrime_prime Q) m (boundedPrimeProduct_captures hm hmQ)

theorem bounded_prime_physical_residual_correlation {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (t u : J → ℤ) (k : J) (hne : u k - t k ≠ 0)
    (H : I → ℝ) {L C κ δ : ℝ} (Q : ℕ) (hH : ∀ i, 0 < H i)
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : ∀ j, |(t j : ℝ) / L| ≤ C) (hu : ∀ j, |(u j : ℝ) / L| ≤ C)
    (hgap : κ ≤ |((u k - t k : ℤ) : ℝ) / L|) (hQ : affinePairModulus t u ≤ Q)
    (hmesh : ∀ i, ((u k - t k).natAbs : ℝ) * L / H i ≤ δ)
    (hsmall : (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k}) * smoothPairRowLipschitz k * δ ≤ 1 / 2)
    (origin : Option J × I → ℤ)
    (hZ : 0 < shiftedSmoothProductMass (fun z => (origin z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1))
    (lo : I → ℤ) (N : I → ℕ) (hside : ∀ i, (Q : ℝ) ≤ (N i : ℝ))
    (degree : ℕ) (f g : (I → ℤ) → ℝ)
    (hf : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ g x ∧ g x ≤ 1)
    (eta ρ modLog dimLog accLog : ℝ) (hρ : 0 ≤ ρ) (heta : eta ≤ 1)
    (hmodLog : 0 ≤ modLog) (hacc : Real.exp (-accLog) ≤ eta)
    (hQlog : (Q : ℝ) ≤ Real.exp modLog)
    (hdim : (Fintype.card I : ℝ) ≤ Real.exp dimLog)
    (hlarge : ∀ i, 4 ≤ ρ * H i) (hwhole : ∀ i, ρ * H i ≤ 2 * (N i : ℝ))
    (hlength : ∀ i, Real.exp (modLog * (2 * degree : ℕ) + accLog + dimLog + 1) ≤ ρ * H i / 4)
    (hQdegree : Q ≤ 2 ^ degree) :
    let P := normalizedBoxPartitions N H ρ hlarge hwhole
    let hpos := normalizedBoxPartitions_positive N H ρ hlarge hwhole
    |(smoothSourceFiniteWeights (fun z => (origin z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1)
      (fun z => smoothPairCoefficientScale_pos (hH z.2) (zero_lt_one.trans_le hL) z.1) hZ).mean
      (fun z => physicalBoxResidual lo N P hpos (boundedPrimePower Q) degree f (smoothAffineSample t z.val) *
        physicalBoxResidual lo N P hpos (boundedPrimePower Q) degree g (smoothAffineSample u z.val))| ≤
      ((translatedIntegerBox lo N).card : ℝ) ^ 2 / (∏ i, H i ^ 2) *
        ((smoothPairKernelCap (Fintype.card I) k C κ : ℝ) * (eta * residueTruncationCap (BoundedPrime Q) degree eta) ^ 2 +
          (fullSmoothPairError (Fintype.card I) k Q C κ δ +
            (smoothPairKernelLip (Fintype.card I) k C κ : ℝ) * ρ) *
              (2 : ℝ) ^ Fintype.card I * (1 + eta * residueTruncationCap (BoundedPrime Q) degree eta ^ 2)) := by
  obtain ⟨S, hS, hm⟩ := boundedPrime_small_support Q degree (affinePairModulus t u)
    (affinePairModulus_pos t u k hne) hQ hQdegree
  exact normalized_physical_residual_correlation t u k hne H Q hH hL hC hκ hδ hδ1 ht hu hgap hQ
    hmesh hsmall origin hZ lo N hside (boundedPrimePower Q) (boundedPrimePower_pairwise Q) degree f g hf hg
    eta ρ modLog dimLog accLog hρ heta hmodLog hacc
    (fun j => (Nat.cast_le.mpr (boundedPrimePower_le Q j)).trans hQlog) hdim hlarge hwhole hlength S hS hm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.StablePrimeUpperComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def PrimeRefinementUpperBound {ι σ : Type*} [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (h g : (σ → ℤ) → ℂ) (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ) (q : ι → ℕ)
    (r : ℕ) (level ε δ : ℝ) (I : Finset ι) (x : ∀ i, σ → ZMod (q i)) : Prop :=
  ∀ J : Finset ι, Disjoint I J → J.card ≤ r → ∀ y : ∀ i, σ → ZMod (q i),
    (∀ i ∈ I, y i = x i) → Nonempty (ResiduePrimeCoordinateCell lo N M a q (I ∪ J) y) →
    (residuePrimeCoordinateMean h lo N M a q (I ∪ J) y).re ≤
      level * (residuePrimeCoordinateMean g lo N M a q I x).re + ε + level * δ

theorem CoordinateDecisionTree.Valid.with_slice_upper_comparison {ι σ : Type*}
    [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {h g : (σ → ℤ) → ℂ} {parent lo a : σ → ℤ} {H N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
    {r : ℕ} {δ P level ε : ℝ} {mandatory I : Finset ι} {x : ∀ i, σ → ZMod (q i)}
    {tree : CoordinateDecisionTree ι (fun i => σ → ZMod (q i))} {d : ℕ}
    (htree : CoordinateDecisionTree.Valid
      (fun A z => mandatory ⊆ A ∧ ResiduePrimeCoordinateStable g lo N M a q r δ A z ∧
        ∀ J : Finset ι, J.card ≤ r → ∀ u : σ → ℤ,
          ResidueSliceLogCostLE H lo N (M.lcm (∏ i ∈ A ∪ J, q i)) u P) I x tree d)
    (hupper : ResidueSliceUpperComparison h g parent H P level ε)
    (hbox : PhysicalSubbox parent H lo N) (hM : 0 < M) (hqpos : ∀ i, 0 < q i)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) (hlevel : 0 ≤ level) :
    CoordinateDecisionTree.Valid
      (fun A z => mandatory ⊆ A ∧ ResiduePrimeCoordinateStable g lo N M a q r δ A z ∧
        PrimeRefinementUpperBound h g lo N M a q r level ε δ A z) I x tree d := by
  apply htree.map
  intro A z hz
  refine ⟨hz.1, hz.2.1, ?_⟩
  intro J hAJ hJ y hzy hne
  apply hz.2.1.refinement_upper_bound hlevel J hAJ hJ y hzy hne
  exact hupper.on_prime_cell hbox M hM q hqpos hcop (A ∪ J) y (hz.2.2 J hJ) hne

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalPairAccuracyLogBounds
noncomputable section
namespace OAI

section

namespace Erdos3

theorem residualPointAccuracy_inverse_le_exp {M S F mesh epsilon P : ℝ}
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hF : 0 ≤ F) (hmesh : 0 ≤ mesh)
    (heps : 0 < epsilon) (hP : 0 ≤ P)
    (hcoef : 6 * M * S * F ≤ Real.exp P) (hmeshcoef : 2 * mesh ≤ Real.exp P)
    (hepsinv : epsilon⁻¹ ≤ Real.exp P) :
    (residualPointAccuracy M S F mesh epsilon)⁻¹ ≤ Real.exp (2 * P + 2) := by
  unfold residualPointAccuracy
  apply inv_min_le_of_inv_le
  · exact replacementAccuracy_inverse_le_exp (by positivity) heps hP hcoef hepsinv
  · exact replacementAccuracy_inverse_le_exp (by positivity) (by norm_num) hP hmeshcoef
      (by simpa only [inv_one] using Real.one_le_exp_iff.mpr hP)

theorem residualGridAccuracy_inverse_le_exp {M S K epsilon P : ℝ}
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hK : 0 ≤ K) (heps : 0 < epsilon) (hP : 0 ≤ P)
    (hcoef : 6 * M * S * K ≤ Real.exp P) (hepsinv : epsilon⁻¹ ≤ Real.exp P) :
    (residualGridAccuracy M S K epsilon)⁻¹ ≤ Real.exp (2 * P + 2) :=
  replacementAccuracy_inverse_le_exp (by positivity) heps hP hcoef hepsinv

theorem residualMeanAccuracy_inverse_le_exp {M K V epsilon P : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K) (heps : 0 < epsilon) (hP : 0 ≤ P)
    (hcoef : V ^ 2 * (1 + 3 * M * K) ≤ Real.exp P) (hepsinv : epsilon⁻¹ ≤ Real.exp P) :
    (residualMeanAccuracy M K V epsilon)⁻¹ ≤ Real.exp (2 * P + 2) := by
  apply replacementAccuracy_inverse_le_exp (by positivity) (lt_min zero_lt_one heps) hP hcoef
  exact inv_min_le_of_inv_le (by simpa only [inv_one] using Real.one_le_exp_iff.mpr hP) hepsinv

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem partial_assignment_card_le_exp {ι : Type*} [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] {V : ℝ} (hV : 0 ≤ V)
    (hX : ∀ i, (Fintype.card (X i) : ℝ) ≤ Real.exp V) (S : Finset ι) {j : ℕ} (hS : S.card ≤ j) :
    (Fintype.card (∀ i : S, X i.val) : ℝ) ≤ Real.exp ((j : ℝ) * V) := by
  classical
  rw [Fintype.card_pi, Nat.cast_prod]
  calc
    _ ≤ ∏ _i : S, Real.exp V := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hX i.val)
    _ = Real.exp ((S.card : ℝ) * V) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hV)

theorem lowDegreeCoordinateSets_card_le_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ℝ} (hP : 0 ≤ P) (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P) (j : ℕ) :
    ((lowDegreeCoordinateSets ι j).card : ℝ) ≤ Real.exp ((j : ℝ) * (P + 1)) := by
  have hterm (k : ℕ) (hk : k ∈ Finset.range (j + 1)) :
      ((Fintype.card ι).choose k : ℝ) ≤ Real.exp ((j : ℝ) * P) := by
    have hkj : k ≤ j := by have := Finset.mem_range.mp hk; omega
    calc
      _ ≤ (Fintype.card ι : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow (Fintype.card ι) k
      _ ≤ (Real.exp P) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hcount k
      _ = Real.exp ((k : ℝ) * P) := (Real.exp_nat_mul P k).symm
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hkj) hP)
  rw [lowDegreeCoordinateSets_card, Nat.cast_sum]
  calc
    _ ≤ ∑ _k ∈ Finset.range (j + 1), Real.exp ((j : ℝ) * P) := Finset.sum_le_sum hterm
    _ = ((j : ℝ) + 1) * Real.exp ((j : ℝ) * P) := by simp
    _ ≤ Real.exp j * Real.exp ((j : ℝ) * P) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem ProductCylinder.bounded_card_le_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] {P V : ℝ} (hP : 0 ≤ P) (hV : 0 ≤ V)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hX : ∀ i, (Fintype.card (X i) : ℝ) ≤ Real.exp V) (j : ℕ) :
    ((ProductCylinder.bounded (X := X) j).card : ℝ) ≤ Real.exp ((j : ℝ) * (P + V + 1)) := by
  classical
  have he : ((ProductCylinder.bounded (X := X) j).card : ℝ) =
      ∑ S ∈ lowDegreeCoordinateSets ι j, (Fintype.card (∀ i : S, X i.val) : ℝ) := by
    simp only [ProductCylinder.bounded_card, Nat.cast_sum, Fintype.card_pi, Nat.cast_prod]
  rw [he]
  calc
    _ ≤ ∑ _S ∈ lowDegreeCoordinateSets ι j, Real.exp ((j : ℝ) * V) := by
      apply Finset.sum_le_sum
      intro S hS
      exact partial_assignment_card_le_exp hV hX S ((mem_lowDegreeCoordinateSets ι j S).mp hS)
    _ = ((lowDegreeCoordinateSets ι j).card : ℝ) * Real.exp ((j : ℝ) * V) := by simp
    _ ≤ Real.exp ((j : ℝ) * (P + 1)) * Real.exp ((j : ℝ) * V) :=
      mul_le_mul_of_nonneg_right (lowDegreeCoordinateSets_card_le_exp hP hcount j) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem CylinderRemovalChain.length_le_exp {Ω ι : Type*}
    [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {μ : ∀ i, FiniteProbabilityWeights (X i)} {base : ∀ i, X i}
    {p : FiniteProbabilityWeights Ω} {F : Ω → ∀ i, X i}
    {K τ P V : ℝ} {j r : ℕ} {w rem : Ω → ℝ} {cs : List (ProductCylinder X)}
    (hchain : CylinderRemovalChain μ base p F K τ j r w rem cs)
    (hτ : 0 ≤ τ) (hw : ∀ z, 0 ≤ w z) (hP : 0 ≤ P) (hV : 0 ≤ V)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P)
    (hX : ∀ i, (Fintype.card (X i) : ℝ) ≤ Real.exp V) :
    (cs.length : ℝ) ≤ Real.exp ((j : ℝ) * (P + V + 1)) := by
  classical
  have hsub : cs.toFinset ⊆ ProductCylinder.bounded (X := X) j := by
    intro d hd
    exact (ProductCylinder.mem_bounded j d).mpr (hchain.size_le d (List.mem_toFinset.mp hd))
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (hchain.nodup hτ hw)] at hc
  exact (Nat.cast_le.mpr hc).trans (ProductCylinder.bounded_card_le_exp hP hV hcount hX j)

end Erdos3

end

section

namespace Erdos3

noncomputable def scalarTransferBaseAccuracy (targetLog : ℝ) : ℝ := Real.exp (-(targetLog + 10))

noncomputable def scalarTransferMarginalAccuracy (targetLog capLog : ℝ) : ℝ :=
  Real.exp (-(targetLog + capLog + 10))

noncomputable def scalarTransferTail (targetLog : ℝ) : ℝ := 2 * (targetLog + 10)

theorem residueTruncationCap_le_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ℕ) {P eta : ℝ} (hP : 0 ≤ P) (heta : 0 ≤ eta) (heta1 : eta ≤ 1)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P) :
    residueTruncationCap ι b eta ≤ Real.exp ((b : ℝ) * (P + 2) + 1) := by
  have hc := lowDegreeCoordinateSets_card_le_exp hP hcount b
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp : (2 : ℝ) ^ b ≤ Real.exp b := by
    calc
      _ ≤ (Real.exp 1) ^ b := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo b
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  unfold residueTruncationCap
  calc
    _ ≤ Real.exp ((b : ℝ) * (P + 1)) * Real.exp b * Real.exp 1 :=
      mul_le_mul (mul_le_mul hc hp (by positivity) (Real.exp_nonneg _))
        (by linarith : 1 + eta ≤ Real.exp 1) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem scalarTransferAccuracy_spec {targetLog capLog : ℝ}
    (htarget : 0 ≤ targetLog) (hcapLog : 0 ≤ capLog) :
    0 < scalarTransferBaseAccuracy targetLog ∧ scalarTransferBaseAccuracy targetLog ≤ 1 ∧
      0 < scalarTransferMarginalAccuracy targetLog capLog ∧
      scalarTransferMarginalAccuracy targetLog capLog ≤ scalarTransferBaseAccuracy targetLog ∧
      (scalarTransferBaseAccuracy targetLog)⁻¹ = Real.exp (targetLog + 10) ∧
      (scalarTransferMarginalAccuracy targetLog capLog)⁻¹ = Real.exp (targetLog + capLog + 10) := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith), Real.exp_pos _, ?_, ?_, ?_⟩
  · exact Real.exp_le_exp.mpr (by linarith)
  · simp only [scalarTransferBaseAccuracy, Real.exp_neg, inv_inv]
  · simp only [scalarTransferMarginalAccuracy, Real.exp_neg, inv_inv]

theorem scalarTransferMarginalAccuracy_cost {targetLog capLog cap : ℝ}
    (hcap : cap ≤ Real.exp capLog) :
    scalarTransferMarginalAccuracy targetLog capLog * cap ≤ scalarTransferBaseAccuracy targetLog := by
  calc
    _ ≤ Real.exp (-(targetLog + capLog + 10)) * Real.exp capLog :=
      mul_le_mul_of_nonneg_left hcap (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem scalarTransfer_combined_error_le {epsilon level targetLog capLog cap : ℝ}
    (hepsilon : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1)
    (_hlevel : 0 ≤ level) (hlevel2 : level ≤ 2) (hcap0 : 0 ≤ cap)
    (hcap : cap ≤ Real.exp capLog) :
    100 * (1 + epsilon) * Real.exp (-scalarTransferTail targetLog / 2) +
      (1 + epsilon) * scalarTransferBaseAccuracy targetLog +
      (1 + (1 + epsilon) * level) *
        ((scalarTransferMarginalAccuracy targetLog capLog + scalarTransferMarginalAccuracy targetLog capLog) * cap +
          scalarTransferBaseAccuracy targetLog) ≤ Real.exp (-targetLog) / 2 := by
  let a := scalarTransferBaseAccuracy targetLog
  have ha : 0 < a := Real.exp_pos _
  have ht : Real.exp (-scalarTransferTail targetLog / 2) = a := by
    congr 1
    unfold scalarTransferTail
    ring
  have hm := scalarTransferMarginalAccuracy_cost (targetLog := targetLog) hcap
  have hsmall : (scalarTransferMarginalAccuracy targetLog capLog + scalarTransferMarginalAccuracy targetLog capLog) * cap + a ≤ 3 * a := by
    change scalarTransferMarginalAccuracy targetLog capLog * cap ≤ a at hm
    nlinarith
  have hsmall0 : 0 ≤ (scalarTransferMarginalAccuracy targetLog capLog + scalarTransferMarginalAccuracy targetLog capLog) * cap + a := by
    unfold scalarTransferMarginalAccuracy
    positivity
  have hcoeff : 1 + (1 + epsilon) * level ≤ 5 := by nlinarith
  have hprod := mul_le_mul hcoeff hsmall hsmall0 (by norm_num : (0 : ℝ) ≤ 5)
  have h512 : (512 : ℝ) ≤ Real.exp 10 := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      512 ≤ (2 : ℝ) ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) htwo 10
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hpaid : 512 * a ≤ Real.exp (-targetLog) := by
    calc
      _ ≤ Real.exp 10 * a := mul_le_mul_of_nonneg_right h512 ha.le
      _ = _ := by dsimp only [a, scalarTransferBaseAccuracy]; rw [← Real.exp_add]; congr 1; ring
  rw [ht]
  change 100 * (1 + epsilon) * a + (1 + epsilon) * a + _ ≤ _
  have hc := mul_le_mul_of_nonneg_right hepsilon1 ha.le
  nlinarith

end Erdos3

end

section

namespace Erdos3

noncomputable def residualCapEnvelope (ι : Type*) [Fintype ι] [DecidableEq ι] (degree : ℕ) : ℝ :=
  1 + 2 * ((lowDegreeCoordinateSets ι degree).card : ℝ) * 2 ^ degree

theorem residualCapEnvelope_one_le (ι : Type*) [Fintype ι] [DecidableEq ι] (degree : ℕ) :
    1 ≤ residualCapEnvelope ι degree := by
  unfold residualCapEnvelope
  exact le_add_of_nonneg_right (by positivity)

theorem residueTruncationCap_le_envelope (ι : Type*) [Fintype ι] [DecidableEq ι]
    (degree : ℕ) {eta : ℝ} (heta : eta ≤ 1) :
    residueTruncationCap ι degree eta ≤ residualCapEnvelope ι degree := by
  have h := mul_le_mul_of_nonneg_left (show 1 + eta ≤ 2 by linarith)
    (show 0 ≤ ((lowDegreeCoordinateSets ι degree).card : ℝ) * 2 ^ degree by positivity)
  unfold residueTruncationCap residualCapEnvelope
  nlinarith

theorem residualCapEnvelope_le_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (degree : ℕ) {P : ℝ} (hP : 0 ≤ P) (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P) :
    residualCapEnvelope ι degree ≤ Real.exp ((degree : ℝ) * (P + 2) + 2) := by
  have hs := lowDegreeCoordinateSets_card_le_exp hP hcount degree
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp : (2 : ℝ) ^ degree ≤ Real.exp (degree : ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo degree
    simpa only [← Real.exp_nat_mul, mul_one] using h
  have hprod : ((lowDegreeCoordinateSets ι degree).card : ℝ) * 2 ^ degree ≤
      Real.exp ((degree : ℝ) * (P + 2)) := by
    apply (mul_le_mul hs hp (by positivity) (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : 1 ≤ Real.exp ((degree : ℝ) * (P + 2)) := Real.one_le_exp_iff.mpr (by positivity)
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  unfold residualCapEnvelope
  calc
    _ ≤ 3 * Real.exp ((degree : ℝ) * (P + 2)) := by nlinarith
    _ ≤ Real.exp 2 * Real.exp ((degree : ℝ) * (P + 2)) := mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def physicalResidualPairBudget {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (lo : I → ℤ) (N : I → ℕ) (H : I → ℝ) (k : J) (Q : ℕ)
    (C κ δ : ℝ) (degree : ℕ) (eta ρ : ℝ) : ℝ :=
  ((translatedIntegerBox lo N).card : ℝ) ^ 2 / (∏ i, H i ^ 2) *
    ((smoothPairKernelCap (Fintype.card I) k C κ : ℝ) * (eta * residueTruncationCap (BoundedPrime Q) degree eta) ^ 2 +
      (fullSmoothPairError (Fintype.card I) k Q C κ δ + (smoothPairKernelLip (Fintype.card I) k C κ : ℝ) * ρ) *
        (2 : ℝ) ^ Fintype.card I * (1 + eta * residueTruncationCap (BoundedPrime Q) degree eta ^ 2))

theorem physicalResidualPairBudget_nonneg {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (lo : I → ℤ) (N : I → ℕ) (H : I → ℝ) (k : J) (Q : ℕ)
    (C κ δ : ℝ) (degree : ℕ) (eta ρ : ℝ) (hδ : 0 ≤ δ) (heta : 0 ≤ eta) (hρ : 0 ≤ ρ) :
    0 ≤ physicalResidualPairBudget lo N H k Q C κ δ degree eta ρ := by
  have he := fullSmoothPairError_nonneg (Fintype.card I) k Q C κ δ hδ
  unfold physicalResidualPairBudget
  positivity

theorem uniform_physical_residual_correlation {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (t u : J → ℤ) (k0 : J)
    (H : I → ℝ) {L C κ δ : ℝ} (Q : ℕ) (hH : ∀ i, 0 < H i)
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : ∀ j, |(t j : ℝ) / L| ≤ C) (hu : ∀ j, |(u j : ℝ) / L| ≤ C)
    (hgap : ∃ k : J, u k - t k ≠ 0 ∧ κ ≤ |((u k - t k : ℤ) : ℝ) / L|)
    (hQ : affinePairModulus t u ≤ Q)
    (hmesh : ∀ i, 2 * C * L ^ 2 / H i ≤ δ)
    (hsmall : (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k0}) * smoothPairRowLipschitz k0 * δ ≤ 1 / 2)
    (origin : Option J × I → ℤ)
    (hZ : 0 < shiftedSmoothProductMass (fun z => (origin z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1))
    (lo : I → ℤ) (N : I → ℕ) (hside : ∀ i, (Q : ℝ) ≤ (N i : ℝ))
    (degree : ℕ) (f g : (I → ℤ) → ℝ)
    (hf : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ g x ∧ g x ≤ 1)
    (eta ρ modLog dimLog accLog : ℝ) (hρ : 0 ≤ ρ) (heta : eta ≤ 1)
    (hmodLog : 0 ≤ modLog) (hacc : Real.exp (-accLog) ≤ eta)
    (hQlog : (Q : ℝ) ≤ Real.exp modLog)
    (hdim : (Fintype.card I : ℝ) ≤ Real.exp dimLog)
    (hlarge : ∀ i, 4 ≤ ρ * H i) (hwhole : ∀ i, ρ * H i ≤ 2 * (N i : ℝ))
    (hlength : ∀ i, Real.exp (modLog * (2 * degree : ℕ) + accLog + dimLog + 1) ≤ ρ * H i / 4)
    (hQdegree : Q ≤ 2 ^ degree) :
    let P := normalizedBoxPartitions N H ρ hlarge hwhole
    let hpos := normalizedBoxPartitions_positive N H ρ hlarge hwhole
    |(smoothSourceFiniteWeights (fun z => (origin z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1)
      (fun z => smoothPairCoefficientScale_pos (hH z.2) (zero_lt_one.trans_le hL) z.1) hZ).mean
      (fun z => physicalBoxResidual lo N P hpos (boundedPrimePower Q) degree f (smoothAffineSample t z.val) *
        physicalBoxResidual lo N P hpos (boundedPrimePower Q) degree g (smoothAffineSample u z.val))| ≤
      physicalResidualPairBudget lo N H k0 Q C κ δ degree eta ρ := by
  obtain ⟨k, hne, hk⟩ := hgap
  have hsmallk : (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k}) * smoothPairRowLipschitz k * δ ≤ 1 / 2 := by
    simpa only [smoothPair_pivot_card, smoothPairRowLipschitz_pivot k k0] using hsmall
  have h := bounded_prime_physical_residual_correlation t u k hne H Q hH hL hC hκ hδ hδ1 ht hu hk hQ
    (fun i => normalized_pair_mesh_bound (t k) (u k) (zero_lt_one.trans_le hL) (hH i) (ht k) (hu k) (hmesh i))
    hsmallk origin hZ lo N hside degree f g hf hg eta ρ modLog dimLog accLog hρ heta hmodLog hacc hQlog hdim
    hlarge hwhole hlength hQdegree
  simpa only [physicalResidualPairBudget, smoothPairKernelCap_pivot (Fintype.card I) k k0,
    smoothPairKernelLip_pivot (Fintype.card I) k k0, fullSmoothPairError_pivot (Fintype.card I) k k0] using h

end Erdos3

end

section

namespace Erdos3

noncomputable def physicalPairPointAccuracy {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (Q : ℕ) (C κ A epsilon : ℝ) : ℝ :=
  residualPointAccuracy (A ^ (2 * n)) (2 ^ n) (smoothPairErrorCoefficient n k Q C κ)
    ((4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k}) * smoothPairRowLipschitz k) epsilon

noncomputable def physicalPairGridAccuracy {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (C κ A epsilon : ℝ) : ℝ :=
  residualGridAccuracy (A ^ (2 * n)) (2 ^ n) (smoothPairKernelLip n k C κ) epsilon

noncomputable def physicalPairMeanAccuracy {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (Q : ℕ) (C κ A : ℝ) (degree : ℕ) (epsilon : ℝ) : ℝ :=
  residualMeanAccuracy (A ^ (2 * n)) (smoothPairKernelCap n k C κ)
    (residualCapEnvelope (BoundedPrime Q) degree) epsilon

theorem physicalPairPointAccuracy_spec {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (Q : ℕ) (C κ : ℝ) {A epsilon : ℝ} (hA : 0 ≤ A) (heps : 0 < epsilon) :
    let delta := physicalPairPointAccuracy n k Q C κ A epsilon
    0 < delta ∧ delta ≤ 1 ∧
      6 * A ^ (2 * n) * (2 : ℝ) ^ n * smoothPairErrorCoefficient n k Q C κ * delta ≤ epsilon ∧
      ((4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k}) * smoothPairRowLipschitz k) * delta ≤ 1 / 2 :=
  residualPointAccuracy_spec (by positivity) (by positivity) (smoothPairErrorCoefficient_nonneg n k Q C κ)
    (by positivity) heps

theorem physicalPairGridAccuracy_spec {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (C κ : ℝ) {A epsilon : ℝ} (hA : 0 ≤ A) (heps : 0 < epsilon) :
    let rho := physicalPairGridAccuracy n k C κ A epsilon
    0 < rho ∧ rho ≤ 1 ∧
      6 * A ^ (2 * n) * (2 : ℝ) ^ n * (smoothPairKernelLip n k C κ : ℝ) * rho ≤ epsilon :=
  residualGridAccuracy_spec (by positivity) (by positivity) (NNReal.coe_nonneg _) heps

theorem physicalPairMeanAccuracy_spec {J : Type*} [Fintype J] [DecidableEq J]
    (n : ℕ) (k : J) (Q : ℕ) (C κ : ℝ) (degree : ℕ) {A epsilon : ℝ} (hA : 0 ≤ A) (heps : 0 < epsilon) :
    let eta := physicalPairMeanAccuracy n k Q C κ A degree epsilon
    let V := residualCapEnvelope (BoundedPrime Q) degree
    0 < eta ∧ eta ≤ 1 ∧ eta * V ^ 2 ≤ 1 ∧
      3 * A ^ (2 * n) * (smoothPairKernelCap n k C κ : ℝ) * eta * V ^ 2 ≤ epsilon :=
  residualMeanAccuracy_spec (by positivity) (NNReal.coe_nonneg _) heps

theorem physicalResidualPairBudget_of_accuracies {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (lo : I → ℤ) (N : I → ℕ) (H : I → ℝ) (hH : ∀ i, 0 < H i) (k : J) (Q : ℕ)
    (C κ : ℝ) (degree : ℕ) {A epsilon : ℝ} (hA : 0 ≤ A) (heps : 0 < epsilon)
    (hside : ∀ i, (N i : ℝ) ≤ A * H i) :
    let delta := physicalPairPointAccuracy (Fintype.card I) k Q C κ A epsilon
    let rho := physicalPairGridAccuracy (Fintype.card I) k C κ A epsilon
    let eta := physicalPairMeanAccuracy (Fintype.card I) k Q C κ A degree epsilon
    physicalResidualPairBudget lo N H k Q C κ delta degree eta rho ≤ epsilon := by
  let delta := physicalPairPointAccuracy (Fintype.card I) k Q C κ A epsilon
  let rho := physicalPairGridAccuracy (Fintype.card I) k C κ A epsilon
  let eta := physicalPairMeanAccuracy (Fintype.card I) k Q C κ A degree epsilon
  have hd := physicalPairPointAccuracy_spec (Fintype.card I) k Q C κ hA heps
  have hr := physicalPairGridAccuracy_spec (Fintype.card I) k C κ hA heps
  have he := physicalPairMeanAccuracy_spec (Fintype.card I) k Q C κ degree hA heps
  have hd0 : 0 ≤ delta := hd.1.le
  have hr0 : 0 ≤ rho := hr.1.le
  have he0 : 0 ≤ eta := he.1.le
  have hfull := fullSmoothPairError_nonneg (Fintype.card I) k Q C κ delta hd0
  have hcap0 := residueTruncationCap_nonneg (BoundedPrime Q) degree he.1.le
  have hcap := residueTruncationCap_le_envelope (BoundedPrime Q) degree he.2.1
  have hM : 0 ≤ A ^ (2 * Fintype.card I) := by positivity
  have halloc := residual_three_term_budget hM (NNReal.coe_nonneg (smoothPairKernelCap (Fintype.card I) k C κ))
    (smoothPairErrorCoefficient_nonneg (Fintype.card I) k Q C κ)
    (NNReal.coe_nonneg (smoothPairKernelLip (Fintype.card I) k C κ))
    (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card I)
    hcap0 hcap he.1.le he.2.1 hd.1.le hr.1.le he.2.2.1 he.2.2.2 hd.2.2.1 hr.2.2
  have hpoint := fullSmoothPairError_le_linear (Fintype.card I) k Q C κ hd.1.le hd.2.1
  dsimp only
  unfold physicalResidualPairBudget
  apply le_trans _ halloc
  apply mul_le_mul (translated_box_pair_volume_le lo N H hH hside) _ (by positivity) hM
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact add_le_add hpoint le_rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem retained_physical_residual_correlation {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (k0 : J) (D r : ℕ) (anchor parLo parHi : J → ℤ)
    (x y : ∀ j, Finset.Ico (parLo j) (parHi j))
    (H : I → ℝ) {L C κ δ : ℝ} (Q : ℕ) (hH : ∀ i, 0 < H i)
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hleft : ∀ j, |((anchor j + (D : ℤ) * parLo j : ℤ) : ℝ) / L| ≤ C)
    (hright : ∀ j, |((anchor j + (D : ℤ) * parHi j : ℤ) : ℝ) / L| ≤ C)
    (hgap : κ * L ≤ (D : ℝ) * (r + 1 : ℕ))
    (hgood : ¬ affineParameterBadPair D Q r anchor (fun j => (x j).val) (fun j => (y j).val))
    (hmesh : ∀ i, 2 * C * L ^ 2 / H i ≤ δ)
    (hsmall : (4 : ℝ) ^ (2 + Fintype.card {j : J // j ≠ k0}) * smoothPairRowLipschitz k0 * δ ≤ 1 / 2)
    (origin : Option J × I → ℤ)
    (hZ : 0 < shiftedSmoothProductMass (fun z => (origin z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1))
    (lo : I → ℤ) (N : I → ℕ) (hside : ∀ i, (Q : ℝ) ≤ (N i : ℝ))
    (degree : ℕ) (f g : (I → ℤ) → ℝ)
    (hf : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x ∈ translatedIntegerBox lo N, 0 ≤ g x ∧ g x ≤ 1)
    (eta ρ modLog dimLog accLog : ℝ) (hρ : 0 ≤ ρ) (heta : eta ≤ 1)
    (hmodLog : 0 ≤ modLog) (hacc : Real.exp (-accLog) ≤ eta)
    (hQlog : (Q : ℝ) ≤ Real.exp modLog)
    (hdim : (Fintype.card I : ℝ) ≤ Real.exp dimLog)
    (hlarge : ∀ i, 4 ≤ ρ * H i) (hwhole : ∀ i, ρ * H i ≤ 2 * (N i : ℝ))
    (hlength : ∀ i, Real.exp (modLog * (2 * degree : ℕ) + accLog + dimLog + 1) ≤ ρ * H i / 4)
    (hQdegree : Q ≤ 2 ^ degree) :
    let P := normalizedBoxPartitions N H ρ hlarge hwhole
    let hpos := normalizedBoxPartitions_positive N H ρ hlarge hwhole
    |(smoothSourceFiniteWeights (fun z => (origin z : ℝ))
      (fun z : Option J × I => smoothPairCoefficientScale (H z.2) L z.1)
      (fun z => smoothPairCoefficientScale_pos (hH z.2) (zero_lt_one.trans_le hL) z.1) hZ).mean
      (fun z => physicalBoxResidual lo N P hpos (boundedPrimePower Q) degree f (smoothAffineSample (fun j => anchor j + (D : ℤ) * (x j).val) z.val) *
        physicalBoxResidual lo N P hpos (boundedPrimePower Q) degree g (smoothAffineSample (fun j => anchor j + (D : ℤ) * (y j).val) z.val))| ≤
      physicalResidualPairBudget lo N H k0 Q C κ δ degree eta ρ := by
  obtain ⟨hQ, hpivot⟩ := retained_affine_pair_geometry D Q r anchor (fun j => (x j).val) (fun j => (y j).val)
    (zero_lt_one.trans_le hL) hκ hgap hgood
  exact uniform_physical_residual_correlation
    (fun j => anchor j + (D : ℤ) * (x j).val) (fun j => anchor j + (D : ℤ) * (y j).val)
    k0 H Q hH hL hC hκ hδ hδ1
    (fun j => affineInterval_normalized_cap D (anchor j) (parLo j) (parHi j) (x j).val
      (zero_lt_one.trans_le hL) (x j).property (hleft j) (hright j))
    (fun j => affineInterval_normalized_cap D (anchor j) (parLo j) (parHi j) (y j).val
      (zero_lt_one.trans_le hL) (y j).property (hleft j) (hright j))
    hpivot hQ hmesh hsmall origin hZ lo N hside degree f g hf hg eta ρ modLog dimLog accLog hρ heta hmodLog
    hacc hQlog hdim hlarge hwhole hlength hQdegree

end Erdos3

end

section

namespace Erdos3

variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def physicalPairCoefficientLog (n d : ℕ) (P : ℝ) : ℝ :=
  30 + 2 * n * P + 2 * n + smoothPairErrorLog n d P +
    n * (5 * P + 11) + 10 * P + 4 * (2 + d)

theorem physicalPairCoefficientLog_bounds (n d : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ physicalPairCoefficientLog n d P ∧
    P ≤ physicalPairCoefficientLog n d P ∧
    6 + 2 * n * P + 2 * n + smoothPairErrorLog n d P ≤ physicalPairCoefficientLog n d P ∧
    2 + 4 * (2 + d) + P ≤ physicalPairCoefficientLog n d P ∧
    20 + 2 * n * P + 2 * n + n * (5 * P + 11) + 9 * P ≤ physicalPairCoefficientLog n d P := by
  have hF := smoothPairErrorLog_nonneg n d hP
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hnp := mul_nonneg hn hP
  unfold physicalPairCoefficientLog
  constructor
  · positivity
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem physicalPairPowerBounds (n : ℕ) {A P : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ Real.exp P) :
    A ^ (2 * n) ≤ Real.exp (2 * n * P) ∧ (2 : ℝ) ^ n ≤ Real.exp (2 * n) := by
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  constructor
  · apply (pow_le_pow_left₀ hA0 hA (2 * n)).trans_eq
    rw [← Real.exp_nat_mul]
    push_cast
    rfl
  · apply (pow_le_pow_left₀ (by norm_num) h2 n).trans_eq
    rw [← Real.exp_nat_mul]
    congr 1
    ring

theorem physicalPairPointGridAccuracy_inverse_le_exp (n : ℕ) (k : J) (Q : ℕ)
    {C κ A epsilon P : ℝ} (hP : 0 ≤ P) (hC0 : 0 ≤ C) (hκ0 : 0 < κ)
    (hA0 : 0 ≤ A) (heps0 : 0 < epsilon)
    (hn : (n : ℝ) ≤ Real.exp P) (hQ : (Q : ℝ) ≤ Real.exp P)
    (hC : C ≤ Real.exp P) (hκ : κ⁻¹ ≤ Real.exp P) (hA : A ≤ Real.exp P)
    (heps : epsilon⁻¹ ≤ Real.exp P) (hcard : (Fintype.card J : ℝ) ≤ Real.exp P)
    (hrow : (smoothPairRowLipschitz k : ℝ) ≤ Real.exp P)
    (hpow : (2 : ℝ) ^ Fintype.card {j : J // j ≠ k} ≤ Real.exp P) :
    (physicalPairPointAccuracy n k Q C κ A epsilon)⁻¹ ≤
      Real.exp (2 * physicalPairCoefficientLog n (Fintype.card {j : J // j ≠ k}) P + 2) ∧
    (physicalPairGridAccuracy n k C κ A epsilon)⁻¹ ≤
      Real.exp (2 * physicalPairCoefficientLog n (Fintype.card {j : J // j ≠ k}) P + 2) := by
  let d := Fintype.card {j : J // j ≠ k}
  have hlogs := physicalPairCoefficientLog_bounds n d hP
  obtain ⟨hM, hS⟩ := physicalPairPowerBounds n hA0 hA
  have hF := smoothPairErrorCoefficient_le_exp n k Q hP hC0 hκ0 hn hQ hC hκ hcard hrow hpow
  have hK := smoothPairKernelLip_le_exp n k hP hC0 hκ0 hn hC hκ hrow hpow
  have hm := smoothPairMeshCoefficient_le_exp k hrow
  have h6 : (6 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hF0 := smoothPairErrorCoefficient_nonneg n k Q C κ
  have heps' : epsilon⁻¹ ≤ Real.exp (physicalPairCoefficientLog n d P) :=
    heps.trans (Real.exp_le_exp.mpr hlogs.2.1)
  constructor
  · apply residualPointAccuracy_inverse_le_exp (by positivity) (by positivity) hF0 (by positivity)
      heps0 hlogs.1
    · calc
        _ ≤ Real.exp 6 * Real.exp (2 * n * P) * Real.exp (2 * n) *
            Real.exp (smoothPairErrorLog n d P) := by gcongr
        _ = Real.exp (6 + 2 * n * P + 2 * n + smoothPairErrorLog n d P) := by
          simp only [← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.mpr hlogs.2.2.1
    · calc
        _ ≤ Real.exp 2 * Real.exp (4 * (2 + (d : ℝ)) + P) := by gcongr
        _ = Real.exp (2 + 4 * (2 + (d : ℝ)) + P) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr hlogs.2.2.2.1
    · exact heps'
  · apply residualGridAccuracy_inverse_le_exp (by positivity) (by positivity) (by positivity)
      heps0 hlogs.1
    · calc
        _ ≤ Real.exp 6 * Real.exp (2 * n * P) * Real.exp (2 * n) *
            Real.exp ((n : ℝ) * (5 * P + 11) + 9 * P + 14) := by gcongr
        _ = Real.exp (20 + 2 * n * P + 2 * n + n * (5 * P + 11) + 9 * P) := by
          simp only [← Real.exp_add]
          congr 1
          ring
        _ ≤ _ := Real.exp_le_exp.mpr hlogs.2.2.2.2
    · exact heps'

noncomputable def physicalPairMeanLog (n degree : ℕ) (P : ℝ) : ℝ :=
  2 * ((degree : ℝ) * (P + 2) + 2) + 4 + 2 * n * P + n * (5 * P + 11) + P

theorem physicalPairMeanLog_bounds (n degree : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ physicalPairMeanLog n degree P ∧ P ≤ physicalPairMeanLog n degree P := by
  unfold physicalPairMeanLog
  constructor
  · positivity
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hd : (0 : ℝ) ≤ degree := Nat.cast_nonneg _
    nlinarith [mul_nonneg hn hP, mul_nonneg hd hP]

theorem physicalPairMeanAccuracy_inverse_le_exp (n degree : ℕ) (k : J) (Q : ℕ)
    {C κ A epsilon P : ℝ} (hP : 0 ≤ P) (hC0 : 0 ≤ C) (hκ0 : 0 < κ)
    (hA0 : 0 ≤ A) (heps0 : 0 < epsilon) (hQ : (Q : ℝ) ≤ Real.exp P)
    (hC : C ≤ Real.exp P) (hκ : κ⁻¹ ≤ Real.exp P) (hA : A ≤ Real.exp P)
    (heps : epsilon⁻¹ ≤ Real.exp P)
    (hpow : (2 : ℝ) ^ Fintype.card {j : J // j ≠ k} ≤ Real.exp P) :
    (physicalPairMeanAccuracy n k Q C κ A degree epsilon)⁻¹ ≤
      Real.exp (2 * physicalPairMeanLog n degree P + 2) := by
  have hlogs := physicalPairMeanLog_bounds n degree hP
  have hpower := (physicalPairPowerBounds n hA0 hA).1
  have hK := smoothPairKernelCap_le_exp n k hP hC0 hκ0 hC hκ hpow
  have hcount : (Fintype.card (BoundedPrime Q) : ℝ) ≤ Real.exp P :=
    (Nat.cast_le.mpr (boundedPrime_card_le Q)).trans hQ
  have hV := residualCapEnvelope_le_exp degree hP hcount
  have hV0 := zero_le_one.trans (residualCapEnvelope_one_le (BoundedPrime Q) degree)
  have h3 : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hprod : 3 * A ^ (2 * n) * (smoothPairKernelCap n k C κ : ℝ) ≤
      Real.exp (3 + 2 * n * P + n * (5 * P + 11)) := by
    calc
      _ ≤ Real.exp 3 * Real.exp (2 * n * P) * Real.exp ((n : ℝ) * (5 * P + 11)) := by gcongr
      _ = _ := by simp only [← Real.exp_add]
  have hsum := one_add_le_exp_succ (by positivity : 0 ≤ 3 + 2 * n * P + n * (5 * P + 11)) hprod
  apply residualMeanAccuracy_inverse_le_exp (by positivity) (by positivity) heps0 hlogs.1
  · calc
      _ ≤ (Real.exp ((degree : ℝ) * (P + 2) + 2)) ^ 2 *
          Real.exp ((3 + 2 * n * P + n * (5 * P + 11)) + 1) := by gcongr
      _ = Real.exp (2 * ((degree : ℝ) * (P + 2) + 2) + 4 + 2 * n * P + n * (5 * P + 11)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by unfold physicalPairMeanLog; linarith)
  · exact heps.trans (Real.exp_le_exp.mpr hlogs.2)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.StableReferenceMean
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem residuePrimeCoordinateCell_lcm_nonempty {ι σ : Type*} [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (lo : σ → ℤ) (N : σ → ℕ) (M : ℕ) (a : σ → ℤ)
    (q : ι → ℕ) (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (K : Finset ι) (base : ∀ i, σ → ZMod (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base) :
    Nonempty (IntegerResidueBox lo (fun j => lo j + N j)
      (fun _ => (M.lcm (∏ i ∈ K, q i) : ℤ)) (fun j => (u.val j).val)) :=
  ⟨residuePrimeCoordinateCell_lcmEquiv lo N M a q hpair K base u u⟩

theorem selectedCombined_coprime_outside {ι : Type*} [DecidableEq ι]
    (q : ι → ℕ) (hpair : Pairwise (fun i j => (q i).Coprime (q j))) (M : ℕ) (K : Finset ι)
    (hcop : ∀ i ∉ K, M.Coprime (q i)) (j : ι) (hj : j ∉ K) :
    (M.lcm (∏ i ∈ K, q i)).Coprime (q j) := by
  have hK : (∏ i ∈ K, q i).Coprime (q j) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro i hi
    exact hpair (fun heq => hj (heq ▸ hi))
  exact Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul M _)
    (Nat.coprime_mul_iff_left.mpr ⟨hcop j hj, hK⟩)

theorem PrimeRefinementUpperBound.outside {ι σ : Type*} [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] {h g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ}
    {M : ℕ} {q : ι → ℕ} {r : ℕ} {level ε δ : ℝ} {K : Finset ι}
    {base : ∀ i, σ → ZMod (q i)}
    (hupper : PrimeRefinementUpperBound h g lo N M a q r level ε δ K base)
    (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (S : Finset {i // i ∉ K}) (hS : S.card ≤ r)
    (x : ∀ i : {i // i ∉ K}, σ → ZMod (q i.val))
    (hne : Nonempty (ResiduePrimeCoordinateCell lo N (M.lcm (∏ i ∈ K, q i))
      (fun j => (u.val j).val) (fun i : {i // i ∉ K} => q i.val) S x)) :
    (residuePrimeCoordinateMean h lo N (M.lcm (∏ i ∈ K, q i))
      (fun j => (u.val j).val) (fun i : {i // i ∉ K} => q i.val) S x).re ≤
      level * (residuePrimeCoordinateMean g lo N M a q K base).re + ε + level * δ := by
  classical
  let y := CoordinateDecisionTree.outsideAssignment K base x
  have hy : ∀ i ∈ K, y i = base i := by
    intro i hi
    simp only [y, CoordinateDecisionTree.outsideAssignment, hi, dite_true]
  have hout : (fun i : {i // i ∉ K} => y i.val) = x := by
    funext i
    simp only [y, CoordinateDecisionTree.outsideAssignment, i.property, dite_false]
  have hdis : Disjoint K (S.image Subtype.val) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hj
    exact j.property (heq ▸ hi)
  have hcard : (S.image Subtype.val).card ≤ r := Finset.card_image_le.trans hS
  have hne' : Nonempty (ResiduePrimeCoordinateCell lo N (M.lcm (∏ i ∈ K, q i))
      (fun j => (u.val j).val) (fun i : {i // i ∉ K} => q i.val) S (fun i => y i.val)) := by
    rw [hout]
    exact hne
  obtain ⟨v⟩ := hne'
  have hneOriginal : Nonempty (ResiduePrimeCoordinateCell lo N M a q (K ∪ S.image Subtype.val) y) :=
    ⟨(residuePrimeCoordinateOutsideEquiv lo N M a q hpair K base u S y hy).symm v⟩
  have hu := hupper (S.image Subtype.val) hdis hcard y hy hneOriginal
  rw [residuePrimeCoordinateMean_outside h lo N M a q hpair K base u S y hy, hout] at hu
  exact hu

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem ResiduePrimeCoordinateStable.outside_mean_close {ι σ : Type*} [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] {g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ}
    {M : ℕ} {q : ι → ℕ} {r : ℕ} {δ : ℝ} {K : Finset ι}
    {base : ∀ i, σ → ZMod (q i)}
    (hstable : ResiduePrimeCoordinateStable g lo N M a q r δ K base)
    (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (S : Finset {i // i ∉ K}) (hS : S.card ≤ r)
    (x : ∀ i : {i // i ∉ K}, σ → ZMod (q i.val))
    (hne : Nonempty (ResiduePrimeCoordinateCell lo N (M.lcm (∏ i ∈ K, q i))
      (fun j => (u.val j).val) (fun i : {i // i ∉ K} => q i.val) S x)) :
    ‖residuePrimeCoordinateMean g lo N M a q K base -
      residuePrimeCoordinateMean g lo N (M.lcm (∏ i ∈ K, q i))
        (fun j => (u.val j).val) (fun i : {i // i ∉ K} => q i.val) S x‖ ≤ δ := by
  classical
  let y := CoordinateDecisionTree.outsideAssignment K base x
  have hy : ∀ i ∈ K, y i = base i := by
    intro i hi
    simp only [y, CoordinateDecisionTree.outsideAssignment, hi, dite_true]
  have hout : (fun i : {i // i ∉ K} => y i.val) = x := by
    funext i
    simp only [y, CoordinateDecisionTree.outsideAssignment, i.property, dite_false]
  have hdis : Disjoint K (S.image Subtype.val) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hj
    exact j.property (heq ▸ hi)
  have hcard : (S.image Subtype.val).card ≤ r := Finset.card_image_le.trans hS
  have hne' : Nonempty (ResiduePrimeCoordinateCell lo N (M.lcm (∏ i ∈ K, q i))
      (fun j => (u.val j).val) (fun i : {i // i ∉ K} => q i.val) S (fun i => y i.val)) := by
    rw [hout]
    exact hne
  obtain ⟨v⟩ := hne'
  have hneOriginal : Nonempty (ResiduePrimeCoordinateCell lo N M a q (K ∪ S.image Subtype.val) y) :=
    ⟨(residuePrimeCoordinateOutsideEquiv lo N M a q hpair K base u S y hy).symm v⟩
  have hs := hstable (S.image Subtype.val) hdis hcard y hy hneOriginal
  rw [residuePrimeCoordinateMean_outside g lo N M a q hpair K base u S y hy, hout] at hs
  exact hs

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem ResiduePrimeCoordinateStable.reference_density_close {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {g : (σ → ℤ) → ℂ} {lo a : σ → ℤ} {N : σ → ℕ} {M : ℕ} {q : ι → ℕ}
    [∀ i, NeZero (q i)] {r : ℕ} {δ : ℝ} {K : Finset ι}
    {base : ∀ i, σ → ZMod (q i)}
    (hstable : ResiduePrimeCoordinateStable g lo N M a q r δ K base)
    (hM : 0 < M) (hpair : Pairwise (fun i j => (q i).Coprime (q j)))
    (hcop : ∀ i ∉ K, M.Coprime (q i))
    (u : ResiduePrimeCoordinateCell lo N M a q K base)
    (C : ℝ) (hC : 0 ≤ C) (hg : ∀ z ∈ translatedIntegerBox lo N, |(g z).re| ≤ C)
    (S : Finset {i // i ∉ K}) (hS : S.card ≤ r)
    (x : ∀ i : {i // i ∉ K}, σ → ZMod (q i.val))
    (hsmall : (∑ j, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
      residueIndexLength (lo j) (lo j + N j) (M.lcm (∏ i ∈ K, q i)) ((u.val j).val)) < 1 / 2) :
    |productConditionalMean (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val)) S
      (residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i)) (fun j => (u.val j).val)
        (residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u)
        (fun i : {i // i ∉ K} => q i.val) (fun z => (g z).re)) x -
          (residuePrimeCoordinateMean g lo N M a q K base).re| ≤
      δ + (2 * ∑ j, ((∏ i ∈ S, q i.val : ℕ) : ℝ) /
        residueIndexLength (lo j) (lo j + N j) (M.lcm (∏ i ∈ K, q i)) ((u.val j).val)) * C := by
  have hQ : 0 < M.lcm (∏ i ∈ K, q i) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero hM.ne'
      (Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (q i)))).ne')
  have hQcop : ∀ i : {i // i ∉ K}, (M.lcm (∏ k ∈ K, q k)).Coprime (q i.val) :=
    fun i => selectedCombined_coprime_outside q hpair M K hcop i.val i.property
  have hpair' : Pairwise (fun i j : {i // i ∉ K} => (q i.val).Coprime (q j.val)) :=
    fun i j hij => hpair (fun heq => hij (Subtype.ext heq))
  have hbase := residuePrimeCoordinateCell_lcm_nonempty lo N M a q hpair K base u
  have hne := residuePrimeCoordinateCell_nonempty_of_small lo N (M.lcm (∏ i ∈ K, q i))
    (fun j => (u.val j).val) hbase (fun i : {i // i ∉ K} => q i.val) hQ hQcop hpair' S x hsmall
  have hs := hstable.outside_mean_close hpair u S hS x hne
  have hsre := (Complex.abs_re_le_norm _).trans hs
  rw [Complex.sub_re, abs_sub_comm] at hsre
  have he := residuePrimeCoordinateDensity_conditional_error lo N (M.lcm (∏ i ∈ K, q i))
    (fun j => (u.val j).val) hbase (fun i : {i // i ∉ K} => q i.val) hQ hQcop hpair'
    (fun z => (g z).re) C hC hg S x hsmall.le
  rw [← residuePrimeCoordinateMean_re] at he
  let v := (residuePrimeCoordinateMean g lo N M a q K base).re
  let G := (residuePrimeCoordinateMean g lo N (M.lcm (∏ i ∈ K, q i))
    (fun j => (u.val j).val) (fun i : {i // i ∉ K} => q i.val) S x).re
  let R := productConditionalMean
    (primeCoordinateReference (σ := σ) (fun i : {i // i ∉ K} => q i.val)) S
    (residuePrimeCoordinateDensity lo N (M.lcm (∏ i ∈ K, q i)) (fun j => (u.val j).val)
      hbase (fun i : {i // i ∉ K} => q i.val) (fun z => (g z).re)) x
  change |G - v| ≤ δ at hsre
  change |R - G| ≤ _ at he
  change |R - v| ≤ _
  calc
    |R - v| = |(R - G) + (G - v)| := by congr 1; ring
    _ ≤ |R - G| + |G - v| := abs_add_le _ _
    _ ≤ _ := by linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineResidueAccuracy
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def affineComparisonAccuracyLog (b : ℕ) (P L T : ℝ) : ℝ :=
  (P + 3) ^ 3 + 2 * (b : ℝ) * (P + 2) + L + T + 4

noncomputable def affineComparisonAccuracy (b : ℕ) (P L T : ℝ) : ℝ :=
  Real.exp (-affineComparisonAccuracyLog b P L T)

theorem affineComparisonAccuracy_bounds {P L T level : ℝ} (b : ℕ)
    (hP : 0 ≤ P) (hL : 0 ≤ L) (hT : 0 ≤ T) (hlevel : Real.exp (-L) ≤ level) :
    0 < affineComparisonAccuracy b P L T ∧ affineComparisonAccuracy b P L T < 1 ∧
    affineComparisonAccuracy b P L T ≤ Real.exp (-T) / 8 ∧
    affineComparisonAccuracy b P L T ≤ level * Real.exp (-T) / 8 ∧
    affineComparisonAccuracy b P L T ≤ (1 / 2) * Real.exp (-((P + 3) ^ 3)) := by
  have hp : 0 ≤ (P + 3) ^ 3 := by positivity
  have hb : 0 ≤ 2 * (b : ℝ) * (P + 2) := by positivity
  have hpos : 0 < affineComparisonAccuracyLog b P L T := by
    unfold affineComparisonAccuracyLog
    linarith
  refine ⟨Real.exp_pos _, ?_, ?_, ?_, ?_⟩
  · exact Real.exp_lt_one_iff.mpr (by linarith)
  · exact exp_neg_le_exp_neg_div_eight (by unfold affineComparisonAccuracyLog; linarith)
  · calc
      _ ≤ Real.exp (-(L + T)) / 8 :=
        exp_neg_le_exp_neg_div_eight (by unfold affineComparisonAccuracyLog; linarith)
      _ ≤ level * Real.exp (-T) / 8 := by
        rw [neg_add, Real.exp_add]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlevel (Real.exp_pos _).le) (by norm_num)
  · exact exp_neg_le_half_exp_neg (by unfold affineComparisonAccuracyLog; linarith)

theorem affineComparisonAccuracy_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P L T : ℝ} (b : ℕ) (hP : 0 ≤ P) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hcount : (Fintype.card ι : ℝ) ≤ Real.exp P) :
    2 * affineComparisonAccuracy b P L T * ((lowDegreeCoordinateSets ι b).card : ℝ) ^ 2 *
      (4 : ℝ) ^ b * (1 + affineComparisonAccuracy b P L T) ^ 2 ≤ Real.exp (-T) := by
  let η := affineComparisonAccuracy b P L T
  have he := affineComparisonAccuracy_bounds (level := Real.exp (-L)) b hP hL hT le_rfl
  have hη0 : 0 < η := he.1
  have hη1 : η < 1 := he.2.1
  have hc := lowDegreeCoordinateSets_card_le_exp hP hcount b
  have hc2 : ((lowDegreeCoordinateSets ι b).card : ℝ) ^ 2 ≤
      Real.exp (2 * (b : ℝ) * (P + 1)) := by
    calc
      _ ≤ (Real.exp ((b : ℝ) * (P + 1))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hfour : (4 : ℝ) ≤ Real.exp 2 := by
    calc
      4 = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) htwo 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hp4 : (4 : ℝ) ^ b ≤ Real.exp (2 * (b : ℝ)) := by
    exact (pow_le_pow_left₀ (by norm_num) hfour b).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have hsq : (1 + η) ^ 2 ≤ 4 := by nlinarith
  have hsmall : η ≤ Real.exp (-(2 * (b : ℝ) * (P + 2) + T)) / 8 := by
    apply exp_neg_le_exp_neg_div_eight
    unfold affineComparisonAccuracyLog
    have hp : 0 ≤ (P + 3) ^ 3 := by positivity
    linarith
  change 2 * η * _ ^ 2 * _ ^ b * (1 + η) ^ 2 ≤ _
  calc
    _ ≤ 2 * η * Real.exp (2 * (b : ℝ) * (P + 1)) * Real.exp (2 * (b : ℝ)) * 4 := by gcongr
    _ = 8 * η * (Real.exp (2 * (b : ℝ) * (P + 1)) * Real.exp (2 * (b : ℝ))) := by ring
    _ = 8 * η * Real.exp (2 * (b : ℝ) * (P + 2)) := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ 8 * (Real.exp (-(2 * (b : ℝ) * (P + 2) + T)) / 8) * Real.exp (2 * (b : ℝ) * (P + 2)) := by gcongr
    _ = Real.exp (-(2 * (b : ℝ) * (P + 2) + T)) * Real.exp (2 * (b : ℝ) * (P + 2)) := by ring
    _ = Real.exp (-T) := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.PhysicalResidueWindowSiteMask
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel
open scoped BigOperators Classical

variable {K X α : Type*} [Fintype K] [Fintype X] [Fintype α]
variable (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
variable (residue : Option K × X → ℤ) (q : X → ℕ) (H : X → ℝ) (radius : ℝ)

noncomputable def physicalResidueWindowSiteMask (s : Finset α) (u : X → ℤ) : ℂ :=
  starVertexSiteFactor (fun i v => if ∀ x,
    |(((v x - physicalCubeVertexValue (physicalCubeRootDifferences root D base residue)
      (spatialStarVertex i) x) / (q x : ℤ) : ℤ) : ℝ)| ≤ H x * radius then 1 else 0) s u

theorem physicalResidueWindowSiteMask_bound (s : Finset α) (u : X → ℤ) :
    ‖physicalResidueWindowSiteMask root D base residue q H radius s u‖ ≤ 1 := by
  apply starVertexSiteFactor_bound
  intro i v
  split_ifs <;> norm_num

theorem physicalResidueWindowSiteMask_prod_reconstruction
    (hq : ∀ x, 0 < q x) (v : X → (Unit ⊕ α) → ℤ) :
    (∏ s, physicalResidueWindowSiteMask root D base residue q H radius s
      (physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v) s)) =
      if v ∈ spatialWindow H radius then 1 else 0 := by
  simp only [physicalResidueWindowSiteMask, starVertexSiteFactor_prod]
  have he (i : Unit ⊕ α) (x : X) :
      ((physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v)
        (spatialStarVertex i) x - physicalCubeVertexValue (physicalCubeRootDifferences root D base residue)
          (spatialStarVertex i) x) / (q x : ℤ)) = spatialStar (v x) i := by
    rw [physicalCubeVertexValue_residueReconstruction, add_sub_cancel_left,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast (hq x).ne'), physicalCubeVertexValue_star]
  simp only [he]
  by_cases hv : v ∈ spatialWindow H radius
  · rw [ite_eq_left hv]
    apply Finset.prod_eq_one
    intro i _
    exact ite_eq_left (fun x => (mem_spatialWindow_iff H radius v).mp hv x i)
  · rw [ite_eq_right hv]
    have hn : ¬ ∀ i x, |((spatialStar (v x) i : ℤ) : ℝ)| ≤ H x * radius := by
      intro h
      exact hv ((mem_spatialWindow_iff H radius v).mpr (fun x i => h i x))
    push Not at hn
    obtain ⟨i, x, hx⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right (fun h => (not_le_of_gt hx) (h x))

variable [DecidableEq X]

theorem physicalResidueWindow_masked_sum_eq_box_sum
    {dim : ℕ} (D : Matrix (Fin dim) K ℤ) (N : X → ℕ) (hq : ∀ x, 0 < q x)
    (f : Finset (Fin dim) → (X → ℤ) → ℂ)
    (hbox : ∀ u, (∏ s, f s (physicalCubeVertexValue u s)) ≠ 0 →
      ∀ s, physicalCubeVertexValue u s ∈ integerBox N)
    (hresidue : ∀ u, (∏ s, f s (physicalCubeVertexValue u s)) ≠ 0 →
      u ∈ Set.range (physicalResidueReconstruction root D base residue q)) :
    (∑ v ∈ spatialWindow H radius,
      ∏ s, f s (physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v) s)) =
      ∑ u ∈ physicalIntegerBoxCubes N dim,
        ∏ s, physicalResidueWindowSiteMask root D base residue q H radius s (physicalCubeVertexValue u s) *
          f s (physicalCubeVertexValue u s) := by
  let mask := physicalResidueWindowSiteMask root D base residue q H radius
  let φ := fun u => ∏ s, mask s (physicalCubeVertexValue u s) * f s (physicalCubeVertexValue u s)
  have hnonzero (u) (hu : φ u ≠ 0) : (∏ s, f s (physicalCubeVertexValue u s)) ≠ 0 := by
    dsimp only [φ] at hu
    rw [Finset.prod_mul_distrib] at hu
    exact (mul_ne_zero_iff.mp hu).2
  have hpull (v) : φ (physicalResidueReconstruction root D base residue q v) =
      (if v ∈ spatialWindow H radius then 1 else 0) *
        ∏ s, f s (physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v) s) := by
    dsimp only [φ, mask]
    rw [Finset.prod_mul_distrib, physicalResidueWindowSiteMask_prod_reconstruction root D base residue q H radius hq]
  calc
    _ = ∑ v ∈ spatialWindow H radius, φ (physicalResidueReconstruction root D base residue q v) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [hpull, ite_eq_left hv, one_mul]
    _ = _ := physicalResidueWindow_sum_eq_box_sum root D base residue q N hq (spatialWindow H radius) φ
      (fun v _ hv => hbox _ (hnonzero _ hv))
      (fun v hv => by rw [hpull, ite_eq_right hv, zero_mul])
      (fun u hu => hresidue u (hnonzero u hu))

theorem physicalResidueWindow_norm_le_cube_mean
    {dim : ℕ} (D : Matrix (Fin dim) K ℤ) (N : X → ℕ) (hq : ∀ x, 0 < q x)
    (f : Finset (Fin dim) → (X → ℤ) → ℂ)
    (hbox : ∀ u, (∏ s, f s (physicalCubeVertexValue u s)) ≠ 0 →
      ∀ s, physicalCubeVertexValue u s ∈ integerBox N)
    (hresidue : ∀ u, (∏ s, f s (physicalCubeVertexValue u s)) ≠ 0 →
      u ∈ Set.range (physicalResidueReconstruction root D base residue q))
    {volume C : ℝ} (hvolume : 0 < volume)
    (hratio : (integerBoxCubeCount N dim : ℝ) / volume ≤ C) :
    ‖(∑ v ∈ spatialWindow H radius,
      ∏ s, f s (physicalCubeVertexValue (physicalResidueReconstruction root D base residue q v) s)) /
        (volume : ℂ)‖ ≤
      C * ‖𝔼 cube : SupportedCube dim (integerBox N : Set (X → ℤ)),
        let u := (physicalCubeParametersEquiv X dim).symm cube.val
        ∏ s, physicalResidueWindowSiteMask root D base residue q H radius s (physicalCubeVertexValue u s) *
          f s (physicalCubeVertexValue u s)‖ := by
  rw [physicalResidueWindow_masked_sum_eq_box_sum root base residue q H radius D N hq f hbox hresidue,
    physicalIntegerBoxCubes_sum_eq_count_mul_mean]
  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hvolume.le]
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hratio (norm_nonneg _)

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalL1SourceAccuracy
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def l1SourceAccuracy (target spatialCap spatialVolume : ℝ) : ℝ :=
  Real.exp (-(target + spatialCap + spatialVolume + 8))

theorem l1SourceAccuracy_pos (target spatialCap spatialVolume : ℝ) :
    0 < l1SourceAccuracy target spatialCap spatialVolume := Real.exp_pos _

theorem l1SourceAccuracy_inv (target spatialCap spatialVolume : ℝ) :
    (l1SourceAccuracy target spatialCap spatialVolume)⁻¹ =
      Real.exp (target + spatialCap + spatialVolume + 8) := by
  unfold l1SourceAccuracy
  rw [← Real.exp_neg, neg_neg]

theorem l1Source_error_le_exp
    {target spatialCap spatialVolume Cψ factor window E δ η ε εtrunc : ℝ}
    (hC0 : 0 ≤ Cψ) (hC : Cψ ≤ Real.exp spatialCap)
    (hf0 : 0 ≤ factor) (hf : factor ≤ Real.exp spatialVolume)
    (hw0 : 0 ≤ window) (hw : window ≤ Real.exp spatialVolume)
    (hE : E ≤ l1SourceAccuracy target spatialCap spatialVolume)
    (hδ : δ ≤ l1SourceAccuracy target spatialCap spatialVolume)
    (hη : η ≤ l1SourceAccuracy target spatialCap spatialVolume)
    (hε : ε ≤ l1SourceAccuracy target spatialCap spatialVolume)
    (ht : εtrunc ≤ l1SourceAccuracy target spatialCap spatialVolume) :
    Cψ * (factor * (E + 2 * δ + (2 * η + ε)) + window * εtrunc) ≤ Real.exp (-target) := by
  let e := l1SourceAccuracy target spatialCap spatialVolume
  have he : 0 ≤ e := (l1SourceAccuracy_pos _ _ _).le
  have hsum : E + 2 * δ + (2 * η + ε) ≤ 6 * e := by dsimp only [e]; linarith
  have hfirst : factor * (E + 2 * δ + (2 * η + ε)) ≤ Real.exp spatialVolume * (6 * e) :=
    (mul_le_mul_of_nonneg_left hsum hf0).trans (mul_le_mul_of_nonneg_right hf (by positivity))
  have hsecond : window * εtrunc ≤ Real.exp spatialVolume * e :=
    (mul_le_mul_of_nonneg_left ht hw0).trans (mul_le_mul_of_nonneg_right hw he)
  have hb : factor * (E + 2 * δ + (2 * η + ε)) + window * εtrunc ≤
      7 * Real.exp spatialVolume * e := by linarith
  have h7 : (7 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  calc
    _ ≤ Real.exp spatialCap * (7 * Real.exp spatialVolume * e) :=
      (mul_le_mul_of_nonneg_left hb hC0).trans (mul_le_mul_of_nonneg_right hC (by positivity))
    _ ≤ Real.exp spatialCap * (Real.exp 8 * Real.exp spatialVolume * e) := by gcongr
    _ = _ := by
      dsimp only [e, l1SourceAccuracy]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

theorem l1Source_error_le_exp_of_joint_bound
    {target budget Cψ factor window E δ η ε εtrunc : ℝ}
    (hC0 : 0 ≤ Cψ) (hf0 : 0 ≤ factor) (hw0 : 0 ≤ window)
    (hf : Cψ * factor ≤ Real.exp budget) (hw : Cψ * window ≤ Real.exp budget)
    (hE : E ≤ l1SourceAccuracy target budget 0)
    (hδ : δ ≤ l1SourceAccuracy target budget 0)
    (hη : η ≤ l1SourceAccuracy target budget 0)
    (hε : ε ≤ l1SourceAccuracy target budget 0)
    (ht : εtrunc ≤ l1SourceAccuracy target budget 0) :
    Cψ * (factor * (E + 2 * δ + (2 * η + ε)) + window * εtrunc) ≤ Real.exp (-target) := by
  let e := l1SourceAccuracy target budget 0
  have he : 0 ≤ e := (l1SourceAccuracy_pos _ _ _).le
  have hsum : E + 2 * δ + (2 * η + ε) ≤ 6 * e := by dsimp only [e]; linarith
  have hfirst : (Cψ * factor) * (E + 2 * δ + (2 * η + ε)) ≤ Real.exp budget * (6 * e) :=
    (mul_le_mul_of_nonneg_left hsum (mul_nonneg hC0 hf0)).trans
      (mul_le_mul_of_nonneg_right hf (by positivity))
  have hsecond : (Cψ * window) * εtrunc ≤ Real.exp budget * e :=
    (mul_le_mul_of_nonneg_left ht (mul_nonneg hC0 hw0)).trans (mul_le_mul_of_nonneg_right hw he)
  have h7 : (7 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  calc
    _ ≤ 7 * Real.exp budget * e := by nlinarith only [hfirst, hsecond]
    _ ≤ Real.exp 8 * Real.exp budget * e := by gcongr
    _ = _ := by
      dsimp only [e, l1SourceAccuracy]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators

theorem physicalWindowFactor_le_referenceFactor (dim : ℕ) (X : Type*) [Fintype X]
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L) :
    (9 : ℝ) ^ Fintype.card (X × (Unit ⊕ Fin dim)) *
      (((1 + W) / L) ^ dim) ^ Fintype.card X ≤
    (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / L) ^ dim) ^ Fintype.card X := by
  have hc : Fintype.card (X × (Unit ⊕ Fin dim)) = Fintype.card (Option (Fin dim) × X) := by
    simp [Nat.add_comm, Nat.mul_comm]
  rw [hc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9)
  apply (le_div_iff₀ smoothProbabilityProfile_pos_zero).mpr
  linarith [(smoothProbabilityProfile_range 0).2]

theorem physicalL1Source_error_le_exp {G : Type*} [Fintype G] (dim : ℕ)
    (X : Type*) [Fintype X] (selection : Fin dim ↪ G) {M period : ℕ} {P D W L target : ℝ}
    (hP : 0 ≤ P) (hM : 0 < M) (hMP : (M : ℝ) ≤ Real.exp P)
    (hperiod : (period : ℝ) ≤ Real.exp (P ^ 2))
    (hdim : ((dim + 1 : ℕ) : ℝ) ≤ P) (hG : (Fintype.card G : ℝ) ≤ P)
    (hX : (Fintype.card X : ℝ) ≤ P) (hL : 1 ≤ L) (hW : 0 ≤ W)
    (hD : D ≤ Real.exp P) (hWL : W ≤ D * L)
    {E δ η ε εtrunc : ℝ}
    (hE : E ≤ l1SourceAccuracy target (coefficientErrorSpatialLog P) 0)
    (hδ : δ ≤ l1SourceAccuracy target (coefficientErrorSpatialLog P) 0)
    (hη : η ≤ l1SourceAccuracy target (coefficientErrorSpatialLog P) 0)
    (hε : ε ≤ l1SourceAccuracy target (coefficientErrorSpatialLog P) 0)
    (ht : εtrunc ≤ l1SourceAccuracy target (coefficientErrorSpatialLog P) 0) :
    let Cψ := ((period : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / L) ^ dim) ^ Fintype.card X
    let window := (9 : ℝ) ^ Fintype.card (X × (Unit ⊕ Fin dim)) *
      (((1 + W) / L) ^ dim) ^ Fintype.card X
    Cψ * (factor * (E + 2 * δ + (2 * η + ε)) + window * εtrunc) ≤ Real.exp (-target) := by
  intro Cψ factor window
  have hC : 0 ≤ Cψ := pow_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (anisotropicSpatialDensityCap_nonneg selection (one_div_nonneg.mpr (Nat.cast_nonneg _)))) _
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hratio : 0 ≤ (1 + W) / L := div_nonneg (by linarith) hL0.le
  have hf0 : 0 ≤ factor := mul_nonneg (pow_nonneg (div_nonneg (by norm_num)
    smoothProbabilityProfile_pos_zero.le) _) (pow_nonneg (pow_nonneg hratio _) _)
  have hw0 : 0 ≤ window := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (pow_nonneg hratio _) _)
  have hf := (coefficientErrorSpatialFactor_exp_bound dim X selection hP hM hMP hperiod
    hdim hG hX hL hW hD hWL).2
  have hw : Cψ * window ≤ Real.exp (coefficientErrorSpatialLog P) :=
    (mul_le_mul_of_nonneg_left (physicalWindowFactor_le_referenceFactor dim X hW hL0) hC).trans hf
  exact l1Source_error_le_exp_of_joint_bound hC hf0 hw0 hf hw hE hδ hη hε ht

theorem physicalL1Source_error_le_exp_of_precision {G : Type*} [Fintype G] (dim : ℕ)
    (X : Type*) [Fintype X] (selection : Fin dim ↪ G) {M period : ℕ} {P D W L target precision : ℝ}
    (hP : 0 ≤ P) (hM : 0 < M) (hMP : (M : ℝ) ≤ Real.exp P)
    (hperiod : (period : ℝ) ≤ Real.exp (P ^ 2))
    (hdim : ((dim + 1 : ℕ) : ℝ) ≤ P) (hG : (Fintype.card G : ℝ) ≤ P)
    (hX : (Fintype.card X : ℝ) ≤ P) (hL : 1 ≤ L) (hW : 0 ≤ W)
    (hD : D ≤ Real.exp P) (hWL : W ≤ D * L)
    (hprecision : target + coefficientErrorSpatialLog P + 8 ≤ precision)
    {η ε εtrunc : ℝ}
    (hη : η ≤ Real.exp (-precision)) (hε : ε ≤ Real.exp (-precision))
    (ht : εtrunc ≤ Real.exp (-precision)) :
    let Cψ := ((period : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / L) ^ dim) ^ Fintype.card X
    let window := (9 : ℝ) ^ Fintype.card (X × (Unit ⊕ Fin dim)) *
      (((1 + W) / L) ^ dim) ^ Fintype.card X
    Cψ * (factor * (Real.exp (-precision) + 2 * Real.exp (-precision) + (2 * η + ε)) +
      window * εtrunc) ≤ Real.exp (-target) := by
  have ha : Real.exp (-precision) ≤ l1SourceAccuracy target (coefficientErrorSpatialLog P) 0 := by
    unfold l1SourceAccuracy
    apply Real.exp_le_exp.mpr
    linarith
  exact physicalL1Source_error_le_exp dim X selection hP hM hMP hperiod hdim hG hX hL hW hD hWL
    ha ha (hη.trans ha) (hε.trans ha) (ht.trans ha)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NormalizedNativeUniformBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

noncomputable def NativeSampleModel.weaken {σ X : Type*} {w : σ → ℕ}
    {degree : ℕ} {p q : ℝ} {sample : X → σ → ℤ} {f : X → ℂ}
    (F : NativeSampleModel w degree p sample f) (hpq : p ≤ q) :
    NativeSampleModel w degree q sample f :=
  { F with complexity := F.complexity.mono hpq }

namespace VectorPolynomial

theorem normalized_native_detection_mono
    {X : Type*} [Fintype X] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (N : X → ℕ) (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    {Y : Type*} [Fintype Y] (sample : Y → X → ℤ) (r : FiniteProbabilityWeights Y)
    (signal : Y → ℂ) (s : ℕ)
    {periodCap coverCap periodCap' coverCap' C C' : ℝ} {L L' : ℝ≥0}
    (hperiod : periodCap ≤ periodCap') (hcover : coverCap ≤ coverCap')
    (hL : L ≤ L') (hC : C ≤ C')
    (hdetect : ∃ W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L,
      ∃ f : Y → ℂ,
        Nonempty (NativeSampleModel (fun _ : X => 1) s C sample f) ∧
        Real.exp (-C) ≤ ‖r.correlation signal (fun u => star (W.eval N p (sample u)) * f u)‖) :
    ∃ W : NormalizedPolynomialTwist X (Σ j, J j) periodCap' coverCap' L',
      ∃ f : Y → ℂ,
        Nonempty (NativeSampleModel (fun _ : X => 1) s C' sample f) ∧
        Real.exp (-C') ≤ ‖r.correlation signal (fun u => star (W.eval N p (sample u)) * f u)‖ := by
  obtain ⟨W, f, ⟨F⟩, hc⟩ := hdetect
  exact ⟨W.mono hperiod hcover hL, f, ⟨F.weaken hC⟩,
    (Real.exp_le_exp.mpr (neg_le_neg hC)).trans hc⟩

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

theorem exists_normalizedNative_uniform_budget (m Anorm Anative : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {B P E analytic gain mass spatial volume coverLog : ℝ} {nX : ℕ},
      0 ≤ B → P ∈ Set.Icc 0 B → E ∈ Set.Icc 0 B → analytic ∈ Set.Icc 0 B →
      gain ∈ Set.Icc 0 B → mass ∈ Set.Icc 0 B → spatial ∈ Set.Icc 0 B →
      volume ∈ Set.Icc 0 B → coverLog ≤ B → (nX : ℝ) ≤ B →
      let budget := (B + A) ^ A
      (((m + 1 : ℕ) : ℝ) * P + nX * P ≤ budget) ∧
      coverLog ≤ budget ∧
      (P + E + analytic + Anorm) ^ Anorm ≤ budget ∧
      (gain + 8 + mass + spatial + volume + 2) ^ Anative ≤ budget := by
  let X : Polynomial ℕ := Polynomial.X
  let poly : Polynomial ℕ := (m + 1 : ℕ) * X + X ^ 2 + X +
    (3 * X + Polynomial.C Anorm) ^ Anorm + (4 * X + 10) ^ Anative
  obtain ⟨A, hA, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨A, hA, ?_⟩
  intro B P E analytic gain mass spatial volume coverLog nX hB hP hE ha hg hm hs hv hc hn budget
  have hsum : ((m + 1 : ℕ) : ℝ) * B + B ^ 2 + B +
      (3 * B + Anorm) ^ Anorm + (4 * B + 10) ^ Anative ≤ budget := by
    simpa [poly, X, Polynomial.eval₂_pow] using hbound B hB
  have hnorm0 : 0 ≤ (3 * B + Anorm) ^ Anorm := by positivity
  have hnative0 : 0 ≤ (4 * B + 10) ^ Anative := by positivity
  have hperiod0 : 0 ≤ ((m + 1 : ℕ) : ℝ) * B := by positivity
  have hperiod : ((m + 1 : ℕ) : ℝ) * P + nX * P ≤ ((m + 1 : ℕ) : ℝ) * B + B ^ 2 := by
    rw [pow_two]
    exact add_le_add (mul_le_mul_of_nonneg_left hP.2 (Nat.cast_nonneg _))
      (mul_le_mul hn hP.2 hP.1 hB)
  have hnorm : (P + E + analytic + Anorm) ^ Anorm ≤ (3 * B + Anorm) ^ Anorm := by
    apply pow_le_pow_left₀ (add_nonneg (add_nonneg (add_nonneg hP.1 hE.1) ha.1) (Nat.cast_nonneg _))
    linarith only [hP.2, hE.2, ha.2]
  have hnative : (gain + 8 + mass + spatial + volume + 2) ^ Anative ≤ (4 * B + 10) ^ Anative := by
    apply pow_le_pow_left₀ (add_nonneg
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg hg.1 (by norm_num)) hm.1) hs.1) hv.1) (by norm_num))
    linarith only [hg.2, hm.2, hs.2, hv.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hsum, hperiod, hB, hnorm0, hnative0]
  · linarith only [hsum, hc, hperiod0, sq_nonneg B, hnorm0, hnative0]
  · linarith only [hsum, hnorm, hperiod0, sq_nonneg B, hB, hnative0]
  · linarith only [hsum, hnative, hperiod0, sq_nonneg B, hB, hnorm0]

end Erdos3.VectorPolynomial

end

end OAI
end

