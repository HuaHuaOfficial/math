import ReciprocalSums.Sieve.RootPrimePartition
import ReciprocalSums.Sieve.RootSubsetMoment
import ReciprocalSums.Sieve.RootUniversalSieve

/-! Generalization of CrossComplete with an arity-dependent sieve depth. -/
noncomputable section
set_option maxHeartbeats 800000
open scoped BigOperators Classical
namespace ReciprocalSums.Quantitative.Sieve
open G5.RootPrimePartition G5.RootSubsetMoment G5.RootMomentTransfer
open G5.RootSieveDivisors G5.RootFiniteSupport G5.RootBlockPolynomial
open G5.RootAggregateError G5.RootUniversalSieve

def limit (κ : ℕ) : ℕ := 64*(κ+1)^2

variable (κ : ℕ)
open Finset G5.RootPrimeBlock in
theorem density_nine (S : Finset ℕ) (g : ℕ → ℝ) (y : ℝ) (hy : 2 ≤ y)
    (hS : ∀ p ∈ S, p.Prime ∧ y < p ∧ (p : ℝ) ≤ y ^ 2)
    (hg : ∀ p ∈ S, g p ≤ ((κ:ℝ)+3) / (p : ℝ)) : (∑ p ∈ S, g p) ≤ (((κ:ℝ)+3)*12) := by
  have h := real_prime_block S y hy hS
  calc
    (∑ p ∈ S, g p) ≤ ∑ p ∈ S, ((κ:ℝ)+3) * ((1 : ℝ) / p) := by
      apply sum_le_sum
      intro p hp
      simpa [div_eq_mul_inv] using hg p hp
    _ = ((κ:ℝ)+3) * (∑ p ∈ S, (1 : ℝ) / p) := (mul_sum _ _ _).symm
    _ ≤ (((κ:ℝ)+3)*12) := by exact mul_le_mul_of_nonneg_left h (by positivity)

theorem block_nine (S : Finset ℕ) (z : ℝ) (g : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime ∧ 19 ≤ p)
    (hg : ∀ p ∈ S, g p ≤ ((κ:ℝ)+3)/(p:ℝ)) (j : ℕ) :
    (∑ p ∈ blocks S z j, g p) ≤ (((κ:ℝ)+3)*12) := by
  exact density_nine κ _ g (max 2 (cut z (j+1)))
    (le_max_left _ _) (prime_window S z j hS)
    (fun p hp ↦ hg p (block_subset S z j hp))

def sieveDepth : ℕ := depth (1/2) (((κ:ℝ)+3)*12)
def sieveExponent : ℕ := 4*(sieveDepth κ)+6+κ

theorem exponent_pos : 0 < (sieveExponent κ) := by unfold sieveExponent; omega

theorem exponent_cast (z : ℝ) (hz : 1 ≤ z) :
    z ^ (4*((sieveDepth κ):ℝ)+6) ≤ z ^ (sieveExponent κ) := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hz
  simp only [sieveExponent,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact le_add_of_nonneg_right (Nat.cast_nonneg κ)

theorem sieve_bounds {α : Type*} (Ω : Finset α) (w : α → ℝ)
    (P : ℕ → α → Prop) (S : Finset ℕ) (g : ℕ → ℝ) (z X : ℝ) (F : ℕ → ℝ)
    (hz : 2 ≤ z)
    (hS : ∀ p ∈ S, p.Prime ∧ 19 ≤ p ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ S, 0 ≤ g p ∧ g p ≤ 1/2 ∧ g p ≤ ((κ:ℝ)+3)/(p:ℝ))
    (hX : 0 ≤ X) (hw : ∀ a ∈ Ω, 0 ≤ w a)
    (hF : ∀ d ∈ Finset.Icc 1 ⌊z^(sieveExponent κ)⌋₊, 0 ≤ F d)
    (hr : ∀ T ⊆ S, (∏ p ∈ T,p) ≤ ⌊z^(sieveExponent κ)⌋₊ →
      |subsetMoment Ω w P T - X*(∏ p ∈ T,g p)| ≤ F (∏ p ∈ T,p)) :
    X/2*(∏ p ∈ S,(1-g p)) - (∑ d ∈ Finset.Icc 1 ⌊z^(sieveExponent κ)⌋₊,F d)
      ≤ sifted Ω w P S ∧
    sifted Ω w P S ≤ 2*X*(∏ p ∈ S,(1-g p)) +
      (∑ d ∈ Finset.Icc 1 ⌊z^(sieveExponent κ)⌋₊,F d) := by
  obtain ⟨n,hn⟩ := exists_last hz
  let B : Fin n → Finset ℕ := fun j ↦ blocks S z j.val
  have hB : ∀ i j : Fin n, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    exact block_disjoint S (by linarith) (fun hh ↦ hij (Fin.ext hh))
  have hprime : ∀ j p, p ∈ B j → p.Prime :=
    fun j p hp ↦ (hS p (block_subset S z j.val hp)).1
  have hupper : ∀ j p, p ∈ B j → (p:ℝ) ≤ z^((1/2:ℝ)^j.val) := by
    intro j p hp
    rw [← cut_rpow (by linarith : 0<z)]
    exact (mem_blocks.mp hp).2.2
  have hdl : ∀ q, lowerLambda (fun j : Fin n ↦ (sieveDepth κ)+j.val) q ≠ 0 →
      divisor B q ≤ ⌊z^(sieveExponent κ)⌋₊ := by
    intro q hq
    apply Nat.le_floor
    exact (lower_divisor_bound B (sieveDepth κ) z (by linarith) hB hupper q hq).trans
      (exponent_cast κ z (by linarith))
  have hdu : ∀ q, upperLambda (fun j : Fin n ↦ (sieveDepth κ)+j.val) q ≠ 0 →
      divisor B q ≤ ⌊z^(sieveExponent κ)⌋₊ := by
    intro q hq
    apply Nat.le_floor
    exact (upper_divisor_bound B (sieveDepth κ) z (by linarith) hB hupper q hq).trans
      (exponent_cast κ z (by linarith))
  have hrem (q : ∀ j, Finset (B j)) (hq : divisor B q ≤ ⌊z^(sieveExponent κ)⌋₊) :
      |moment Ω w (fun j (p : B j) ↦ P p.val) q -
        X*modelMoment (fun j (p : B j) ↦ g p.val) q| ≤ F (divisor B q) := by
    rw [moment_eq B,model_eq B hB]
    exact hr (selected B q) (selected_subset B S (fun j ↦ block_subset S z j.val) q) hq
  have hel := errorMass_le_divisors B Ω w (fun j (p : B j) ↦ P p.val)
    (fun j (p : B j) ↦ g p.val) X
    (lowerLambda (fun j : Fin n ↦ (sieveDepth κ)+j.val)) F ⌊z^(sieveExponent κ)⌋₊
    hB hprime hdl hF (fun q hq ↦ hrem q (hdl q hq))
  have heu := errorMass_le_divisors B Ω w (fun j (p : B j) ↦ P p.val)
    (fun j (p : B j) ↦ g p.val) X
    (upperLambda (fun j : Fin n ↦ (sieveDepth κ)+j.val)) F ⌊z^(sieveExponent κ)⌋₊
    hB hprime hdu hF (fun q hq ↦ hrem q (hdu q hq))
  have h0 : ∀ j (p : blocks S z j), 0 ≤ g p.val :=
    fun j p ↦ (hg p.val (block_subset S z j p.property)).1
  have h1 : ∀ j (p : blocks S z j), g p.val ≤ 1-(1/2:ℝ) := by
    intro j p
    have h := (hg p.val (block_subset S z j p.property)).2.1
    linarith
  have hsum : ∀ j, (∑ p : blocks S z j, g p.val) ≤ (((κ:ℝ)+3)*12) := by
    intro j
    rw [Finset.sum_coe_sort]
    exact block_nine κ S z g (fun p hp ↦ ⟨(hS p hp).1,(hS p hp).2.1⟩)
      (fun p hp ↦ (hg p hp).2.2) j
  have hb := count_bounds_at_depth (fun j (p : blocks S z j) ↦ g p.val) (1/2) (((κ:ℝ)+3)*12)
    (by norm_num) h0 h1 hsum n Ω w (fun _ p ↦ P p.val) X hX hw
  have hprod : (∏ j : Fin n, ∏ p : blocks S z j.val, (1-g p.val)) = ∏ p ∈ S,(1-g p) := by
    have hp (j : Fin n) : (∏ p : blocks S z j.val, (1-g p.val)) =
        ∏ p ∈ blocks S z j.val, (1-g p) :=
      Finset.prod_coe_sort _ (fun p ↦ 1-g p)
    simp_rw [hp]
    exact product_blocks S hz n hn (fun p hp ↦ (hS p hp).2) (fun p ↦ 1-g p)
  rw [hprod] at hb
  have ha : avoidanceMass Ω w (fun (j : Fin n) (p : blocks S z j.val) ↦ P p.val) =
      sifted Ω w P S :=
    avoidance_eq B S (assembled_eq S hz n hn (fun p hp ↦ (hS p hp).2)) Ω w P
  exact ⟨(sub_le_sub_left hel _).trans (hb.1.trans_eq ha),
    (ha.symm.trans_le hb.2).trans (add_le_add le_rfl heu)⟩

end ReciprocalSums.Quantitative.Sieve
