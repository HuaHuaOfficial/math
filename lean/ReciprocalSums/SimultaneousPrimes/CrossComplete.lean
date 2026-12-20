import ReciprocalSums.Sieve.RootPrimePartition
import ReciprocalSums.Sieve.RootSubsetMoment
import ReciprocalSums.Sieve.RootUniversalSieve

/-! The RootCompleteSieve argument with a 9/p envelope for six rays and a binary norm. -/
noncomputable section
set_option maxHeartbeats 200000
open scoped BigOperators Classical
namespace ReciprocalSums.CrossSieve
open G5.RootPrimePartition G5.RootSubsetMoment G5.RootMomentTransfer
open G5.RootSieveDivisors G5.RootFiniteSupport G5.RootBlockPolynomial
open G5.RootAggregateError G5.RootUniversalSieve

open Finset G5.RootPrimeBlock in
theorem density_nine (S : Finset ℕ) (g : ℕ → ℝ) (y : ℝ) (hy : 2 ≤ y)
    (hS : ∀ p ∈ S, p.Prime ∧ y < p ∧ (p : ℝ) ≤ y ^ 2)
    (hg : ∀ p ∈ S, g p ≤ 9 / (p : ℝ)) : (∑ p ∈ S, g p) ≤ 108 := by
  have h := real_prime_block S y hy hS
  calc
    (∑ p ∈ S, g p) ≤ ∑ p ∈ S, 9 * ((1 : ℝ) / p) := by
      apply sum_le_sum
      intro p hp
      simpa [div_eq_mul_inv] using hg p hp
    _ = 9 * (∑ p ∈ S, (1 : ℝ) / p) := (mul_sum _ _ _).symm
    _ ≤ 108 := by linarith

theorem block_nine (S : Finset ℕ) (z : ℝ) (g : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime ∧ 19 ≤ p)
    (hg : ∀ p ∈ S, g p ≤ 9/(p:ℝ)) (j : ℕ) :
    (∑ p ∈ blocks S z j, g p) ≤ 108 := by
  exact density_nine _ g (max 2 (cut z (j+1)))
    (le_max_left _ _) (prime_window S z j hS)
    (fun p hp ↦ hg p (block_subset S z j hp))

def sieveDepth : ℕ := depth (1/2) 108
def sieveExponent : ℕ := 4*sieveDepth+6

theorem exponent_pos : 0 < sieveExponent := by unfold sieveExponent; omega

theorem exponent_cast (z : ℝ) :
    z ^ (4*(sieveDepth:ℝ)+6) = z ^ sieveExponent := by
  rw [← Real.rpow_natCast]
  congr 1
  simp only [sieveExponent,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

theorem sieve_bounds {α : Type*} (Ω : Finset α) (w : α → ℝ)
    (P : ℕ → α → Prop) (S : Finset ℕ) (g : ℕ → ℝ) (z X : ℝ) (F : ℕ → ℝ)
    (hz : 2 ≤ z)
    (hS : ∀ p ∈ S, p.Prime ∧ 19 ≤ p ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ S, 0 ≤ g p ∧ g p ≤ 1/2 ∧ g p ≤ 9/(p:ℝ))
    (hX : 0 ≤ X) (hw : ∀ a ∈ Ω, 0 ≤ w a)
    (hF : ∀ d ∈ Finset.Icc 1 ⌊z^sieveExponent⌋₊, 0 ≤ F d)
    (hr : ∀ T ⊆ S, (∏ p ∈ T,p) ≤ ⌊z^sieveExponent⌋₊ →
      |subsetMoment Ω w P T - X*(∏ p ∈ T,g p)| ≤ F (∏ p ∈ T,p)) :
    X/2*(∏ p ∈ S,(1-g p)) - (∑ d ∈ Finset.Icc 1 ⌊z^sieveExponent⌋₊,F d)
      ≤ sifted Ω w P S ∧
    sifted Ω w P S ≤ 2*X*(∏ p ∈ S,(1-g p)) +
      (∑ d ∈ Finset.Icc 1 ⌊z^sieveExponent⌋₊,F d) := by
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
  have hdl : ∀ q, lowerLambda (fun j : Fin n ↦ sieveDepth+j.val) q ≠ 0 →
      divisor B q ≤ ⌊z^sieveExponent⌋₊ := by
    intro q hq
    apply Nat.le_floor
    exact (lower_divisor_bound B sieveDepth z (by linarith) hB hupper q hq).trans_eq
      (exponent_cast z)
  have hdu : ∀ q, upperLambda (fun j : Fin n ↦ sieveDepth+j.val) q ≠ 0 →
      divisor B q ≤ ⌊z^sieveExponent⌋₊ := by
    intro q hq
    apply Nat.le_floor
    exact (upper_divisor_bound B sieveDepth z (by linarith) hB hupper q hq).trans_eq
      (exponent_cast z)
  have hrem (q : ∀ j, Finset (B j)) (hq : divisor B q ≤ ⌊z^sieveExponent⌋₊) :
      |moment Ω w (fun j (p : B j) ↦ P p.val) q -
        X*modelMoment (fun j (p : B j) ↦ g p.val) q| ≤ F (divisor B q) := by
    rw [moment_eq B,model_eq B hB]
    exact hr (selected B q) (selected_subset B S (fun j ↦ block_subset S z j.val) q) hq
  have hel := errorMass_le_divisors B Ω w (fun j (p : B j) ↦ P p.val)
    (fun j (p : B j) ↦ g p.val) X
    (lowerLambda (fun j : Fin n ↦ sieveDepth+j.val)) F ⌊z^sieveExponent⌋₊
    hB hprime hdl hF (fun q hq ↦ hrem q (hdl q hq))
  have heu := errorMass_le_divisors B Ω w (fun j (p : B j) ↦ P p.val)
    (fun j (p : B j) ↦ g p.val) X
    (upperLambda (fun j : Fin n ↦ sieveDepth+j.val)) F ⌊z^sieveExponent⌋₊
    hB hprime hdu hF (fun q hq ↦ hrem q (hdu q hq))
  have h0 : ∀ j (p : blocks S z j), 0 ≤ g p.val :=
    fun j p ↦ (hg p.val (block_subset S z j p.property)).1
  have h1 : ∀ j (p : blocks S z j), g p.val ≤ 1-(1/2:ℝ) := by
    intro j p
    have h := (hg p.val (block_subset S z j p.property)).2.1
    linarith
  have hsum : ∀ j, (∑ p : blocks S z j, g p.val) ≤ 108 := by
    intro j
    rw [Finset.sum_coe_sort]
    exact block_nine S z g (fun p hp ↦ ⟨(hS p hp).1,(hS p hp).2.1⟩)
      (fun p hp ↦ (hg p hp).2.2) j
  have hb := count_bounds_at_depth (fun j (p : blocks S z j) ↦ g p.val) (1/2) 108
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

end ReciprocalSums.CrossSieve
