import ReciprocalSums.Sieve.RootNormEuler

/-! An elementary rational Euler upper bound, also after all fixed bad primes are removed. -/
noncomputable section
namespace G5.RootRationalEuler
open Finset Ideal NumberField
open scoped Classical
open ReciprocalSums.Frobenius G5.RootQuadraticFiber G5.RootNormEuler

def factor (p : ℕ) : ℝ := 1 - 1/(p:ℝ)
def product (Z : ℕ) : ℝ := ∏ p ∈ (Z+1).primesBelow, factor p
def goodProduct (K : ℤ) (Z : ℕ) : ℝ := ∏ p ∈ goodPrimes K Z, factor p

theorem factor_pos {p : ℕ} (hp : p.Prime) : 0 < factor p := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_one hp0).mpr hp1)

theorem factor_le_one (p : ℕ) : factor p ≤ 1 := sub_le_self _ (by positivity)

theorem factor_le_fiber (S : Finset (Ideal (𝓞 ℚ))) (hS : ∀ P ∈ S, Prime P)
    {p : ℕ} (hp : p.Prime) : factor p ≤ ∏ P ∈ fiber S p, (1-weight P) := by
  have hc : (fiber S p).card ≤ 1 := by
    have hh := card_fiber (s := fiber S p) (p := p) (fun P hP ↦
      ⟨hS P (mem_filter.mp hP).1,(mem_filter.mp hP).2⟩)
    simpa [RingOfIntegers.rank] using hh
  have he : (fiber S p).card = 0 ∨ (fiber S p).card = 1 := by omega
  have hpw : factor p ≤ (factor p)^(fiber S p).card := by
    rcases he with he|he
    · simpa [he] using factor_le_one p
    · simp [he]
  refine hpw.trans ?_
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ (factor_pos hp).le) (fiber_weight_lower hS hp)

theorem product_le_ideal (Z : ℕ) : product Z ≤ RootIdealEuler.euler ℚ Z := by
  let S := RootIdealEuler.primes ℚ (Z:ℝ)
  have hs : ∀ P ∈ S, Prime P := fun P hP ↦ (mem_filter.mp hP).2
  have hb : ∀ P ∈ S, below P ∈ (Z+1).primesBelow := by
    intro P hP
    have hn := ((mem_ball ℚ).mp (mem_filter.mp hP).1).2
    have hl : below P ≤ Z := by
      exact_mod_cast (show (below P:ℝ) ≤ Z from
        (Nat.cast_le.mpr (below_le_norm (hs P hP))).trans hn)
    exact Nat.mem_primesBelow.mpr ⟨by omega,below_prime (hs P hP)⟩
  calc
    _ ≤ ∏ p ∈ (Z+1).primesBelow, ∏ P ∈ fiber S p, (1-weight P) :=
      prod_le_prod₀ (fun p hp ↦ (factor_pos (Nat.mem_primesBelow.mp hp).2).le)
        (fun p hp ↦ factor_le_fiber S hs (Nat.mem_primesBelow.mp hp).2)
    _ = _ := prod_fiberwise_of_maps_to hb (fun P ↦ 1-weight P)

theorem logarithmic_upper : ∃ C L : ℝ, 0 < C ∧ 1 < L ∧
    ∀ Z : ℕ, L ≤ Z → product Z ≤ C/Real.log Z := by
  obtain ⟨C,L,hC,hL,h⟩ := RootIdealEuler.logarithmic_upper ℚ
  exact ⟨C,L,hC,hL,fun Z hZ ↦ (product_le_ideal Z).trans (h Z hZ)⟩

theorem product_pos (Z : ℕ) : 0 < product Z :=
  prod_pos fun p hp ↦ factor_pos (Nat.mem_primesBelow.mp hp).2

theorem goodProduct_nonneg (K : ℤ) (Z : ℕ) : 0 ≤ goodProduct K Z :=
  prod_nonneg fun p hp ↦ (factor_pos (mem_goodPrimes.mp hp).2.1).le

theorem good_comparison {K : ℤ} (hK : 2*K*(K-1)*ReciprocalSums.Arithmetic.Local.discZ K ≠ 0) (Z : ℕ) :
    product (cut K) * goodProduct K Z ≤ product Z := by
  let S := (Z+1).primesBelow
  let U := S.filter (ReciprocalSums.Arithmetic.Local.good K)
  let V := S.filter fun p ↦ ¬ ReciprocalSums.Arithmetic.Local.good K p
  have hv : V ⊆ (cut K+1).primesBelow := by
    intro p hp
    obtain ⟨hs,hn⟩ := mem_filter.mp hp
    have hp' := (Nat.mem_primesBelow.mp hs).2
    have hl : p ≤ cut K := le_of_not_gt fun hh ↦ hn (large_good hK hp' hh)
    exact Nat.mem_primesBelow.mpr ⟨by omega,hp'⟩
  have hl : product (cut K) ≤ ∏ p ∈ V, factor p :=
    product_antitone factor hv
      (fun p hp ↦ (factor_pos (Nat.mem_primesBelow.mp hp).2).le)
      (fun p _ ↦ factor_le_one p)
  have hh := mul_le_mul_of_nonneg_right hl (goodProduct_nonneg K Z)
  have he : (∏ p ∈ V, factor p) * goodProduct K Z = product Z := by
    rw [mul_comm]
    exact prod_filter_mul_prod_filter_not S (ReciprocalSums.Arithmetic.Local.good K) factor
  exact hh.trans_eq he

theorem good_logarithmic {K : ℤ} (hK : 2*K*(K-1)*ReciprocalSums.Arithmetic.Local.discZ K ≠ 0) :
    ∃ C L : ℝ, 0 < C ∧ 1 < L ∧
      ∀ Z : ℕ, L ≤ Z → goodProduct K Z ≤ C/Real.log Z := by
  obtain ⟨C,L,hC,hL,h⟩ := logarithmic_upper
  let c := product (cut K)
  have hc : 0 < c := product_pos _
  refine ⟨C/c,L,by positivity,hL,?_⟩
  intro Z hZ
  have hh := (good_comparison hK Z).trans (h Z hZ)
  have he : goodProduct K Z ≤ (C/Real.log Z)/c :=
    (le_div_iff₀ hc).mpr (by simpa [c,mul_comm] using hh)
  simpa only [div_div,mul_comm (Real.log (Z:ℝ)) c] using he

end G5.RootRationalEuler
