import ReciprocalSums.Sieve.RootQuadraticFiber

/-! The actual quadratic norm Euler product, with every excluded prime bounded explicitly. -/
noncomputable section
namespace G5.RootNormEuler
open Ideal NumberField Finset
open scoped Classical
open ReciprocalSums.Frobenius G5.RootQuadratic G5.RootQuadraticFiber

theorem product_antitone {α : Type*} (f : α → ℝ) {s t : Finset α} (h : s ⊆ t)
    (hf0 : ∀ x ∈ t, 0 ≤ f x) (hf1 : ∀ x ∈ t, f x ≤ 1) :
    (∏ x ∈ t, f x) ≤ ∏ x ∈ s, f x := by
  calc
    _ ≤ ∏ x ∈ t, (if x ∈ s then f x else 1) := by
      apply prod_le_prod₀ hf0
      intro x hx
      split_ifs <;> simp_all
    _ = _ := by
      rw [← prod_filter]
      congr 1
      ext x
      exact ⟨fun hx ↦ (mem_filter.mp hx).2, fun hx ↦ mem_filter.mpr ⟨h hx,hx⟩⟩

theorem normFactor_pos {K : ℤ} {p : ℕ} (hg : ReciprocalSums.Arithmetic.Local.good K p) :
    0 < RootSemiEuler.normFactor K p := by
  let _ : Fact p.Prime := ⟨hg.1⟩
  have hp : (19:ℝ) ≤ p := by exact_mod_cast hg.2.1
  have hp0 : (0:ℝ) < p := by linarith
  have hr : 1/(p:ℝ) < 1 := (div_lt_one hp0).mpr (by linarith)
  unfold RootSemiEuler.normFactor
  rw [dite_eq_left hg.1]
  dsimp only
  rcases ReciprocalSums.Arithmetic.Local.char_cases hg with h|h <;> rw [h]
  · exact mul_pos (by linarith) (by linarith)
  · have h' : 0 < 1/(p:ℝ) := by positivity
    exact mul_pos (by linarith) (by simpa only [neg_div, sub_neg_eq_add] using (show 0 < 1 + 1/(p:ℝ) by linarith))

def cut (K : ℤ) : ℕ := max 19 (2*K*(K-1)*ReciprocalSums.Arithmetic.Local.discZ K).natAbs

theorem large_good {K : ℤ} (hK : 2*K*(K-1)*ReciprocalSums.Arithmetic.Local.discZ K ≠ 0)
    {p : ℕ} (hp : p.Prime) (hb : cut K < p) : ReciprocalSums.Arithmetic.Local.good K p := by
  have h19 : 19 ≤ p := (le_max_left 19 _).trans (Nat.le_of_lt hb)
  refine ⟨hp,h19,?_⟩
  intro hd
  have hd' : p ∣ (2*K*(K-1)*ReciprocalSums.Arithmetic.Local.discZ K).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hK) hd'
  exact (not_le_of_gt hb) (hh.trans (le_max_right _ _))

def goodPrimes (K : ℤ) (Z : ℕ) := (Z+1).primesBelow.filter (ReciprocalSums.Arithmetic.Local.good K)
def normEuler (K : ℤ) (Z : ℕ) : ℝ := ∏ p ∈ goodPrimes K Z, RootSemiEuler.normFactor K p

theorem mem_goodPrimes {K : ℤ} {p Z : ℕ} :
    p ∈ goodPrimes K Z ↔ p ≤ Z ∧ ReciprocalSums.Arithmetic.Local.good K p := by
  simp only [goodPrimes,mem_filter,Nat.mem_primesBelow]
  constructor
  · rintro ⟨⟨hb,hp⟩,hg⟩
    exact ⟨by omega,hg⟩
  · rintro ⟨hb,hg⟩
    exact ⟨⟨by omega,hg.1⟩,hg⟩

theorem normEuler_nonneg (K : ℤ) (Z : ℕ) : 0 ≤ normEuler K Z :=
  prod_nonneg fun _ hp ↦ (normFactor_pos (mem_goodPrimes.mp hp).2).le

variable {K : ℤ} [Fact (¬ IsSquare (ReciprocalSums.Arithmetic.Local.discZ K : ℚ))]

theorem euler_pos (X : ℝ) : 0 < RootIdealEuler.euler (QField (ReciprocalSums.Arithmetic.Local.discZ K)) X := by
  apply prod_pos
  intro P hP
  have hp := (mem_filter.mp hP).2
  linarith [weight_prime_le hp]

theorem comparison (hK : 2*K*(K-1)*ReciprocalSums.Arithmetic.Local.discZ K ≠ 0) (Z : ℕ) :
    RootIdealEuler.euler (QField (ReciprocalSums.Arithmetic.Local.discZ K)) ((cut K:ℝ)^2) * normEuler K Z
      ≤ RootIdealEuler.euler (QField (ReciprocalSums.Arithmetic.Local.discZ K)) (Z:ℝ) := by
  let S := RootIdealEuler.primes (QField (ReciprocalSums.Arithmetic.Local.discZ K)) (Z:ℝ)
  let B := RootIdealEuler.primes (QField (ReciprocalSums.Arithmetic.Local.discZ K)) ((cut K:ℝ)^2)
  let t := goodPrimes K Z
  let U := S.filter fun P ↦ below P ∈ t
  let V := S.filter fun P ↦ below P ∉ t
  have hs : ∀ P ∈ S, Prime P := fun _ hp ↦ (mem_filter.mp hp).2
  have hb : ∀ P ∈ S, below P ≤ Z := by
    intro P hP
    have hn := ((mem_ball _).mp (mem_filter.mp hP).1).2
    exact_mod_cast (show (below P:ℝ) ≤ Z from
      (Nat.cast_le.mpr (below_le_norm (hs P hP))).trans hn)
  have hv : V ⊆ B := by
    intro P hP
    obtain ⟨hPs,hPt⟩ := mem_filter.mp hP
    have hcut : below P ≤ cut K := le_of_not_gt fun hh ↦
      hPt (mem_goodPrimes.mpr ⟨hb P hPs,large_good hK (below_prime (hs P hPs)) hh⟩)
    have hc : 1 ≤ cut K := by unfold cut; exact (by norm_num : 1 ≤ (19:ℕ)).trans (le_max_left _ _)
    have hn : absNorm P ≤ (cut K)^2 := by
      rcases norm_cases (degree (ReciprocalSums.Arithmetic.Local.discZ K)) (hs P hPs) with he|he
      · rw [he]
        exact hcut.trans (le_self_pow₀ hc (by norm_num))
      · rw [he]
        exact Nat.pow_le_pow_left hcut 2
    exact mem_filter.mpr ⟨(mem_ball _).mpr ⟨(hs P hPs).ne_zero,by exact_mod_cast hn⟩,hs P hPs⟩
  have hlow : RootIdealEuler.euler (QField (ReciprocalSums.Arithmetic.Local.discZ K)) ((cut K:ℝ)^2)
      ≤ ∏ P ∈ V, (1-weight P) :=
    product_antitone (fun P ↦ 1-weight P) hv
      (fun P hp ↦ by linarith [weight_prime_le (mem_filter.mp hp).2])
      (fun P _ ↦ sub_le_self _ (weight_nonneg P))
  have hmain : normEuler K Z ≤ ∏ P ∈ U, (1-weight P) := by
    calc
      _ ≤ ∏ p ∈ t, ∏ P ∈ fiber S p, (1-weight P) :=
        prod_le_prod₀ (fun p hp ↦ (normFactor_pos (mem_goodPrimes.mp hp).2).le)
          (fun p hp ↦ normFactor_le_fiber S hs (mem_goodPrimes.mp hp).2)
      _ = _ := prod_fiberwise_eq_prod_filter S t below (fun P ↦ 1-weight P)
  have he : (∏ P ∈ U, (1-weight P)) * (∏ P ∈ V, (1-weight P)) =
      RootIdealEuler.euler (QField (ReciprocalSums.Arithmetic.Local.discZ K)) (Z:ℝ) :=
    prod_filter_mul_prod_filter_not S (fun P ↦ below P ∈ t) (fun P ↦ 1-weight P)
  have hv0 : 0 ≤ ∏ P ∈ V, (1-weight P) := prod_nonneg fun P hp ↦ by
    linarith [weight_prime_le (hs P (mem_filter.mp hp).1)]
  calc
    _ ≤ (∏ P ∈ V, (1-weight P)) * (∏ P ∈ U, (1-weight P)) :=
      mul_le_mul hlow hmain (normEuler_nonneg K Z) hv0
    _ = _ := by rw [mul_comm,he]

theorem normEuler_logarithmic (hK : 2*K*(K-1)*ReciprocalSums.Arithmetic.Local.discZ K ≠ 0) :
    ∃ C L : ℝ, 0 < C ∧ 1 < L ∧ ∀ Z : ℕ, L ≤ Z → normEuler K Z ≤ C/Real.log Z := by
  obtain ⟨C,L,hC,hL,h⟩ := RootIdealEuler.logarithmic_upper (QField (ReciprocalSums.Arithmetic.Local.discZ K))
  let c := RootIdealEuler.euler (QField (ReciprocalSums.Arithmetic.Local.discZ K)) ((cut K:ℝ)^2)
  have hc : 0 < c := euler_pos _
  refine ⟨C/c,L,by positivity,hL,?_⟩
  intro Z hZ
  have hh := (comparison hK Z).trans (h Z hZ)
  have he : normEuler K Z ≤ (C / Real.log Z) / c :=
    (le_div_iff₀ hc).mpr (by simpa [c,mul_comm] using hh)
  simpa only [div_div, mul_comm (Real.log (Z:ℝ)) c] using he

end G5.RootNormEuler
