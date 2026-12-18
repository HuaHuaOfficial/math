import DotsCrossRays
import RootRationalEuler

/-! One fixed field per nonsquare discriminant. Below a rational prime only
a one-sided local comparison is needed; small primes have a fixed cost. -/
noncomputable section
open scoped Classical
namespace DotsLift.CrossPeak
open DotsLift.CrossPrime Ideal NumberField Finset
open G5.AstraFrob G5.RootQuadratic G5.RootQuadraticFiber
open G5.RootNormEuler (product_antitone)
open G5.RootRationalEuler (factor factor_pos factor_le_one product_pos logarithmic_upper)
set_option autoImplicit false
set_option maxHeartbeats 650000

def good (F : Forms 6) (p : ℕ) : Prop := p.Prime ∧ cut F < p

def goodPrimes (F : Forms 6) (Z : ℕ) := (Z+1).primesBelow.filter (good F)

theorem mem_goodPrimes {F : Forms 6} {p Z : ℕ} :
    p ∈ goodPrimes F Z ↔ p ≤ Z ∧ good F p := by
  simp only [goodPrimes,mem_filter,Nat.mem_primesBelow]
  constructor
  · rintro ⟨⟨hb,hp⟩,hg⟩
    exact ⟨by omega,hg⟩
  · rintro ⟨hb,hg⟩
    exact ⟨⟨by omega,hg.1⟩,hg⟩

def goodProduct (F : Forms 6) (Z : ℕ) : ℝ := ∏ p ∈ goodPrimes F Z, factor p

theorem goodProduct_nonneg (F : Forms 6) (Z : ℕ) : 0 ≤ goodProduct F Z :=
  prod_nonneg fun p hp ↦ (factor_pos (mem_goodPrimes.mp hp).2.1).le

theorem good_comparison (F : Forms 6) (Z : ℕ) :
    G5.RootRationalEuler.product (cut F) * goodProduct F Z ≤ G5.RootRationalEuler.product Z := by
  let S := (Z+1).primesBelow
  let U := S.filter (good F)
  let V := S.filter fun p ↦ ¬ good F p
  have hv : V ⊆ (cut F+1).primesBelow := by
    intro p hp
    obtain ⟨hs,hn⟩ := mem_filter.mp hp
    have hp' := (Nat.mem_primesBelow.mp hs).2
    have hl : p ≤ cut F := le_of_not_gt fun hh ↦ hn (⟨hp',hh⟩)
    exact Nat.mem_primesBelow.mpr ⟨by omega,hp'⟩
  have hl : G5.RootRationalEuler.product (cut F) ≤ ∏ p ∈ V, factor p :=
    product_antitone factor hv
      (fun p hp ↦ (factor_pos (Nat.mem_primesBelow.mp hp).2).le)
      (fun p _ ↦ factor_le_one p)
  have hh := mul_le_mul_of_nonneg_right hl (goodProduct_nonneg F Z)
  have he : (∏ p ∈ V, factor p) * goodProduct F Z = G5.RootRationalEuler.product Z := by
    rw [mul_comm]
    exact prod_filter_mul_prod_filter_not S (good F) factor
  exact hh.trans_eq he

theorem good_logarithmic (F : Forms 6) :
    ∃ C L : ℝ, 0 < C ∧ 1 < L ∧
      ∀ Z : ℕ, L ≤ Z → goodProduct F Z ≤ C/Real.log Z := by
  obtain ⟨C,L,hC,hL,h⟩ := logarithmic_upper
  let c := G5.RootRationalEuler.product (cut F)
  have hc : 0 < c := product_pos _
  refine ⟨C/c,L,by positivity,hL,?_⟩
  intro Z hZ
  have hh := (good_comparison F Z).trans (h Z hZ)
  have he : goodProduct F Z ≤ (C/Real.log Z)/c :=
    (le_div_iff₀ hc).mpr (by simpa [c,mul_comm] using hh)
  simpa only [div_div,mul_comm (Real.log (Z:ℝ)) c] using he


def normFactor (F : Forms 6) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    (1 - 1/(p:ℝ)) * (1 - (legendreSym p (disc F):ℝ)/(p:ℝ))
  else 1

def normEuler (F : Forms 6) (Z : ℕ) : ℝ := ∏ p ∈ goodPrimes F Z, normFactor F p

variable {F : Forms 6}

theorem normFactor_pos (hf : Nondegenerate F) {p : ℕ} (hg : good F p) :
    0 < normFactor F p := by
  let _ : Fact p.Prime := ⟨hg.1⟩
  have hp : (19:ℝ) ≤ p := by exact_mod_cast (cut_low F).trans hg.2.le
  have hp0 : (0:ℝ) < p := by linarith
  have hr : 1/(p:ℝ) < 1 := (div_lt_one hp0).mpr (by linarith)
  unfold normFactor
  rw [dite_eq_left hg.1]
  dsimp only
  rcases char_cases F hf hg.2 with h|h <;> rw [h]
  · exact mul_pos (by linarith) (by linarith)
  · have h' : 0 < 1/(p:ℝ) := by positivity
    exact mul_pos (by linarith) (by simpa only [neg_div, sub_neg_eq_add] using (show 0 < 1 + 1/(p:ℝ) by linarith))

theorem normEuler_nonneg (hf : Nondegenerate F) (Z : ℕ) : 0 ≤ normEuler F Z :=
  prod_nonneg fun _ hp ↦ (normFactor_pos hf (mem_goodPrimes.mp hp).2).le

variable [Fact (¬ IsSquare (disc F : ℚ))]

theorem euler_pos (X : ℝ) : 0 < G5.RootIdealEuler.euler (QField (disc F)) X := by
  apply prod_pos
  intro P hP
  have hp := (mem_filter.mp hP).2
  linarith [weight_prime_le hp]

theorem normFactor_le_fiber (hf : Nondegenerate F) (S : Finset (Ideal (𝓞 (QField (disc F)))))
    (hS : ∀ P ∈ S, Prime P) {p : ℕ} (hg : good F p) :
    normFactor F p ≤ ∏ P ∈ fiber S p, (1-weight P) := by
  let _ : Fact p.Prime := ⟨hg.1⟩
  have hp0 : (0:ℝ) < p := by exact_mod_cast hg.1.pos
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hg.1.one_le
  unfold normFactor
  rw [dite_eq_left hg.1]
  dsimp only
  rcases char_cases F hf hg.2 with hc|hc
  · rw [hc]
    simpa [sq] using square_le_fiber (degree (disc F)) hS hg.1
  · rw [hc]
    have hn : ∀ P ∈ fiber S p, absNorm P = p^2 := by
      intro P hP
      obtain ⟨hs,hb⟩ := mem_filter.mp hP
      rcases norm_cases (degree (disc F)) (hS P hs) with hn|hn
      · have he : absNorm P = p := hn.trans hb
        have hq := norm_prime_square (disc F) P (hS P hs) hg.1 he
        have hc' : legendreSym p (disc F) = -1 := by exact_mod_cast hc
        exact False.elim (((legendreSym.eq_neg_one_iff p).mp hc') hq)
      · simpa [hb] using hn
    have hs : fiber S p ⊆ {Ideal.span ({(p : 𝓞 (QField (disc F)))} : Set _)} := by
      intro P hP
      exact mem_singleton.mpr (norm_square_scalar (degree (disc F)) hg.1
        (hS P (mem_filter.mp hP).1) (mem_filter.mp hP).2 (hn P hP))
    have hcard : (fiber S p).card ≤ 1 := (card_le_card hs).trans (by simp)
    have he : (∏ P ∈ fiber S p, (1-weight P)) = (1-1/(p:ℝ)^2)^(fiber S p).card := by
      rw [← prod_const]
      exact prod_congr rfl fun P hP ↦ by simp [weight,hn P hP,one_div]
    rw [he]
    have ha : 1-1/(p:ℝ)^2 ≤ 1 := sub_le_self _ (by positivity)
    have heq : (1-1/(p:ℝ))*(1-(-1)/(p:ℝ)) = 1-1/(p:ℝ)^2 := by field_simp; ring
    rw [heq]
    have hcase : (fiber S p).card = 0 ∨ (fiber S p).card = 1 := by omega
    rcases hcase with h|h <;> simp [h,ha]


theorem comparison (hf : Nondegenerate F) (Z : ℕ) :
    G5.RootIdealEuler.euler (QField (disc F)) ((cut F:ℝ)^2) * normEuler F Z
      ≤ G5.RootIdealEuler.euler (QField (disc F)) (Z:ℝ) := by
  let S := G5.RootIdealEuler.primes (QField (disc F)) (Z:ℝ)
  let B := G5.RootIdealEuler.primes (QField (disc F)) ((cut F:ℝ)^2)
  let t := goodPrimes F Z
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
    have hcut : below P ≤ cut F := le_of_not_gt fun hh ↦
      hPt (mem_goodPrimes.mpr ⟨hb P hPs,⟨below_prime (hs P hPs),hh⟩⟩)
    have hc : 1 ≤ cut F := (by decide : 1 ≤ (19:ℕ)).trans (cut_low F)
    have hn : absNorm P ≤ (cut F)^2 := by
      rcases norm_cases (degree (disc F)) (hs P hPs) with he|he
      · rw [he]
        exact hcut.trans (le_self_pow₀ hc (by norm_num))
      · rw [he]
        exact Nat.pow_le_pow_left hcut 2
    exact mem_filter.mpr ⟨(mem_ball _).mpr ⟨(hs P hPs).ne_zero,by exact_mod_cast hn⟩,hs P hPs⟩
  have hlow : G5.RootIdealEuler.euler (QField (disc F)) ((cut F:ℝ)^2)
      ≤ ∏ P ∈ V, (1-weight P) :=
    product_antitone (fun P ↦ 1-weight P) hv
      (fun P hp ↦ by linarith [weight_prime_le (mem_filter.mp hp).2])
      (fun P _ ↦ sub_le_self _ (weight_nonneg P))
  have hmain : normEuler F Z ≤ ∏ P ∈ U, (1-weight P) := by
    calc
      _ ≤ ∏ p ∈ t, ∏ P ∈ fiber S p, (1-weight P) :=
        prod_le_prod₀ (fun p hp ↦ (normFactor_pos hf (mem_goodPrimes.mp hp).2).le)
          (fun p hp ↦ normFactor_le_fiber hf S hs (mem_goodPrimes.mp hp).2)
      _ = _ := prod_fiberwise_eq_prod_filter S t below (fun P ↦ 1-weight P)
  have he : (∏ P ∈ U, (1-weight P)) * (∏ P ∈ V, (1-weight P)) =
      G5.RootIdealEuler.euler (QField (disc F)) (Z:ℝ) :=
    prod_filter_mul_prod_filter_not S (fun P ↦ below P ∈ t) (fun P ↦ 1-weight P)
  have hv0 : 0 ≤ ∏ P ∈ V, (1-weight P) := prod_nonneg fun P hp ↦ by
    linarith [weight_prime_le (hs P (mem_filter.mp hp).1)]
  calc
    _ ≤ (∏ P ∈ V, (1-weight P)) * (∏ P ∈ U, (1-weight P)) :=
      mul_le_mul hlow hmain (normEuler_nonneg hf Z) hv0
    _ = _ := by rw [mul_comm,he]

theorem normEuler_logarithmic (hf : Nondegenerate F) :
    ∃ C L : ℝ, 0 < C ∧ 1 < L ∧ ∀ Z : ℕ, L ≤ Z → normEuler F Z ≤ C/Real.log Z := by
  obtain ⟨C,L,hC,hL,h⟩ := G5.RootIdealEuler.logarithmic_upper (QField (disc F))
  let c := G5.RootIdealEuler.euler (QField (disc F)) ((cut F:ℝ)^2)
  have hc : 0 < c := euler_pos (F:=F) _
  refine ⟨C/c,L,by positivity,hL,?_⟩
  intro Z hZ
  have hh := (comparison hf Z).trans (h Z hZ)
  have he : normEuler F Z ≤ (C / Real.log Z) / c :=
    (le_div_iff₀ hc).mpr (by simpa [c,mul_comm] using hh)
  simpa only [div_div, mul_comm (Real.log (Z:ℝ)) c] using he


end DotsLift.CrossPeak
#print axioms DotsLift.CrossPeak.normEuler_logarithmic
#print axioms DotsLift.CrossPeak.good_logarithmic
