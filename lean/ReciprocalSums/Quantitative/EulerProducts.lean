import ReciprocalSums.Quantitative.ProjectiveDirections
import ReciprocalSums.Sieve.RootRationalEuler

/- Adapted from CrossNorm.lean, with arbitrary arity. -/

/-! One fixed field per nonsquare discriminant. Below a rational prime only
a one-sided local comparison is needed; small primes have a fixed cost. -/
noncomputable section
open scoped Classical
namespace ReciprocalSums.Quantitative.Upper
variable {κ : ℕ}
open ReciprocalSums.CrossPrime Ideal NumberField Finset
open ReciprocalSums.Frobenius G5.RootQuadratic G5.RootQuadraticFiber
open G5.RootNormEuler (product_antitone)
open G5.RootRationalEuler (factor factor_pos factor_le_one product_pos logarithmic_upper)
set_option autoImplicit false
set_option maxHeartbeats 650000

def good (F : Forms κ) (p : ℕ) : Prop := p.Prime ∧ cut F < p

def goodPrimes (F : Forms κ) (Z : ℕ) := (Z+1).primesBelow.filter (good F)

theorem mem_goodPrimes {F : Forms κ} {p Z : ℕ} :
    p ∈ goodPrimes F Z ↔ p ≤ Z ∧ good F p := by
  simp only [goodPrimes,mem_filter,Nat.mem_primesBelow]
  constructor
  · rintro ⟨⟨hb,hp⟩,hg⟩
    exact ⟨by omega,hg⟩
  · rintro ⟨hb,hg⟩
    exact ⟨⟨by omega,hg.1⟩,hg⟩

def goodProduct (F : Forms κ) (Z : ℕ) : ℝ := ∏ p ∈ goodPrimes F Z, factor p

theorem goodProduct_nonneg (F : Forms κ) (Z : ℕ) : 0 ≤ goodProduct F Z :=
  prod_nonneg fun p hp ↦ (factor_pos (mem_goodPrimes.mp hp).2.1).le

theorem good_comparison (F : Forms κ) (Z : ℕ) :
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

theorem good_logarithmic (F : Forms κ) :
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

def normFactor (F : Forms κ) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    (1 - 1/(p:ℝ)) * (1 - (legendreSym p (disc F):ℝ)/(p:ℝ))
  else 1

def normEuler (F : Forms κ) (Z : ℕ) : ℝ := ∏ p ∈ goodPrimes F Z, normFactor F p

variable {F : Forms κ}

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

end ReciprocalSums.Quantitative.Upper
end

/- Adapted from CrossEuler.lean, with arbitrary arity. -/

/-! A fixed deletion set and one variable prime cost a constant, uniformly
in the transported finite local system and in the cutoff. -/
noncomputable section
namespace ReciprocalSums.Quantitative.Upper
variable {κ : ℕ}
open Finset ReciprocalSums.CrossPrime
open scoped Classical
open G5.RootSemiEuler (squareLoss correction_lower local_bound)
open G5.RootRationalEuler (factor factor_pos)
set_option autoImplicit false
set_option maxHeartbeats 600000

def productAt (F : Forms κ) (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1-density F p)

variable {F : Forms κ}

theorem local_lower (hf : Nondegenerate F) {p : ℕ} (hg : good F p) :
    (1/2:ℝ) ≤ 1-density F p := by
  let _ : Fact p.Prime := ⟨hg.1⟩
  linarith [(density_bound F hf hg.2).2.1]

theorem local_upper (hf : Nondegenerate F) {p : ℕ} (hg : good F p) :
    (1-density F p)*(1-squareLoss p) ≤ normFactor F p * (factor p)^κ := by
  let _ : Fact p.Prime := ⟨hg.1⟩
  have hp0 : (0:ℝ) < p := by exact_mod_cast hg.1.pos
  have hp1 : (1:ℝ) < p := by exact_mod_cast hg.1.one_lt
  have hr : 1/(p:ℝ) < 1 := (div_lt_one hp0).mpr hp1
  have he : 1-density F p =
      (1-1/(p:ℝ))*(1-((κ:ℝ)+(legendreSym p (disc F):ℝ))*(1/(p:ℝ))) := by
    rw [density_exact F hf hg.2]
    push_cast
    field_simp
    <;> ring
  have hv : 0 ≤ 1-density F p := by linarith [local_lower hf hg]
  rw [he] at hv
  have hb := local_bound κ (by positivity : 0 ≤ 1/(p:ℝ)) hr (char_cases F hf hg.2) hv
  have hh : ((1-density F p)*((factor p)⁻¹)^κ)*(1-squareLoss p) ≤ normFactor F p := by
    simpa [he,factor,squareLoss,normFactor,hg.1,one_div,div_pow,div_eq_mul_inv] using hb
  have h₀ := (factor_pos hg.1).ne'
  calc
    _ = ((1-density F p)*((factor p)⁻¹)^κ)*(1-squareLoss p)*(factor p)^κ := by
      rw [inv_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (pow_nonneg (factor_pos hg.1).le _)

theorem productAt_nonneg (hf : Nondegenerate F) {S : Finset ℕ}
    (hS : ∀ p ∈ S, good F p) : 0 ≤ productAt F S :=
  prod_nonneg fun p hp ↦ by linarith [local_lower hf (hS p hp)]

theorem mixed_bound (hf : Nondegenerate F) (S : Finset ℕ) (hS : ∀ p ∈ S, good F p) :
    productAt F S ≤ 2 * (∏ p ∈ S, normFactor F p) * (∏ p ∈ S, factor p)^κ := by
  have hm : productAt F S * (∏ p ∈ S, (1-squareLoss p)) ≤
      (∏ p ∈ S, normFactor F p) * (∏ p ∈ S, factor p)^κ := by
    rw [← prod_pow, ← prod_mul_distrib]
    unfold productAt
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ ?_ (fun p hp ↦ local_upper hf (hS p hp))
    intro p hp
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast (hS p hp).1.one_le
    have hp0 : (0:ℝ) < p := by linarith
    have hc : 0 ≤ 1-squareLoss p := by
      unfold squareLoss
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))
    exact mul_nonneg (by linarith [local_lower hf (hS p hp)]) hc
  have hl := correction_lower S (fun p hp ↦ (cut_low F).trans (hS p hp).2.le)
  nlinarith [mul_le_mul_of_nonneg_left hl (productAt_nonneg hf hS)]

theorem uniform_logarithmic (hf : Nondegenerate F) :
    ∃ C L : ℝ, 0 < C ∧ 1 < L ∧ ∀ Z : ℕ, L ≤ Z →
      productAt F (goodPrimes F Z) ≤ C / (Real.log Z)^(κ+1) := by
  let _ : Fact (¬ IsSquare (disc F : ℚ)) :=
    ⟨fun h ↦ hf.nonsquare ((isSquare_iff_exists_sq _).mp (Rat.isSquare_intCast_iff.mp h))⟩
  obtain ⟨A,LA,hA,hLA,ha⟩ := normEuler_logarithmic hf
  obtain ⟨B,LB,hB,hLB,hb⟩ := good_logarithmic F
  refine ⟨2*A*B^κ,max LA LB,by positivity,lt_of_lt_of_le hLA (le_max_left _ _),?_⟩
  intro Z hZ
  have hzA : LA ≤ (Z:ℝ) := (le_max_left _ _).trans hZ
  have hzB : LB ≤ (Z:ℝ) := (le_max_right _ _).trans hZ
  have hl : 0 < Real.log (Z:ℝ) := Real.log_pos (hLA.trans_le hzA)
  calc
    _ ≤ 2 * normEuler F Z * (goodProduct F Z)^κ :=
      mixed_bound hf _ (fun _ hp ↦ (mem_goodPrimes.mp hp).2)
    _ ≤ 2 * (A / Real.log Z) * (B / Real.log Z)^κ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ha Z hzA) (by norm_num))
        (pow_le_pow_left₀ (goodProduct_nonneg F Z) (hb Z hzB) κ)
        (pow_nonneg (goodProduct_nonneg F Z) κ) (by positivity)
    _ = _ := by rw [pow_succ,div_pow]; field_simp <;> ring

theorem remove_bound (hf : Nondegenerate F) (S O : Finset ℕ)
    (hS : ∀ p ∈ S, good F p) :
    productAt F (S\O) ≤ (2:ℝ)^O.card * productAt F S := by
  have hs : ∀ p ∈ S\O, good F p := fun p hp ↦ hS p (mem_sdiff.mp hp).1
  have hd : ∀ p ∈ S∩O, good F p := fun p hp ↦ hS p (mem_inter.mp hp).1
  have hd0 := productAt_nonneg hf hd
  have hh : 1 ≤ (2:ℝ)^(S∩O).card * productAt F (S∩O) := by
    have hh : 1 ≤ ∏ p ∈ S∩O, (2*(1-density F p)) := by
      calc
        1 = ∏ _p ∈ S∩O,(1:ℝ) := by simp
        _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ by norm_num)
          (fun p hp ↦ by linarith [local_lower hf (hd p hp)])
    simpa only [prod_mul_distrib,prod_const,productAt] using hh
  have hcard : (S∩O).card ≤ O.card := card_le_card inter_subset_right
  have hpow : (2:ℝ)^(S∩O).card ≤ (2:ℝ)^O.card := pow_le_pow_right₀ (by norm_num) hcard
  have hlow : 1 ≤ (2:ℝ)^O.card * productAt F (S∩O) :=
    hh.trans (mul_le_mul_of_nonneg_right hpow hd0)
  have hdis : Disjoint (S\O) (S∩O) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (mem_sdiff.mp hp).2 (mem_inter.mp hq).2
  have he : productAt F (S\O) * productAt F (S∩O) = productAt F S := by
    unfold productAt
    rw [← prod_union hdis]
    congr 1
    ext p
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  have hmul := mul_le_mul_of_nonneg_left hlow (productAt_nonneg hf hs)
  calc
    _ ≤ productAt F (S\O) * ((2:ℝ)^O.card * productAt F (S∩O)) :=
      by simpa only [mul_one] using hmul
    _ = (2:ℝ)^O.card * productAt F S := by rw [← he]; ring

theorem uniform_removed (hf : Nondegenerate F) (O : Finset ℕ) :
    ∃ C L : ℝ, 0 < C ∧ 1 < L ∧ ∀ Z : ℕ, L ≤ Z → ∀ r : ℕ,
      productAt F ((goodPrimes F Z\O)\{r}) ≤ C / (Real.log Z)^(κ+1) := by
  obtain ⟨C,L,hC,hL,h⟩ := uniform_logarithmic hf
  refine ⟨2*((2:ℝ)^O.card*C),L,by positivity,hL,?_⟩
  intro Z hZ r
  have hall : ∀ p ∈ goodPrimes F Z, good F p := fun _ hp ↦ (mem_goodPrimes.mp hp).2
  have hl := remove_bound hf (goodPrimes F Z\O) {r} (fun p hp ↦ hall p (mem_sdiff.mp hp).1)
  rw [card_singleton,pow_one] at hl
  have hu := (remove_bound hf (goodPrimes F Z) O hall).trans
    (mul_le_mul_of_nonneg_left (h Z hZ) (by positivity))
  exact hl.trans (by simpa only [mul_div_assoc] using
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2:ℝ)))

end ReciprocalSums.Quantitative.Upper
end
