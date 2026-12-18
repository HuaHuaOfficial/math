import DotsCrossNorm

/-! A fixed deletion set and one variable prime cost a constant, uniformly
in the transported six-line local system and in the cutoff. -/
noncomputable section
namespace DotsLift.CrossPeak
open Finset DotsLift.CrossPrime
open scoped Classical
open G5.RootSemiEuler (squareLoss correction_lower local_bound)
open G5.RootRationalEuler (factor factor_pos)
set_option autoImplicit false
set_option maxHeartbeats 600000

def productAt (F : Forms 6) (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1-density F p)

variable {F : Forms 6}

theorem local_lower (hf : Nondegenerate F) {p : ℕ} (hg : good F p) :
    (1/2:ℝ) ≤ 1-density F p := by
  let _ : Fact p.Prime := ⟨hg.1⟩
  linarith [(density_bound F hf hg.2).2.1]

theorem local_upper (hf : Nondegenerate F) {p : ℕ} (hg : good F p) :
    (1-density F p)*(1-squareLoss p) ≤ normFactor F p * (factor p)^6 := by
  let _ : Fact p.Prime := ⟨hg.1⟩
  have hp0 : (0:ℝ) < p := by exact_mod_cast hg.1.pos
  have hp1 : (1:ℝ) < p := by exact_mod_cast hg.1.one_lt
  have hr : 1/(p:ℝ) < 1 := (div_lt_one hp0).mpr hp1
  have he : 1-density F p =
      (1-1/(p:ℝ))*(1-(((6:ℕ):ℝ)+(legendreSym p (disc F):ℝ))*(1/(p:ℝ))) := by
    rw [density_exact F hf hg.2]
    push_cast
    field_simp
    <;> ring
  have hv : 0 ≤ 1-density F p := by linarith [local_lower hf hg]
  rw [he] at hv
  have hb := local_bound 6 (by positivity : 0 ≤ 1/(p:ℝ)) hr (char_cases F hf hg.2) hv
  have hh : ((1-density F p)*((factor p)⁻¹)^6)*(1-squareLoss p) ≤ normFactor F p := by
    simpa [he,factor,squareLoss,normFactor,hg.1,one_div,div_pow,div_eq_mul_inv] using hb
  have h₀ := (factor_pos hg.1).ne'
  calc
    _ = ((1-density F p)*((factor p)⁻¹)^6)*(1-squareLoss p)*(factor p)^6 := by
      rw [inv_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (pow_nonneg (factor_pos hg.1).le _)

theorem productAt_nonneg (hf : Nondegenerate F) {S : Finset ℕ}
    (hS : ∀ p ∈ S, good F p) : 0 ≤ productAt F S :=
  prod_nonneg fun p hp ↦ by linarith [local_lower hf (hS p hp)]

theorem mixed_bound (hf : Nondegenerate F) (S : Finset ℕ) (hS : ∀ p ∈ S, good F p) :
    productAt F S ≤ 2 * (∏ p ∈ S, normFactor F p) * (∏ p ∈ S, factor p)^6 := by
  have hm : productAt F S * (∏ p ∈ S, (1-squareLoss p)) ≤
      (∏ p ∈ S, normFactor F p) * (∏ p ∈ S, factor p)^6 := by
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
      productAt F (goodPrimes F Z) ≤ C / (Real.log Z)^7 := by
  let _ : Fact (¬ IsSquare (disc F : ℚ)) :=
    ⟨fun h ↦ hf.nonsquare ((isSquare_iff_exists_sq _).mp (Rat.isSquare_intCast_iff.mp h))⟩
  obtain ⟨A,LA,hA,hLA,ha⟩ := normEuler_logarithmic hf
  obtain ⟨B,LB,hB,hLB,hb⟩ := good_logarithmic F
  refine ⟨2*A*B^6,max LA LB,by positivity,lt_of_lt_of_le hLA (le_max_left _ _),?_⟩
  intro Z hZ
  have hzA : LA ≤ (Z:ℝ) := (le_max_left _ _).trans hZ
  have hzB : LB ≤ (Z:ℝ) := (le_max_right _ _).trans hZ
  have hl : 0 < Real.log (Z:ℝ) := Real.log_pos (hLA.trans_le hzA)
  calc
    _ ≤ 2 * normEuler F Z * (goodProduct F Z)^6 :=
      mixed_bound hf _ (fun _ hp ↦ (mem_goodPrimes.mp hp).2)
    _ ≤ 2 * (A / Real.log Z) * (B / Real.log Z)^6 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ha Z hzA) (by norm_num))
        (pow_le_pow_left₀ (goodProduct_nonneg F Z) (hb Z hzB) 6)
        (pow_nonneg (goodProduct_nonneg F Z) 6) (by positivity)
    _ = _ := by field_simp <;> ring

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
      productAt F ((goodPrimes F Z\O)\{r}) ≤ C / (Real.log Z)^7 := by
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

end DotsLift.CrossPeak
#print axioms DotsLift.CrossPeak.uniform_removed
