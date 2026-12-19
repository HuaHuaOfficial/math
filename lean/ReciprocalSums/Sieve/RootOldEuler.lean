import ReciprocalSums.Sieve.RootMixedEuler

/-! Removing any fixed finite old support preserves the uniform mixed Euler bound. -/
noncomputable section
open Finset
open scoped Classical
namespace G5.RootOldEuler
open G5.RootMixedEuler G5.RootNormEuler

theorem local_lower {K : ℤ} {p : ℕ} (hp : ReciprocalSums.Arithmetic.Local.good K p)
    (s : Finset (Fin 4)) (j : ℕ) :
    (1/2:ℝ) ≤ (1-ReciprocalSums.Arithmetic.Local.semiDensity K s p)*ReciprocalSums.Arithmetic.Local.normalizer p^(s.card-j) := by
  have hh : (19:ℝ) ≤ p := by exact_mod_cast hp.2.1
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have hnorm : 1 ≤ ReciprocalSums.Arithmetic.Local.normalizer p := by
    unfold ReciprocalSums.Arithmetic.Local.normalizer
    exact (le_div_iff₀ h1).mpr (by linarith)
  have hpw : 1 ≤ ReciprocalSums.Arithmetic.Local.normalizer p^(s.card-j) := one_le_pow₀ hnorm
  have hd := (ReciprocalSums.Arithmetic.Local.semiDensity_bound hp s).2.2
  have h0 : 0 ≤ 1-ReciprocalSums.Arithmetic.Local.semiDensity K s p := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hpw h0]

theorem remove_bound {K : ℤ} (S O : Finset ℕ)
    (hS : ∀ p ∈ S, ReciprocalSums.Arithmetic.Local.good K p) (s : ℕ → Finset (Fin 4)) (j : ℕ) :
    mixed K (S\O) s j ≤ (2:ℝ)^O.card * mixed K S s j := by
  have hs : ∀ p ∈ S\O, ReciprocalSums.Arithmetic.Local.good K p := fun p hp ↦ hS p (mem_sdiff.mp hp).1
  have hd : ∀ p ∈ S∩O, ReciprocalSums.Arithmetic.Local.good K p := fun p hp ↦ hS p (mem_inter.mp hp).1
  have hd0 := mixed_nonneg hd s j
  have hh : 1 ≤ (2:ℝ)^(S∩O).card * mixed K (S∩O) s j := by
    have hh : 1 ≤ ∏ p ∈ S∩O,
        (2*((1-ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p)*ReciprocalSums.Arithmetic.Local.normalizer p^((s p).card-j))) := by
      calc
        1 = ∏ _p ∈ S∩O,(1:ℝ) := by simp
        _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ by norm_num)
          (fun p hp ↦ by linarith [local_lower (hd p hp) (s p) j])
    simpa only [prod_mul_distrib,prod_const,mixed] using hh
  have hcard : (S∩O).card ≤ O.card := card_le_card inter_subset_right
  have hpow : (2:ℝ)^(S∩O).card ≤ (2:ℝ)^O.card := pow_le_pow_right₀ (by norm_num) hcard
  have hlow : 1 ≤ (2:ℝ)^O.card * mixed K (S∩O) s j :=
    hh.trans (mul_le_mul_of_nonneg_right hpow hd0)
  have hdis : Disjoint (S\O) (S∩O) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (mem_sdiff.mp hp).2 (mem_inter.mp hq).2
  have he : mixed K (S\O) s j * mixed K (S∩O) s j = mixed K S s j := by
    unfold mixed
    rw [← prod_union hdis]
    congr 1
    ext p
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  have hmul := mul_le_mul_of_nonneg_left hlow (mixed_nonneg hs s j)
  calc
    _ ≤ mixed K (S\O) s j * ((2:ℝ)^O.card * mixed K (S∩O) s j) :=
      by simpa only [mul_one] using hmul
    _ = (2:ℝ)^O.card * mixed K S s j := by rw [← he]; ring

theorem original_family_without (N : ℕ) (hN : 3≤N) (O : Finset ℕ) :
    ∃ C L : ℝ, 0<C ∧ 1<L ∧ ∀ Z : ℕ, L≤Z →
      ∀ j : ℕ, j≤4 → ∀ s : ℕ → Finset (Fin 4),
      (∀ p ∈ goodPrimes (4*(N+5):ℤ) Z, j≤(s p).card) →
      mixed (4*(N+5):ℤ) (goodPrimes (4*(N+5):ℤ) Z\O) s j ≤
        C/(Real.log Z)^(j+1) := by
  obtain ⟨C,L,hC,hL,h⟩ := original_family N hN
  refine ⟨(2:ℝ)^O.card*C,L,by positivity,hL,?_⟩
  intro Z hZ j hj s hs
  exact (remove_bound _ O (fun p hp ↦ (mem_goodPrimes.mp hp).2) s j).trans
    (by simpa only [mul_div_assoc] using
      mul_le_mul_of_nonneg_left (h Z hZ j hj s hs) (by positivity : 0≤(2:ℝ)^O.card))

end G5.RootOldEuler
