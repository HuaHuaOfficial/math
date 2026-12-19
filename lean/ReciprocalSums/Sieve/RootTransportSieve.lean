import ReciprocalSums.Sieve.RootTransportMoment
import ReciprocalSums.Sieve.RootErrorAbsorb
import ReciprocalSums.Sieve.RootVariableDeletion

/-! The actual box sieve is uniform under all invertible local coordinate changes. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootTransportSieve
open G5.RootSignedBox G5.RootSubsetMoment G5.RootCompleteSieve G5.RootAggregateError
open G5.RootTransportMoment G5.RootMixedEuler G5.RootNormEuler
open G5.RootBoxSieve (normalizing remainder)
open G5.RootBoxMoment (errConst)

def count (K : ℤ) (S : Finset ℕ) (s : ℕ → Finset (Fin 4)) (E : LocalPerm) (Y : ℕ) : ℕ :=
  ((square Y).filter (fun z ↦ ∀ p∈S,¬bad K s E p z)).card

theorem actual_upper (K : ℤ) (Y Z : ℕ) (hZ : 2≤Z) (S : Finset ℕ)
    (hS : ∀ p∈S,ReciprocalSums.Arithmetic.Local.good K p ∧ p≤Z)
    (s : ℕ → Finset (Fin 4)) (E : LocalPerm) :
    (count K S s E Y:ℝ) ≤
      2*(2*(Y:ℝ))^2*(∏ p∈S,(1-ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p)) +
        remainder 1 1 Y Z := by
  let F : ℕ → ℝ := fun d ↦ 4*((Y:ℝ)*d+(d:ℝ)^2)
  have hg : ∀ p∈S,0≤ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p ∧
      ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p≤1/2 ∧ ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p≤6/(p:ℝ) := by
    intro p hp
    have h := ReciprocalSums.Arithmetic.Local.semiDensity_bound (hS p hp).1 (s p)
    exact ⟨h.1,h.2.2,h.2.1⟩
  have hb := sieve_bounds (square Y) (fun _ ↦ 1) (bad K s E) S
    (fun p ↦ ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p) (Z:ℝ) ((2*(Y:ℝ))^2) F
    (by exact_mod_cast hZ)
    (fun p hp ↦ ⟨(hS p hp).1.1,(hS p hp).1.2.1,by exact_mod_cast (hS p hp).2⟩)
    hg (sq_nonneg _) (by intros;norm_num) (by intros;dsimp [F];positivity)
    (by
      intro T hT _
      simpa only [F,Nat.cast_prod] using subset_moment K s E Y T
        (fun p hp ↦ (hS p (hT hp)).1.1))
  have he : (∑ d∈Finset.Icc 1 ⌊(Z:ℝ)^sieveExponent⌋₊,F d) ≤ remainder 1 1 Y Z := by
    convert polynomial_sum_bound ⌊(Z:ℝ)^sieveExponent⌋₊ 4 (Y:ℝ)
      (by norm_num) (by positivity) using 1 <;> norm_num [F,remainder,errConst]
  have hc : sifted (square Y) (fun _ ↦ 1) (bad K s E) S=(count K S s E Y:ℝ) := by
    simp only [sifted,count,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact (hc.symm.trans_le hb.2).trans (add_le_add le_rfl he)

theorem normalized_upper (K : ℤ) (Y Z : ℕ) (hZ : 2≤Z) (S : Finset ℕ)
    (hS : ∀ p∈S,ReciprocalSums.Arithmetic.Local.good K p ∧ p≤Z)
    (s : ℕ → Finset (Fin 4)) (E : LocalPerm) (j : ℕ) :
    (count K S s E Y:ℝ)*normalizing S s j ≤
      8*(Y:ℝ)^2*mixed K S s j+remainder 1 1 Y Z*normalizing S s j := by
  have hw : 0≤normalizing S s j := by
    apply Finset.prod_nonneg
    intro p hp
    apply pow_nonneg
    exact (show (0:ℝ)≤1 by norm_num).trans
      (G5.RootNormalization.normalizer_one (by have := (hS p hp).1.2.1;omega))
  have he : (∏ p∈S,(1-ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p))*normalizing S s j=mixed K S s j :=
    (Finset.prod_mul_distrib).symm
  have hh := mul_le_mul_of_nonneg_right (actual_upper K Y Z hZ S hS s E) hw
  rw [add_mul,mul_assoc,he] at hh
  convert hh using 1 <;> ring

theorem original_upper (n : ℕ) (hn : 3≤n) (O : Finset ℕ) (b : ℕ) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ Y Z : ℕ,Z₀≤Z →
      (Z:ℝ)^(4*sieveExponent)≤Y →
      ∀ T : Finset ℕ,T.card≤b → ∀ j : ℕ,j≤4 →
      ∀ s : ℕ → Finset (Fin 4),
      (∀ p∈goodPrimes (4*(n+5):ℤ) Z,j≤(s p).card) → ∀ E : LocalPerm,
      (count (4*(n+5)) ((goodPrimes (4*(n+5):ℤ) Z\O)\T) s E Y:ℝ)*
          normalizing ((goodPrimes (4*(n+5):ℤ) Z\O)\T) s j ≤
        C*(Y:ℝ)^2/(Real.log Z)^(j+1) := by
  obtain ⟨C,Z₀,hC,hZ₀,hEuler⟩ := G5.RootVariableDeletion.original_family n hn O b
  refine ⟨8*C+8,max 2 Z₀,by positivity,le_max_left _ _,?_⟩
  intro Y Z hZ hscale T hT j hj s hs E
  have hZ2 : 2≤Z := by exact_mod_cast (le_max_left 2 Z₀).trans hZ
  have hS : ∀ p∈((goodPrimes (4*(n+5):ℤ) Z\O)\T),
      ReciprocalSums.Arithmetic.Local.good (4*(n+5)) p ∧ p≤Z := by
    intro p hp
    obtain ⟨hpZ,hgood⟩ := mem_goodPrimes.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
    exact ⟨hgood,hpZ⟩
  have herr := G5.RootErrorAbsorb.actual_remainder 1 1 (Y:ℝ) Z hZ2 _
    (fun p hp ↦ ⟨by have := (hS p hp).1.2.1;omega,(hS p hp).2⟩) s j hj hscale
  have he := hEuler Z ((le_max_right _ _).trans hZ) T hT j hj s hs
  calc
    _ ≤ 8*(Y:ℝ)^2*mixed (4*(n+5)) ((goodPrimes (4*(n+5):ℤ) Z\O)\T) s j+
        remainder 1 1 Y Z*normalizing ((goodPrimes (4*(n+5):ℤ) Z\O)\T) s j :=
      normalized_upper _ Y Z hZ2 _ hS s E j
    _ ≤ 8*(Y:ℝ)^2*(C/(Real.log Z)^(j+1))+2*errConst 1 1*(Y:ℝ)^2/(Real.log Z)^(j+1) :=
      add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) herr
    _ = _ := by norm_num [errConst];ring

end G5.RootTransportSieve
