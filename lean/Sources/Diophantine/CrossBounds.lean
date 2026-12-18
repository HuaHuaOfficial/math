import DotsCrossEuler
import DotsCrossComplete
import RootErrorAbsorb

/-! The upper sieve is on the image of the same ideal support. No average
over coordinate maps is needed; each prime can have its own permutation. -/
noncomputable section
open scoped BigOperators Classical
namespace DotsLift.CrossPeak
open DotsLift.CrossPrime DotsLift.CrossSieve
open G5.RootSubsetMoment G5.RootAggregateError
open G5.RootTransportMoment (LocalPerm)
set_option autoImplicit false
set_option maxHeartbeats 550000

def count (F : Forms 6) (S : Finset ℕ) (E : LocalPerm) (Y : ℕ) : ℕ :=
  ((G5.RootSignedBox.square Y).filter (fun z ↦ ∀ p∈S,¬bad F E p z)).card

def tail (Y Z : ℕ) : ℝ :=
  4*((Y:ℝ)*(⌊(Z:ℝ)^sieveExponent⌋₊:ℝ)^2+(⌊(Z:ℝ)^sieveExponent⌋₊:ℝ)^3)

variable {F : Forms 6}

theorem finite_upper (hf : Nondegenerate F) (Y Z : ℕ) (hZ : 2≤Z) (S : Finset ℕ)
    (hS : ∀ p∈S,good F p ∧ p≤Z) (E : LocalPerm) :
    (count F S E Y:ℝ) ≤ 2*(2*(Y:ℝ))^2*productAt F S + tail Y Z := by
  let R : ℕ → ℝ := fun d ↦ 4*((Y:ℝ)*d+(d:ℝ)^2)
  have hg : ∀ p∈S,0≤density F p ∧ density F p≤1/2 ∧ density F p≤9/(p:ℝ) := by
    intro p hp
    let _ : Fact p.Prime := ⟨(hS p hp).1.1⟩
    exact density_bound F hf (hS p hp).1.2
  have hb := sieve_bounds (G5.RootSignedBox.square Y) (fun _ ↦ 1) (bad F E) S
    (density F) (Z:ℝ) ((2*(Y:ℝ))^2) R
    (by exact_mod_cast hZ)
    (fun p hp ↦ ⟨(hS p hp).1.1,(cut_low F).trans (hS p hp).1.2.le,by exact_mod_cast (hS p hp).2⟩)
    hg (sq_nonneg _) (by intros;norm_num) (by intros;dsimp [R];positivity)
    (by
      intro T hT _
      simpa only [R,Nat.cast_prod] using subset_moment F E Y T
        (fun p hp ↦ (hS p (hT hp)).1.1))
  have he : (∑ d∈Finset.Icc 1 ⌊(Z:ℝ)^sieveExponent⌋₊,R d) ≤ tail Y Z :=
    polynomial_sum_bound ⌊(Z:ℝ)^sieveExponent⌋₊ 4 (Y:ℝ) (by norm_num) (by positivity)
  have hc : sifted (G5.RootSignedBox.square Y) (fun _ ↦ 1) (bad F E) S=(count F S E Y:ℝ) := by
    simp only [sifted,count,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact (hc.symm.trans_le hb.2).trans (add_le_add le_rfl he)

theorem tail_bound (Y Z : ℕ) (hZ : 2≤Z) (hscale : (Z:ℝ)^(4*sieveExponent) ≤ Y) :
    tail Y Z ≤ 8*(Y:ℝ)^2/(Real.log Z)^7 := by
  have hZ1 : (1:ℝ)<Z := by exact_mod_cast (show 1<Z by omega)
  have hZ0 : (0:ℝ)≤Z := by positivity
  have hlpos : 0<Real.log Z := Real.log_pos hZ1
  have hlZ : Real.log Z≤(Z:ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<Z)).trans (by linarith)
  have hlZ' : (Real.log Z)^2 ≤ (Z:ℝ)^4 :=
    (pow_le_pow_left₀ hlpos.le hlZ 2).trans (pow_le_pow_right₀ hZ1.le (by decide : 2≤4))
  have hh := G5.RootErrorAbsorb.polynomial_absorb 4 Y Z
    (⌊(Z:ℝ)^sieveExponent⌋₊:ℝ) ((Real.log Z)^2) (Real.log Z) sieveExponent 4
    (by norm_num) hZ1.le (by positivity) (Nat.floor_le (pow_nonneg hZ0 _))
    (by positivity) hlZ' hlpos.le hlZ (by unfold sieveExponent; omega) (by decide) hscale
  apply (le_div_iff₀ (pow_pos hlpos 7)).mpr
  rw [mul_assoc,← pow_add] at hh
  simpa only [tail,show 2+(4+1) = (7:ℕ) by rfl,show (2:ℝ)*4=8 by norm_num] using hh

theorem count_upper (hf : Nondegenerate F) (O : Finset ℕ) :
    ∃ C Z₀ : ℝ,0<C ∧ 2≤Z₀ ∧ ∀ Y Z : ℕ,Z₀≤Z →
      (Z:ℝ)^(4*sieveExponent)≤Y → ∀ r : ℕ, ∀ E : LocalPerm,
      (count F ((goodPrimes F Z\O)\{r}) E Y:ℝ) ≤
        C*(Y:ℝ)^2/(Real.log Z)^7 := by
  obtain ⟨C,Z₀,hC,hZ₀,hEuler⟩ := uniform_removed hf O
  refine ⟨8*C+8,max 2 Z₀,by positivity,le_max_left _ _,?_⟩
  intro Y Z hZ hscale r E
  have hZ2 : 2≤Z := by exact_mod_cast (le_max_left 2 Z₀).trans hZ
  have hS : ∀ p∈((goodPrimes F Z\O)\{r}), good F p ∧ p≤Z := by
    intro p hp
    obtain ⟨hpZ,hgood⟩ := mem_goodPrimes.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
    exact ⟨hgood,hpZ⟩
  have he := hEuler Z ((le_max_right _ _).trans hZ) r
  calc
    _ ≤ 2*(2*(Y:ℝ))^2*productAt F ((goodPrimes F Z\O)\{r}) + tail Y Z :=
      finite_upper hf Y Z hZ2 _ hS E
    _ ≤ 2*(2*(Y:ℝ))^2*(C/(Real.log Z)^7)+8*(Y:ℝ)^2/(Real.log Z)^7 :=
      add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) (tail_bound Y Z hZ2 hscale)
    _ = _ := by ring

end DotsLift.CrossPeak
#print axioms DotsLift.CrossPeak.finite_upper
#print axioms DotsLift.CrossPeak.tail_bound
#print axioms DotsLift.CrossPeak.count_upper
