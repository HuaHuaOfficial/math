import RootPrimeBlock
import RootDisjointBlocks

/-! An actual finite partition of every prime set up to a real sieve cutoff. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootPrimePartition

def cut (z : ℝ) (j : ℕ) : ℝ := Real.exp (Real.log z * (1/2:ℝ)^j)

theorem cut_zero {z : ℝ} (hz : 0 < z) : cut z 0 = z := by
  simp [cut, Real.exp_log hz]

theorem cut_pos (z : ℝ) (j : ℕ) : 0 < cut z j := Real.exp_pos _

theorem cut_rpow {z : ℝ} (hz : 0 < z) (j : ℕ) :
    cut z j = z ^ ((1/2:ℝ)^j) := by
  rw [Real.rpow_def_of_pos hz]
  rfl

theorem cut_square (z : ℝ) (j : ℕ) : cut z j = (cut z (j+1))^2 := by
  unfold cut
  rw [pow_two, ← Real.exp_add]
  congr 1
  rw [pow_succ]
  ring

theorem cut_antitone {z : ℝ} (hz : 1 ≤ z) : Antitone (cut z) := by
  apply antitone_nat_of_succ_le
  intro j
  apply Real.exp_le_exp.mpr
  have h := mul_nonneg (Real.log_nonneg hz) (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) j)
  rw [pow_succ]
  nlinarith

theorem exists_last {z : ℝ} (hz : 2 ≤ z) : ∃ n : ℕ, cut z n ≤ 2 := by
  have hz1 : 1 < z := by linarith
  have hzlog : 0 < Real.log z := Real.log_pos hz1
  have htwo : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos htwo hzlog)
    (by norm_num : (1/2:ℝ) < 1)
  refine ⟨n, ?_⟩
  unfold cut
  have hh := (lt_div_iff₀ hzlog).mp hn
  calc
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)
    _ = 2 := Real.exp_log (by norm_num)

def blocks (S : Finset ℕ) (z : ℝ) (j : ℕ) : Finset ℕ :=
  S.filter (fun p ↦ cut z (j+1) < (p:ℝ) ∧ (p:ℝ) ≤ cut z j)

theorem mem_blocks {S : Finset ℕ} {z : ℝ} {j p : ℕ} :
    p ∈ blocks S z j ↔ p ∈ S ∧ cut z (j+1) < (p:ℝ) ∧ (p:ℝ) ≤ cut z j := by
  simp only [blocks, Finset.mem_filter]

theorem block_subset (S : Finset ℕ) (z : ℝ) (j : ℕ) : blocks S z j ⊆ S :=
  fun _ hp ↦ (mem_blocks.mp hp).1

theorem block_disjoint (S : Finset ℕ) {z : ℝ} (hz : 1 ≤ z)
    {i j : ℕ} (hij : i ≠ j) : Disjoint (blocks S z i) (blocks S z j) := by
  apply Finset.disjoint_left.mpr
  intro p hi hj
  obtain ⟨_,hil,hiu⟩ := mem_blocks.mp hi
  obtain ⟨_,hjl,hju⟩ := mem_blocks.mp hj
  rcases lt_or_gt_of_ne hij with h | h
  · have hh := cut_antitone hz (show i+1 ≤ j by omega)
    linarith
  · have hh := cut_antitone hz (show j+1 ≤ i by omega)
    linarith

theorem interval_cover (z p : ℝ) (n : ℕ) (hl : cut z n < p) (hu : p ≤ cut z 0) :
    ∃ j < n, cut z (j+1) < p ∧ p ≤ cut z j := by
  induction n with
  | zero => exact False.elim (hl.not_ge hu)
  | succ n ih =>
    by_cases h : p ≤ cut z n
    · exact ⟨n,by omega,hl,h⟩
    · obtain ⟨j,hj,hjl,hju⟩ := ih (lt_of_not_ge h)
      exact ⟨j,by omega,hjl,hju⟩

theorem assembled_eq (S : Finset ℕ) {z : ℝ} (hz : 2 ≤ z) (n : ℕ)
    (hn : cut z n ≤ 2) (hS : ∀ p ∈ S, 19 ≤ p ∧ (p:ℝ) ≤ z) :
    G5.RootDisjointBlocks.assembled (fun j : Fin n ↦ blocks S z j.val) = S := by
  ext p
  rw [G5.RootDisjointBlocks.assembled,Finset.mem_biUnion]
  constructor
  · rintro ⟨j,_,hj⟩
    exact block_subset S z j.val hj
  · intro hp
    obtain ⟨hpl,hpu⟩ := hS p hp
    have hpl' : (19:ℝ) ≤ p := by exact_mod_cast hpl
    obtain ⟨j,hj,hl,hu⟩ := interval_cover z p n (by linarith)
      (by rwa [cut_zero (by linarith : 0<z)])
    exact ⟨⟨j,hj⟩,Finset.mem_univ _,mem_blocks.mpr ⟨hp,hl,hu⟩⟩

theorem prime_window (S : Finset ℕ) (z : ℝ) (j : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 19 ≤ p) :
    ∀ p ∈ blocks S z j, p.Prime ∧ max 2 (cut z (j+1)) < p ∧
      (p:ℝ) ≤ (max 2 (cut z (j+1)))^2 := by
  intro p hp
  obtain ⟨hmem,hl,hu⟩ := mem_blocks.mp hp
  obtain ⟨hprime,hlarge⟩ := hS p hmem
  have hlarge' : (19:ℝ) ≤ p := by exact_mod_cast hlarge
  refine ⟨hprime,max_lt (by linarith) hl,?_⟩
  rw [cut_square z j] at hu
  exact hu.trans (pow_le_pow_left₀ (cut_pos z (j+1)).le (le_max_right _ _) 2)

theorem block_density (S : Finset ℕ) (z : ℝ) (g : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime ∧ 19 ≤ p)
    (hg : ∀ p ∈ S, g p ≤ 6/(p:ℝ)) (j : ℕ) :
    (∑ p ∈ blocks S z j, g p) ≤ 72 := by
  exact G5.RootPrimeBlock.density_block _ g (max 2 (cut z (j+1)))
    (le_max_left _ _) (prime_window S z j hS)
    (fun p hp ↦ hg p (block_subset S z j hp))

theorem product_blocks (S : Finset ℕ) {z : ℝ} (hz : 2 ≤ z) (n : ℕ)
    (hn : cut z n ≤ 2) (hS : ∀ p ∈ S, 19 ≤ p ∧ (p:ℝ) ≤ z) (f : ℕ → ℝ) :
    (∏ j : Fin n, ∏ p ∈ blocks S z j.val, f p) = ∏ p ∈ S, f p := by
  conv_rhs => rw [← assembled_eq S hz n hn hS]
  unfold G5.RootDisjointBlocks.assembled
  apply (Finset.prod_biUnion ?_).symm
  intro i _ j _ hij
  exact block_disjoint S (by linarith) (fun h ↦ hij (Fin.ext h))

end G5.RootPrimePartition

#print axioms G5.RootPrimePartition.assembled_eq
#print axioms G5.RootPrimePartition.block_density
#print axioms G5.RootPrimePartition.product_blocks
