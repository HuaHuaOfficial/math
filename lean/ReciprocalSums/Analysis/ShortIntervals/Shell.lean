import ReciprocalSums.Analysis.ShortIntervals.Pair
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold OAI.Problem337 ReciprocalSums.Analysis.BilinearSums Finset
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.ShortIntervals
set_option autoImplicit false
set_option maxHeartbeats 1200000

def left (U j : ℕ) := max U (2^j-1)
def len (H U j a b : ℕ) :=
  min (min H (2^(j+1)-1)) (min (H/a) (H/b)) - left U j

theorem clipped (H U j a b : ℕ) (ha : 0 < a) (hb : 0 < b) (w : ℕ → ℂ) :
    (∑ m ∈ VaughanDyadic.shell U H j,
      mask H w m a * (starRingEnd ℂ) (mask H w m b)) =
    ∑ m ∈ Ioc (left U j) (left U j + len H U j a b), w (a*m) * star (w (b*m)) := by
  have eq : (VaughanDyadic.shell U H j).filter (fun m => m*a ≤ H ∧ m*b ≤ H) =
      Ioc (left U j) (left U j + len H U j a b) := by
    ext m
    rw [mem_filter,VaughanDyadic.mem_shell,mem_Ioc,← Nat.le_div_iff_mul_le ha,
      ← Nat.le_div_iff_mul_le hb]
    unfold len left
    have h0 : 0 < 2^j := by positivity
    omega
  rw [← eq,sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases h1 : m*a ≤ H <;> by_cases h2 : m*b ≤ H <;>
    simp [mask,h1,h2,Nat.mul_comm a m,Nat.mul_comm b m]

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

def boundedCost (p B : ℝ) (h : ℕ) (P : Prop) : ℝ :=
  if Real.exp B ≤ (h:ℝ) ∧ ¬ P then (h:ℝ)*Real.exp (-p) else h

theorem boundedCost_le {p B : ℝ} {h : ℕ} {P : Prop} {x : ℝ}
    (hx : x ≤ h) (himp : Real.exp B ≤ (h:ℝ) → (h:ℝ)*Real.exp (-p) ≤ x → P) :
    x ≤ boundedCost p B h P := by
  unfold boundedCost
  split
  next hy => exact le_of_not_ge (fun he => hy.2 (himp hy.1 he))
  next => exact hx

theorem unit_bound {T : Test D} (hn : T.normBound ≤ 1) (m : ℕ) :
    ‖seq T m‖ ≤ 1 := (T.norm_eval_le _).trans (by exact_mod_cast hn)

theorem cross_le {T : Test D} (hn : T.normBound ≤ 1) (a b l h : ℕ) :
    ‖cross T a b l h‖ ≤ h := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ Ioc l (l+h), (1:ℝ) := by
      refine sum_le_sum fun m _ => ?_
      rw [norm_mul,norm_star]
      exact mul_le_one₀ (unit_bound hn _) (norm_nonneg _) (unit_bound hn _)
    _ = _ := by simp

def pairCost (T : Test D) (η : L →ₗ[ℚ] ℚ) (p B : ℝ) (H U V j : ℕ) : ℝ :=
  let I := Ioc V (H / 2^j)
  ∑ a ∈ I, ∑ b ∈ I, boundedCost p B (len H U j a b)
    (PairFactors T η a b (len H U j a b) p B)

theorem correlations_le (r : ℕ) (hs : 2 ≤ r) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L r d} (T : Test D) (η : L →ₗ[ℚ] ℚ)
    {p : ℝ}, 2 ≤ p → T.ComplexityLE p → T.normBound ≤ 1 → Vert T η →
    ∀ H U V j, correlations H U V j (seq T) ≤ pairCost T η p ((p+C)^C) H U V j := by
  obtain ⟨C,hC,h⟩ := large_pair r hs
  refine ⟨C,hC,?_⟩
  intro L _ _ d _ _ _ _ D T η p hp ht hn hv H U V j
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  rw [clipped H U j a b (Nat.zero_le V |>.trans_lt (mem_Ioc.mp ha).1)
    (Nat.zero_le V |>.trans_lt (mem_Ioc.mp hb).1)]
  exact boundedCost_le (cross_le hn a b _ _) (h T η hp ht hv a b _ _)
end ReciprocalSums.Analysis.ShortIntervals
