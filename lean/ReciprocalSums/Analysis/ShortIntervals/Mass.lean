import ReciprocalSums.Analysis.ShortIntervals.Shell
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Finset ReciprocalSums.Analysis.BilinearSums
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Analysis.ShortIntervals
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

def prefixCost (T : Test D) (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ) (p B : ℝ) (H a : ℕ) : ℝ :=
  (range (H/a + 1)).sup' ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
    (fun h => boundedCost p B h (Factors T ω hF η a h B))

theorem prefixes_le {C : ℕ} (hd : TranslatedStepDropSpec.{0,0} s C)
    (T : Test D) (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (η : L →ₗ[ℚ] ℚ) {p : ℝ} (hp : 2 ≤ p)
    (ht : T.ComplexityLE p) (hn : T.normBound ≤ 1)
    (hη : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p) (hv : Vert T η) (H : ℕ) :
    PrefixMajorant H (seq T) (prefixCost T ω hF η p ((p+C)^C) H) := by
  intro a _ h hh
  have hx : ‖∑ m ∈ Ioc 0 h, seq T (a*m)‖ ≤ (h:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using (sum_le_sum (s:=Ioc 0 h) (f:=fun m => ‖seq T (a*m)‖)
      (g:=fun _ => (1:ℝ)) (fun m _ => unit_bound hn (a*m)))
  have hbig := large_dilate hd T ω hF η (by linarith : 1 ≤ p) ht hη hv a 0 h
  rw [Nat.zero_add] at hbig
  refine (boundedCost_le hx hbig).trans ?_
  exact Finset.le_sup' (s:=range (H/a+1)) (fun h => boundedCost p ((p+C)^C) h
    (Factors T ω hF η a h ((p+C)^C))) (b:=h) (mem_range.mpr (Nat.lt_succ_of_le hh))

def total (H U V : ℕ) (b e : ℕ → ℝ) : ℝ :=
  2*Real.log H*(∑ d ∈ Ioc 0 (min U H), b d) +
  Real.log H*(∑ d ∈ Ioc 0 (min (U*V) H), b d) +
  (Real.log H)^8*(∑ d ∈ Icc 1 (depth H), b d) +
  ∑ j ∈ range (Nat.log 2 H + 1), Real.sqrt
    ((↑(2^(j+1):ℕ):ℝ) * (1 + Real.log (2^(j+1):ℕ))^3 * ((Real.log H)^2 * e j))

theorem total_bounds (H U V : ℕ) (w : ℕ → ℂ) (b e : ℕ → ℝ)
    (h : ∀ j, correlations H U V j w ≤ e j) : plain H U V w b ≤ total H U V b e := by
  unfold plain total
  refine add_le_add le_rfl (sum_le_sum fun j _ => Real.sqrt_le_sqrt ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h j) (sq_nonneg _)) (by positivity)

theorem link {H : ℕ} (g : ZMod (6*H+1) → ℂ) (T : Test D)
    (he : ∀ m, g m = T.evalCyclic (6*H+1) (fun _ => m)) :
    ‖pair H (against g)‖ = ‖pair H (seq T)‖ := by
  have eq : pair H (against g) = star (pair H (seq T)) := by
    unfold pair
    rw [star_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [against, he, T.evalCyclic_natCast _ (fun _ => n) (fun _ => by have := (mem_Ioc.mp hn).2; omega)]
    simp [ReciprocalSums.FourierEstimates.signal,seq,star_mul,mul_comm]
  rw [eq,norm_star]
end ReciprocalSums.Analysis.ShortIntervals
