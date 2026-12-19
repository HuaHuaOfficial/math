import ReciprocalSums.Analysis.Nilmanifolds.StrictJoin
open ReciprocalSums.Analysis.DyadicTails ReciprocalSums.Analysis.Nilmanifolds Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open scoped Classical TensorProduct
noncomputable section
namespace ReciprocalSums.StrictRecurrence
set_option autoImplicit false
set_option maxHeartbeats 2000000
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff

abbrev Pairs := Finset (ℕ × ℕ)

def mass (H j : ℕ) (E : Pairs) : ℝ :=
  ∑ z ∈ E, (len H (cut H) j z.1 z.2:ℝ)

def shellSeries (H : ℕ) (E : ℕ → Pairs) :=
  ∑ j ∈ range (Nat.log 2 H + 1), Real.sqrt (shellWeight H j * mass H j (E j))

def aggregate (H : ℕ) (E : ℕ → Pairs) :=
  ∑ j ∈ range (Nat.log 2 H + 1), (2:ℝ)^j * mass H j (E j)

theorem mass_nn (H j : ℕ) (E : Pairs) : 0 ≤ mass H j E :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem aggregate_sq {H : ℕ} (hh : 1 ≤ H) (hl : 2 ≤ Real.log H) (E : ℕ → Pairs) :
    (shellSeries H E)^2 ≤ 48 * (Real.log H)^6 * aggregate H E := by
  let s := range (Nat.log 2 H + 1)
  let f := fun j => Real.sqrt (shellWeight H j * mass H j (E j))
  have hlog : 0 ≤ Real.log H := by linarith
  have hA : 0 ≤ aggregate H E :=
    sum_nonneg fun j _ => mul_nonneg (by positivity) (mass_nn H j _)
  have hc := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  have hw : (∑ j ∈ s, (f j)^2) ≤ 16 * (Real.log H)^5 * aggregate H E := by
    unfold aggregate
    rw [Finset.mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hm := mass_nn H j (E j)
    dsimp only [f]
    rw [Real.sq_sqrt (mul_nonneg (shellWeight_nonneg H j) hm)]
    exact (mul_le_mul_of_nonneg_right
      (shellWeight_le hh hl (Nat.lt_succ_iff.mp (mem_range.mp hj))) hm).trans_eq (by ring)
  have ht : (s.card:ℝ) ≤ 3 * Real.log H := by
    rw [show s.card = Nat.log 2 H + 1 from card_range _]
    exact nat_log2_add_one_le hh (by linarith)
  exact hc.trans ((mul_le_mul ht hw (by positivity) (by positivity)).trans_eq (by ring))

def limit (L : ℝ) (H : ℕ) : ℝ :=
  ((H:ℝ) * (Real.log H)^7 * Real.exp (-L))^2 / 1024

def density (L : ℝ) (H : ℕ) : ℝ :=
  (Real.log H)^13 * Real.exp (-L)^2 / 3072

theorem aggregate_budget {r A H : ℕ} (hh : 1 ≤ H) (hl : 2 ≤ Real.log H) (E : ℕ → Pairs)
    (h : aggregate H E ≤ limit (loss r A (power r) H) H) :
    shellSeries H E ≤ cost r A (power r) H / 16 := by
  have hx : 0 ≤ Real.log H := by linarith
  have hu : 6 * (H:ℝ) ≤ ((6 * H + 1:ℕ):ℝ) := by push_cast; linarith
  let y := (H:ℝ) * (Real.log H)^10 * Real.exp (-loss r A (power r) H)
  have hn : 0 ≤ y := by unfold y; positivity
  have hs : 6*y ≤ cost r A (power r) H := by
    unfold cost y
    rw [←mul_assoc,←mul_assoc]
    gcongr
  have hb := (aggregate_sq hh hl E).trans (mul_le_mul_of_nonneg_left h (by positivity))
  have he : 48 * (Real.log H)^6 * limit (loss r A (power r) H) H = 3/64*y^2 := by
    unfold limit y
    ring
  rw [he] at hb
  have hu' : shellSeries H E ≤ y / 4 := by nlinarith [sq_nonneg y]
  linarith

theorem by_shell {H : ℕ} {L : ℝ} (hh : 1 ≤ H) (hl : 2 ≤ Real.log H) (E : ℕ → Pairs)
    (h : ∀ j ∈ range (Nat.log 2 H+1), (2:ℝ)^j * mass H j (E j) ≤ density L H * (H:ℝ)^2) :
    aggregate H E ≤ limit L H := by
  have hx : 0 ≤ Real.log H := by linarith
  have hd : 0 ≤ density L H := by unfold density; positivity
  refine (sum_le_sum h).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (nat_log2_add_one_le hh (by linarith)) (by positivity)).trans_eq ?_
  unfold density limit
  ring

variable {r H : ℕ} (A : ℕ) (hr : Need r)
  {g : ZMod (6*H+1) → ℂ} (M : NativeCyclicModel r (6*H+1) (loss r A (power r) H) g)
  (η : M.L →ₗ[ℚ] ℚ)

def exceptions (j : ℕ) : Pairs :=
  let p := testScale r A H
  let U := cut H
  let C := strictExp r A hr
  (longOffDiagPairs H U U j (Nat.ceil (Real.sqrt (R H)))).filter (fun z =>
    (2:ℝ)^j * Real.exp (-p) < (len H U j z.1 z.2:ℝ) ∧
    StrictPairFactors M.test η z.1 z.2 (len H U j z.1 z.2) p ((p+C)^C))

theorem strict_of_aggregate (hh : 1 ≤ H) (hl : 2 ≤ Real.log H)
    (h : aggregate H (exceptions (H:=H) A hr M η) ≤ limit (loss r A (power r) H) H) :
    strictSum (H:=H) A hr M η ≤ cost r A (power r) H / 16 :=
  aggregate_budget (r:=r) (A:=A) hh hl _ h

end ReciprocalSums.StrictRecurrence
