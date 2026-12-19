import ReciprocalSums.Analysis.CorrelationEstimates.Signed
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction ArithmeticFunction.zeta Classical
noncomputable section
namespace ReciprocalSums.Analysis.CorrelationEstimates
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- Pull back an interval and its tag, including nonunit multipliers. -/
def pull {H : ℕ} (m V : ℕ) (_hm : 0 < m) (hv : V ≤ H/m) (t : Piece H) : Piece (H/m) where
  a := max V (t.a/m)
  b := max V (t.b/m)
  ab := max_le_max le_rfl (Nat.div_le_div_right t.ab)
  hi := max_le hv (Nat.div_le_div_right t.hi)
  q := t.q
  pos := t.pos
  tag := fun x => t.tag ((m : ZMod t.q) * x)
  bound := fun _ => t.bound _

theorem pull_eval {H : ℕ} (m V : ℕ) (hm : 0 < m) (hv : V ≤ H/m) (t : Piece H) (n : ℕ) :
    (pull m V hm hv t).eval n = if V < n then t.eval (m*n) else 0 := by
  have hx (x : ℕ) : n ≤ x / m ↔ m*n ≤ x := by
    rw [Nat.le_div_iff_mul_le hm,Nat.mul_comm]
  have hy (x : ℕ) : x / m < n ↔ x < m*n := by
    rw [← not_le,hx,not_le]
  have he : n ∈ Ioc (max V (t.a/m)) (max V (t.b/m)) ↔ V < n ∧ m*n ∈ Ioc t.a t.b := by
    simp only [mem_Ioc,max_lt_iff,le_max_iff,hx,hy]
    omega
  simp only [Piece.eval,pull,he,Nat.cast_mul,ite_and] <;> split_ifs <;> rfl

def liftRows (u : ℕ → ℂ) (m n : ℕ) := u (m*n)

theorem admissible {H U V J : ℕ} (hv : 1 ≤ V) (t : Fin J → Piece H)
    (ht : (∑ i, ((t i).q:ℝ)) ≤ Real.sqrt (R V))
    (hu : ∀ n ∈ Ioc 0 H, ‖approxSum t n‖ ≤ 1) :
    Rows H U V (liftRows (approxSum t)) := by
  intro m hm hn
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le U) (mem_Ioc.mp hm).1
  refine ⟨?_, J, fun i => pull m V hm0 hn.le (t i), ?_, ?_⟩
  · intro n h
    have hl := (mem_Ioc.mp h).1
    have hh := (Nat.le_div_iff_mul_le hm0).mp (mem_Ioc.mp h).2
    exact hu _ (mem_Ioc.mpr ⟨Nat.mul_pos hm0 (by omega),by rwa [Nat.mul_comm]⟩)
  · exact ht.trans (Real.sqrt_le_sqrt (Real.exp_le_exp.mpr (width_mono hv hn.le)))
  · intro n _
    simp only [approxSum,pull_eval,liftRows]
    by_cases h : V < n <;> simp [h]

theorem stable (H U V : ℕ) (w u : ℕ → ℂ) :
    rest (w + u) (liftRows u) = liftRows w ∧
    main H U V (w + u) (liftRows u) =
      first H U w - second H U V w - ReciprocalSums.Analysis.BilinearSums.model H w + main H U V u (liftRows u) := by
  constructor
  · funext m n
    simp [rest,liftRows]
  · simp only [main,first,second,ReciprocalSums.Analysis.BilinearSums.model,Pi.add_apply,mul_add,sum_add_distrib]
    ring

/-- Regression check for tests carrying large piecewise periodic means. -/
theorem drift :
    ∀ᶠ H : ℕ in atTop, ∀ V U J : ℕ, H ≤ V^4 → V ≤ H.sqrt →
    ∀ t : Fin J → Piece H, (∑ i, ((t i).q:ℝ)) ≤ Real.sqrt (R V) →
    (∀ n ∈ Ioc 0 H, ‖approxSum t n‖ ≤ 1) →
    ‖main H U V (approxSum t) (liftRows (approxSum t))‖ ≤
      14*((H:ℝ)/Real.sqrt (R H)) + 3*((H:ℝ)/R H) +
      (H:ℝ)*(1+Real.log H)^2 * (16/Real.sqrt (R V)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 uniform_error
  filter_upwards [local_bound,vaughan_error,eventually_ge_atTop ((M+1)^4)] with H hl he hH
  intro V U J hv4 hV t ht hu
  have hmv : M+1 ≤ V := by
    by_contra! hx
    exact (not_lt_of_ge (hH.trans hv4)) (Nat.pow_lt_pow_left hx (by decide))
  have hv : 1 ≤ V := by omega
  have ha := hM V (by omega)
  let u := approxSum t
  have hp := admissible (U:=U) hv t ht hu
  have hm := ha H U u _ hp
  have hz : residual H U V (rest u (liftRows u)) = 0 := by simp [residual,rest,liftRows]
  rw [hz,sub_zero] at hm
  have h1 := hl J t (ht.trans (Real.sqrt_le_sqrt
    (Real.exp_le_exp.mpr (width_mono hv (hV.trans (Nat.sqrt_le_self _))))))
  have h2 := he u hu U V hV
  have eq : main H U V u (liftRows u) = pair H u - (pair H u - combined H U V u) -
      (bilinear H U V u - restore H U V (liftRows u)) := by unfold main combined; ring
  change ‖main H U V u (liftRows u)‖ ≤ _
  rw [eq]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) hm)
end ReciprocalSums.Analysis.CorrelationEstimates
