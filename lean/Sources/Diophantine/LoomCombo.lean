import Mathlib

/-! Cusp-invariant auxiliary polynomials: one identity for all pairs of
    monomials; no coefficient bound depends on the actual leading degree. -/
open Filter Metric
open scoped Topology
noncomputable section
namespace DotsShield
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

def combo (U V : ℂ → ℂ) {d : ℕ} (c : Fin d → Fin d → ℤ) (z : ℂ) : ℂ :=
  ∑ i, ∑ j, (c i j : ℂ) * z^(3*d-i.val-2*j.val) * U z^i.val * V z^j.val

variable {U V p t : ℂ → ℂ} {d : ℕ} {c : Fin d → Fin d → ℤ} {z w : ℂ}

theorem combo_analytic (hU : AnalyticAt ℂ U z) (hV : AnalyticAt ℂ V z) :
    AnalyticAt ℂ (combo U V c) z := by
  unfold combo
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => ?_
  fun_prop

def pack (i : Fin d) (p u : ℂ) : ℂ := p^(d-i.val) * (p*u)^i.val

theorem pack_eq (i : Fin d) (p u : ℂ) : pack i p u = p^d * u^i.val := by
  rw [pack,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel i.isLt.le]

theorem pack_le (i : Fin d) {p u : ℂ} {K : ℝ} (hp : ‖p‖ ≤ K) (hpu : ‖p*u‖ ≤ K) :
    ‖pack i p u‖ ≤ K^d := by
  rw [pack,norm_mul,norm_pow,norm_pow]
  have hK := (norm_nonneg _).trans hp
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp _)
    (pow_le_pow_left₀ (norm_nonneg _) hpu _) (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add,Nat.sub_add_cancel i.isLt.le]

theorem cleared (U V p t : ℂ → ℂ) (c : Fin d → Fin d → ℤ) (z : ℂ) :
    (p z*t z)^d * combo U V c z =
      ∑ i, ∑ j, (c i j : ℂ)*z^(3*d-i.val-2*j.val)*pack i (p z) (U z)*pack j (t z) (V z) := by
  unfold combo
  simp_rw [Finset.mul_sum,pack_eq,mul_pow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem cleared_analytic (hp : AnalyticAt ℂ p z) (ht : AnalyticAt ℂ t z)
    (hu : AnalyticAt ℂ (fun x => p x * U x) z) (hv : AnalyticAt ℂ (fun x => t x * V x) z) :
    AnalyticAt ℂ (fun x => (p x*t x)^d * combo U V c x) z := by
  simp_rw [cleared]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => ?_
  have hc : AnalyticAt ℂ (fun x : ℂ => (c i j : ℂ)*x^(3*d-i.val-2*j.val)) z := by fun_prop
  exact (hc.mul ((hp.pow (d-i.val)).mul (hu.pow i.val))).mul
    ((ht.pow (d-j.val)).mul (hv.pow j.val))

theorem cleared_bound {K : ℝ} (hc : ∀ i j, |c i j| ≤ (d:ℤ)) (hz : ‖z‖ ≤ 1)
    (hp : ‖p z‖ ≤ K) (ht : ‖t z‖ ≤ K)
    (hu : ‖p z * U z‖ ≤ K) (hv : ‖t z * V z‖ ≤ K) :
    ‖(p z*t z)^d * combo U V c z‖ ≤ (8*K*K)^d := by
  have hK := (norm_nonneg _).trans hp
  have hd : (d:ℝ) ≤ 2^d := by exact_mod_cast (Nat.lt_two_pow_self (n:=d)).le
  rw [cleared]
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (d:ℝ) * 1 * K^d * K^d := by
      refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
      have hci : ‖(c i j:ℂ)‖ ≤ (d:ℝ) := by
        rw [Complex.norm_intCast,← Int.cast_abs]
        exact_mod_cast hc i j
      have hz' := pow_le_one₀ (norm_nonneg _) hz (n:=3*d-i.val-2*j.val)
      rw [norm_mul,norm_mul,norm_mul,norm_pow]
      exact mul_le_mul (mul_le_mul (mul_le_mul hci hz' (by positivity) (by positivity))
        (pack_le i hp hu) (norm_nonneg _) (by positivity)) (pack_le j ht hv)
        (norm_nonneg _) (by positivity)
    _ = (d:ℝ)^3 * K^d * K^d := by simp; ring
    _ ≤ ((2:ℝ)^d)^3 * K^d * K^d := by gcongr
    _ = _ := by rw [pow_right_comm, mul_pow,mul_pow]; norm_num

theorem combo_ratio (U V : ℂ → ℂ) (c : Fin d → Fin d → ℤ) (hz : z ≠ 0) :
    combo U V c z = z^(3*d) * ∑ i, ∑ j,
      (c i j:ℂ) * (U z/z)^i.val * (V z/z^2)^j.val := by
  unfold combo
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : z^(3*d) = z^(3*d-i.val-2*j.val) * z^i.val * (z^2)^j.val := by
    rw [← pow_mul,← pow_add,← pow_add]
    congr 1
    omega
  rw [he, div_pow,div_pow]
  field_simp

theorem transfer {F : ℂ → ℂ} {k : ℕ} (hk : 3*d ≤ k) (hz : z ≠ 0) (hw : w ≠ 0)
    (hf : ∀ x, combo U V c x = x^k * F x)
    (hu : U z/z=U w/w) (hv : V z/z^2=V w/w^2) :
    combo U V c z = z^(3*d) * (w^(k-3*d)* F w) := by
  have he := combo_ratio U V c hw
  rw [hf w] at he
  rw [combo_ratio U V c hz,hu,hv]
  congr 1
  apply mul_left_cancel₀ (pow_ne_zero (3*d) hw)
  rw [← he, ← mul_assoc, ← pow_add,show 3*d+(k-3*d)=k by omega]

#print axioms cleared_analytic
#print axioms cleared_bound
#print axioms transfer
end DotsShield
end