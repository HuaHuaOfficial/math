import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Order.Filter.AtTopBot.Basic

/- A single coefficient height, fixed before d; no subdivision of the q-disc. -/
open Finset Filter
open scoped BigOperators
noncomputable section
namespace DotsG5Auxiliary
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem count_slots {A H K d : ℕ} (hk : 0 < K) (hd : 0 < d)
    (hH : (3 * (8*K)) ^ A ≤ H) :
    Fintype.card (Fin (A*d) → Fin (2*(8*K)^d+1)) <
      Fintype.card (Fin d → Fin d → Fin (H+1)) := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  have hp : 1 ≤ (8*K)^d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h3 : 3 ≤ 3^d := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ (3:ℕ) by decide) (show 1 ≤ d from hd)
  have hsize : 2*(8*K)^d+1 ≤ (3*(8*K))^d := by
    rw [mul_pow (3:ℕ) (8*K) d]
    exact le_trans (by omega : 2*(8*K)^d+1 ≤ 3*(8*K)^d) (Nat.mul_le_mul_right _ h3)
  calc
    _ ≤ ((3*(8*K))^d)^(A*d) := Nat.pow_le_pow_left hsize _
    _ = (((3*(8*K))^A)^d)^d := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    _ < _ := by
      exact Nat.pow_lt_pow_left (Nat.pow_lt_pow_left (by omega) hd.ne') hd.ne'

def row {d H : ℕ} (b : Fin d → Fin d → ℤ) (x : Fin d → Fin d → Fin (H+1)) : ℤ :=
  ∑ i, ∑ j, (↑(x i j).val : ℤ) * b i j

theorem row_bound {d H K : ℕ} (hH : H ≤ d) {b : Fin d → Fin d → ℤ}
    (hb : ∀ i j, |b i j| ≤ (K:ℤ)^d) (x : Fin d → Fin d → Fin (H+1)) :
    |row b x| ≤ (↑((8*K)^d):ℤ) := by
  have hx (i j : Fin d) : ↑(x i j).val ≤ (H:ℤ) := by
    exact_mod_cast Nat.le_of_lt_succ (x i j).isLt
  have h₁ (i : Fin d) :
      |∑ j, (↑(x i j).val : ℤ) * b i j| ≤ (d:ℤ)*(H*K^d) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin d, (H:ℤ)*K^d := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul (hx i j) (hb i j) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, (d:ℤ)*(H*K^d) := Finset.sum_le_sum fun i _ => h₁ i
    _ = (d:ℤ)*(d*(H*K^d)) := by simp
    _ ≤ _ := by
      have h : (d:ℤ) ≤ (2:ℤ)^d := by exact_mod_cast (Nat.lt_two_pow_self (n:=d)).le
      have hh : (H:ℤ) ≤ (2:ℤ)^d := le_trans (by exact_mod_cast hH) h
      have hb' : (↑((8*K)^d):ℤ) = 2^d*(2^d*(2^d*(K:ℤ)^d)) := by
        push_cast
        rw [show (8:ℤ) = 2*(2*2) by norm_num]
        simp only [mul_pow,mul_assoc]
      rw [hb']
      exact mul_le_mul h (mul_le_mul h (mul_le_mul_of_nonneg_right hh (by positivity))
        (by positivity) (by positivity)) (by positivity) (by positivity)

def encode (M : ℕ) (z : ℤ) (hz : |z| ≤ M) : Fin (2*M+1) :=
  ⟨(z+M).toNat, by have := abs_le.mp hz; omega⟩

theorem collide (A K : ℕ) (hk : 0 < K) :
    ∃ H : ℕ, ∀ᶠ d : ℕ in atTop, ∀ b : ℕ → Fin d → Fin d → ℤ,
      (∀ n < A*d, ∀ i j, |b n i j| ≤ (K:ℤ)^d) →
      ∃ c : Fin d → Fin d → ℤ, c ≠ 0 ∧ (∀ i j, |c i j| ≤ (H:ℤ)) ∧
        ∀ n < A*d, (∑ i, ∑ j, c i j * b n i j) = 0 := by
  let H := (3*(8*K)) ^ A
  refine ⟨H, ?_⟩
  filter_upwards [eventually_ge_atTop H,eventually_ge_atTop 1] with d hd hpos
  intro b hb
  let code : (Fin d → Fin d → Fin (H+1)) → Fin (A*d) → Fin (2*(8*K)^d+1) :=
    fun x n => encode _ (row (b n) x) (row_bound hd (hb n n.isLt) x)
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt code (count_slots hk hpos le_rfl)
  let c : Fin d → Fin d → ℤ := fun i j => (x i j).val - (↑(y i j).val:ℤ)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro hc
    apply hne
    funext i j
    have h : (↑(x i j).val:ℤ) - (y i j).val = 0 := congrFun (congrFun hc i) j
    apply Fin.ext
    omega
  · intro i j
    have hx := (x i j).isLt
    have hy := (y i j).isLt
    dsimp only [c]
    exact abs_le.mpr (by omega)
  · intro n hn
    have hv := congrArg Fin.val (congrFun he ⟨n,hn⟩)
    change (row (b n) x + (↑((8*K)^d):ℤ)).toNat =
      (row (b n) y + (↑((8*K)^d):ℤ)).toNat at hv
    have hx := abs_le.mp (row_bound hd (hb n hn) x)
    have hy := abs_le.mp (row_bound hd (hb n hn) y)
    have hxy : row (b n) x = row (b n) y := by omega
    simpa only [row,c,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr hxy

#print axioms count_slots
#print axioms row_bound
#print axioms collide
end DotsG5Auxiliary
end
