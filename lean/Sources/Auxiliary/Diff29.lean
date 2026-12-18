import Mathlib
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CP29Return
set_option autoImplicit false
set_option maxHeartbeats 1700000

theorem diff_coeff {k : ℕ} {P : ℝ[X]} (hp : P.natDegree ≤ k+1) (h : ℝ) :
    (taylor h P - P).natDegree ≤ k ∧
    (taylor h P - P).coeff k = h * (((k+1:ℕ):ℝ) * P.coeff (k+1)) := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_sub]
    rcases lt_or_eq_of_le (show P.natDegree ≤ n by omega) with ht|ht
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor];exact ht),
        coeff_eq_zero_of_natDegree_lt ht, sub_zero]
    · rw [←ht,coeff_taylor_natDegree,coeff_natDegree,sub_self]
  · have hd : (hasseDeriv k P).natDegree < 2 :=
      lt_of_le_of_lt (natDegree_hasseDeriv_le _ _) (by omega)
    rw [coeff_sub,taylor_coeff]
    conv_lhs => lhs; arg 2; rw [as_sum_range_C_mul_X_pow' _ hd]
    simp [Finset.sum_range_succ,hasseDeriv_coeff,Nat.add_comm 1 k,Nat.choose_succ_self_right]
    <;> ring

def near (A : Finset ℤ) (P : ℝ[X]) (ε : ℝ) : Prop :=
  ∀ n ∈ A, ∃ a : ℤ, |P.eval (n:ℝ) - a| ≤ ε

def slice (A : Finset ℤ) (h : ℤ) := A.filter fun n => n+h ∈ A

theorem diff_near {A : Finset ℤ} {P : ℝ[X]} {ε : ℝ} (hp : near A P ε) (h : ℤ) :
    near (slice A h) (taylor (h:ℝ) P - P) (2*ε) := by
  intro n hn
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  obtain ⟨a,ha⟩ := hp n hn
  obtain ⟨b,hb⟩ := hp (n+h) he
  refine ⟨b-a,?_⟩
  rw [eval_sub,taylor_eval,Int.cast_sub]
  rw [Int.cast_add] at hb
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith
#print axioms diff_coeff
#print axioms diff_near
end CP29Return
