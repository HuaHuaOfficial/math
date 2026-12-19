import ReciprocalSums.Analysis.Recurrence.Density
import ReciprocalSums.Analysis.Recurrence.Budget
import ReciprocalSums.Analysis.ShortIntervals.Scale
open Finset Polynomial
open scoped Classical
noncomputable section
namespace ReciprocalSums.ReturnTimes
set_option autoImplicit false
set_option maxHeartbeats 1700000

open OAI.Erdos3

def Close (N k B : ℕ) (α ε : ℝ) :=
  ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ ∃ p : ℤ, |(q:ℝ)*α - (p:ℝ)| ≤ B * ε / (N:ℝ)^k

theorem assemble {N k S T : ℕ} {α ε : ℝ} {D : Finset ℤ}
    (hS : 0 < S) (hT : 0 < T) (hN : expandCost k S T ≤ N)
    (he : 0 ≤ ε) (hsmall : (expandCost k S T:ℝ) * ε ≤ 1)
    (hc : (1/(S:ℝ))*N ≤ (D.card:ℝ))
    (hd : ∀ h ∈ D, |h| ≤ (N:ℤ))
    (hf : ∀ h ∈ D, Close N k T ((h:ℝ) * (((k+1:ℕ):ℝ)*α)) (2*ε)) :
    Close N (k+1) (expandCost k S T) α ε := by
  let L := S*T
  let Q := 4*L
  let B := expandCost k S T
  have hL : 0 < L := Nat.mul_pos hS hT
  have hQ : 0 < Q := Nat.mul_pos (by decide) hL
  obtain ⟨_,hQB,hkB,hB⟩ := rates k S T
  have hQN : Q ≤ N := hQB.trans hN
  have hN0 : 0 < N := hQ.trans_le hQN
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hQ4 : (4:ℝ) ≤ 1/L * Q := by
    have hq : (Q:ℝ) = 4*(L:ℝ) := by unfold Q; push_cast; rfl
    rw [hq]
    field_simp
    <;> linarith
  have h4 := hQ4.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hQN) (by positivity))
  have hcard : (T:ℝ) * (1/L * N) ≤ D.card := by
    rw [show (L:ℝ) = (S:ℝ)*T from Nat.cast_mul _ _]
    apply le_trans _ hc
    apply le_of_eq
    field_simp
  have hBr : 48*(Q:ℝ)*T*L ≤ (B:ℝ) := by exact_mod_cast hB
  have hsm : 16*((Q:ℝ) * (T*(2*ε)/(N:ℝ)^k)) ≤ 1/L := by
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN0
    have hle := div_le_self (show 0 ≤ (T:ℝ)*(2*ε) by positivity) (one_le_pow₀ hN1 (n:=k))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle
      (Nat.cast_nonneg Q)) (by norm_num : (0:ℝ) ≤ 16)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h32 : 32*(Q:ℝ)*T*L ≤ (B:ℝ) := by
      refine le_trans ?_ hBr
      gcongr <;> norm_num
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right h32 he).trans hsmall)
  have hcap : (Q:ℝ) * (T*(2*ε)/(N:ℝ)^k) ≤ 1 := by
    have hh := hsm.trans (one_div_le_one_div_of_le zero_lt_one hL1)
    linarith
  unfold Close at hf
  choose! q hq hq' m hm using hf
  obtain ⟨r,hr,hr',p,hp⟩ := varying_denominator_multiples_approximation D q m
    (α:=((k+1:ℕ):ℝ)*α) hN0 hT hQ (by positivity) (by positivity)
    hQ4 h4 hsm hcap hcard hd (fun h hh => ⟨hq h hh,hq' h hh⟩) hm
  refine ⟨(k+1)*r, by positivity, ?_,p,?_⟩
  · exact (Nat.mul_le_mul_left (k+1) hr').trans (by rw [←mul_assoc]; exact hkB)
  · rw [Nat.cast_mul,show ((k+1:ℕ):ℝ)*r*α = (r:ℝ)*(((k+1:ℕ):ℝ)*α) by ring]
    refine hp.trans ?_
    calc
      _ = (48*(Q:ℝ)*T*L) * ε / (N:ℝ)^(k+1) := by rw [pow_succ];field_simp;ring
      _ ≤ _ := by gcongr
end ReciprocalSums.ReturnTimes
