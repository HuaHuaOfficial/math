import ReciprocalSums.Analysis.Recurrence.Return
open Finset Polynomial
open scoped Classical
noncomputable section
namespace ReciprocalSums.ReturnTimes
set_option autoImplicit false
set_option maxHeartbeats 1700000


theorem density_iff {D N M : ℕ} (hD : 0 < D) :
    (1/(D:ℝ))*N ≤ M ↔ N ≤ D*M := by
  rw [←mul_div_right_comm,one_mul,div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast Iff.rfl

/-- Near-integrality on a positive proportion of the interval bounds the
top coefficient with an explicit loss polynomial in the inverse density D. -/
theorem recurrence (k : ℕ) {D N : ℕ} {A : Finset ℤ} {P : ℝ[X]} {ε : ℝ}
    (hD : 0 < D) (hN : rate k D ≤ N) (ha : A ⊆ Icc 1 (N:ℤ)) (hd : N ≤ D*A.card)
    (hp : P.natDegree ≤ k) (he : 0 ≤ ε) (hsmall : (rate k D:ℝ)*ε ≤ 1)
    (hn : near A P ε) : Close N k (rate k D) (P.coeff k) ε := by
  induction k generalizing D A P ε with
  | zero =>
    have hN0 := (rate_pos 0 D).trans_le hN
    have hcard : 0 < A.card := Nat.pos_of_mul_pos_left (hN0.trans_le hd)
    obtain ⟨x,hx⟩ := card_pos.mp hcard
    obtain ⟨p,hs⟩ := hn x hx
    have hval : P.eval (x:ℝ) = P.coeff 0 := by
      conv_lhs => arg 2; rw [eq_C_of_natDegree_le_zero hp]
      rw [eval_C]
    rw [hval] at hs
    refine ⟨1,one_pos,le_rfl,p,?_⟩
    simpa [rate] using hs
  | succ k ih =>
    let S := 4*D^2
    let T := rate k S
    have hS : 0 < S := by unfold S; positivity
    have hT := rate_pos k S
    have hN0 := (rate_pos _ _).trans_le hN
    have hd' := (density_iff hD).mpr hd
    have hs : 4 * (1 / (S:ℝ)) = (1 / (D:ℝ))^2 := by
      unfold S
      push_cast
      field_simp
    have hmany := many_shifts hN0 ha (by positivity) (by positivity) hs hd'
    change expandCost k S T ≤ N at hN
    change (expandCost k S T:ℝ)*ε ≤ 1 at hsmall
    refine assemble hS hT hN he hsmall hmany ?_ ?_
    · intro h hh
      exact abs_le.mpr (mem_Icc.mp (mem_filter.mp hh).1)
    · intro h hh
      have hdif := diff_coeff hp (h:ℝ)
      rw [←hdif.2]
      have hsize := (density_iff hS).mp (mem_filter.mp hh).2
      have h2 : 2*T ≤ expandCost k S T := (rates _ _ _).1
      have hn' : T ≤ N := by omega
      have he' : (T:ℝ)*(2*ε) ≤ 1 := by
        have h2' : 2*(T:ℝ) ≤ (expandCost k S T:ℝ) := by exact_mod_cast h2
        exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right h2' he).trans hsmall)
      exact ih hS hn' ((filter_subset _ _).trans ha) hsize hdif.1 (by positivity) he' (diff_near hn h)
end ReciprocalSums.ReturnTimes
