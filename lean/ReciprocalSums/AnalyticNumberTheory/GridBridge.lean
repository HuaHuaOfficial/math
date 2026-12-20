import ReciprocalSums.AnalyticNumberTheory.ShiftGrid
import ReciprocalSums.AnalyticNumberTheory.Uniform
import ReciprocalSums.AnalyticNumberTheory.Phase

open Finset Filter GoldbachShift ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates
open Conjectures.Goldbach.AnalyticLargeSieve_aux
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace ReciprocalSums.CharacterSums

theorem bv {N : ℕ} {E : ℝ} {F W : ℕ → ℂ}
    (hf : ∀ M : ℕ, M ≤ N → ‖∑ n ∈ Ioc 0 M, F n‖ ≤ E)
    (hw : ∀ n, ‖W n‖ ≤ 1) :
    ‖∑ n ∈ Ioc 0 N, F n * W n‖ ≤ E * (1 + variation (N+1) W) := by
  have hE := (norm_nonneg _).trans (hf N le_rfl)
  rw [prefixParts]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,mul_add E, mul_one,variation,mul_sum]
  apply add_le_add
  · exact (mul_le_of_le_one_right (norm_nonneg _) (hw _)).trans (hf N le_rfl)
  · refine (norm_sum_le _ _).trans ?_
    have hsub : Ioc (0:ℕ) N ⊆ range (N+1) :=
      fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
    refine sum_le_sum fun n hn => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf n (mem_Ioc.mp hn).2) (norm_nonneg _)

variable {ι α : Type*} [LinearOrder α]

theorem grid_signal (A B : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ N : ℕ, N ≤ H → ∀ Q : ℕ, upper H ≤ Q → Q ≤ z H →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log H)^B →
      ∀ g : ZMod q → ℂ, (∀ a, ‖g a‖ ≤ 1) →
      ∀ (G : Grid ι α) (w : ι → ℂ), (∀ i ∈ G.cells, ‖w i‖ ≤ 1) →
      ∀ f h : ℕ → α, Monotone f → Monotone h → ∀ β : ℝ,
      ‖∑ n ∈ Ioc 0 N, (g (n : ZMod q) * signal Q n) * G.pair w f h n * Ex ((n:ℝ)*β)‖ ≤
        H/(Real.log H)^A * (1 + 4*(G.cells.card:ℝ)) * (1 + 2*Real.pi*N*|β|) := by
  filter_upwards [periodic_prefix A B] with H hp
  intro N hN Q hL hU q hq hlog g hg G w hw f h hf hh β
  apply phaseBound (fun n => (g (n : ZMod q) * signal Q n) * G.pair w f h n) β
  intro M hM
  have h0 := (norm_nonneg _).trans (hp M (hM.trans hN) Q hL hU q hq hlog g hg)
  refine (bv (N:=M) (F:=fun n => g (n : ZMod q) * signal Q n)
    (fun m hm => hp m (hm.trans (hM.trans hN)) Q hL hU q hq hlog g hg)
    (G.pair_bound w hw f h)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right (G.pair_var w (M+1) hw hf hh) 1) h0

end ReciprocalSums.CharacterSums
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
