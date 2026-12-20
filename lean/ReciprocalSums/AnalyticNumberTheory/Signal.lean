import ReciprocalSums.AnalyticNumberTheory.Cramer
import ReciprocalSums.AnalyticNumberTheory.MaxPrefix
import ReciprocalSums.AnalyticNumberTheory.Residue

set_option autoImplicit false
set_option maxHeartbeats 1200000
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.Diophantine.Literature ReciprocalSums.AnalyticEstimates ReciprocalSums.MeanValues.Lattice
open scoped Classical
noncomputable section
namespace ReciprocalSums.FourierEstimates

def signal (Q n : ℕ) : ℂ := (((symmetricPrime - rawCramer Q) (n:ℤ)) : ℂ)
def corr (N Q : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Ioc 0 N, χ (n : ZMod q) * signal Q n

theorem corr_eq (N Q : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    corr N Q χ = primeError N χ - modelError N Q χ := by
  simp only [corr, signal, Pi.sub_apply, primeError, modelError, Complex.ofReal_sub,
    sub_sub_sub_cancel_right, ← sum_sub_distrib, mul_sub]

theorem nonunit_signal (N Q : ℕ) {q : ℕ} (hq : 0 < q) (h : q ≤ Q) :
    (∑ n ∈ (Ioc 0 N).filter (fun n : ℕ => ¬ IsUnit (n : ZMod q)),
      ‖signal Q n‖) ≤ Real.log q := by
  refine le_trans (le_of_eq ?_) (nonunitPrime N hq)
  apply sum_congr rfl
  intro n hn
  simp only [signal, Pi.sub_apply, raw_nonunit hq h (mem_filter.mp hn).2,sub_zero]

/-- In the wide range this leaves a single primitive prime sum. -/
theorem transfer {H N Q q : ℕ}
    (hH : 1 ≤ H) (hu : budget 0 1 ≤ u H) (hn : N ≤ 2*H)
    (hQ : 0 < Q) (hz : Q ≤ z H) (hq : 0 < q) (hl : q ≤ maxLevel H)
    (χ : DirichletCharacter ℂ q) (h : χ = 1 → q ≤ Q) :
    ‖corr N Q χ - primeError N χ.primitiveCharacter‖ ≤ allowance H + Real.log q := by
  rw [corr_eq,sub_right_comm, add_comm]
  exact (norm_sub_le _ _).trans (add_le_add (primeError_change N hq χ)
    (model_wide hH hu hn hQ hz hq hl χ h))

theorem absorb_pair {H A : ℕ} {x y : ℝ}
    (hl : 2 ≤ Real.log H) (hx : x ≤ H / (Real.log H)^(A+1))
    (hy : y ≤ H / (Real.log H)^(A+1)) : x+y ≤ H/(Real.log H)^A := by
  have ht : 0 < Real.log H := by linarith
  calc
    _ ≤ _ := add_le_add hx hy
    _ = 2*H / (Real.log H)^(A+1) := by rw [←add_div]; ring
    _ ≤ Real.log H * H / (Real.log H)^(A+1) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

theorem level_le_H : ∀ᶠ H : ℕ in atTop, maxLevel H ≤ H := by
  filter_upwards [big_u,saving 0] with H h hs
  have hz : 1 ≤ z H := by
    unfold z upper
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_exp (by unfold width; positivity)
  have hh := (price_bound h.1 h.2 (Nat.zero_le (2*H)) hz (le_refl (maxLevel H))).trans hs
  simp only [truncPrice,Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,add_zero,pow_zero,
    div_one] at hh
  have ht : 1 ≤ truncCost 1 (2*order (u H)+1) := by
    unfold truncCost
    apply one_le_mul_of_one_le_of_one_le (by simp; positivity)
    exact one_le_pow₀ (by simp)
  exact (Nat.cast_le (α:=ℝ)).mp ((le_mul_of_one_le_left (Nat.cast_nonneg _) ht).trans hh)

theorem small_conductor (A B : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ N : ℕ, N ≤ H → ∀ Q : ℕ, 0 < Q → Q ≤ z H →
      ∀ q : ℕ, 0 < q → q ≤ maxLevel H → ∀ χ : DirichletCharacter ℂ q,
        (χ = 1 → q ≤ Q) → (χ.conductor:ℝ) ≤ (Real.log H)^B →
        ‖corr N Q χ‖ ≤ H/(Real.log H)^A := by
  filter_upwards [big_u,level_le_H,maxConductorSW (A+1) B,saving (A+1),
    log_eventually 2] with H h hm hp hs hl
  intro N hn Q hQ hz q hq hlev χ hc hcond
  rw [corr_eq]
  exact (norm_sub_le _ _).trans (absorb_pair hl
    (hp N hn q hq (hlev.trans hm) χ hcond)
    ((model_wide h.1 h.2 (by omega) hQ hz hq hlev χ hc).trans hs))

theorem maxSmall (A B : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ N : ℕ, N ≤ H → ∀ Q : ℕ, Q ≤ z H →
      ∀ q : ℕ, 0 < q → q ≤ Q → (q:ℝ) ≤ (Real.log H)^B →
      ∀ χ : DirichletCharacter ℂ q, ‖corr N Q χ‖ ≤ H/(Real.log H)^A := by
  filter_upwards [small_conductor A B] with H h
  intro N hn Q hz q hq hqQ hl χ
  have hQ := hq.trans_le hqQ
  exact h N hn Q hQ hz q hq (hqQ.trans (level_room hQ hz)) χ (fun _ => hqQ)
    ((Nat.cast_le.mpr (Nat.le_of_dvd hq χ.conductor_dvd_level)).trans hl)

end ReciprocalSums.FourierEstimates
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
