import WideChar

noncomputable section
open Finset Filter CP19 GoldbachShift Goldbach
open Conjectures.Goldbach.AnalyticLargeSieve_aux
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace CP20

theorem regular_nonzero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/2 < s.re) : regularizedL χ s ≠ 0 := by
  intro hz
  exact hs.ne' (regularizedL_zero_line χ main_line (by linarith) hz)

theorem strip_bound : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ t : ℝ), σ ∈ Set.Icc (3/4 : ℝ) 2 →
    ‖logDeriv (regularizedL χ) ((σ:ℂ) + (t:ℂ) * Complex.I)‖ ≤ C * logHeight q t := by
  obtain ⟨C,hC,h⟩ := uniform_dirichlet_log_control
  refine ⟨C*5, by positivity, ?_⟩
  intro q _ χ σ t hσ
  have hl := hσ.1
  have hsep (ρ : ℂ) (hρ : 0 < ρ.re) (hz : regularizedL χ ρ = 0) :
      (1/4:ℝ) ≤ ‖((σ:ℂ)+(t:ℂ)*Complex.I) - ρ‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re, regularizedL_zero_line χ main_line hρ hz]
    simp
    linarith
  refine (h q χ σ t (1/4) ⟨by linarith,hσ.2⟩ (by norm_num) hsep).trans_eq ?_
  ring

variable {ι α : Type*} [LinearOrder α]

theorem grid_char (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ N : ℕ, N ≤ H → ∀ Q : ℕ, 0 < Q → Q ≤ z H →
      ∀ q : ℕ, 0 < q → q ≤ maxLevel H → ∀ χ : DirichletCharacter ℂ q,
      (χ = 1 → q ≤ Q) →
      ∀ (G : Grid ι α) (w : ι → ℂ), (∀ i ∈ G.cells, ‖w i‖ ≤ 1) →
      ∀ f h : ℕ → α, Monotone f → Monotone h → ∀ β : ℝ,
      ‖∑ n ∈ Ioc 0 N, (χ (n : ZMod q) * signal Q n) * G.pair w f h n * Ex ((n:ℝ)*β)‖ ≤
        H/(Real.log H)^A * (1 + 4*(G.cells.card:ℝ)) * (1 + 2*Real.pi*N*|β|) := by
  filter_upwards [wide_signal A] with H hp
  intro N hN Q hL hU q hq hlog χ hχ G w hw f h hf hh β
  apply phaseBound (fun n => (χ (n : ZMod q) * signal Q n) * G.pair w f h n) β
  intro M hM
  have h0 := (norm_nonneg _).trans (hp M (hM.trans hN) Q hL hU q hq hlog χ hχ)
  refine (bv (N:=M) (F:=fun n => χ (n : ZMod q) * signal Q n)
    (fun m hm => hp m (hm.trans (hM.trans hN)) Q hL hU q hq hlog χ hχ)
    (G.pair_bound w hw f h)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right (G.pair_var w (M+1) hw hf hh) 1) h0


#print axioms regular_nonzero
#print axioms strip_bound
#print axioms grid_char
#print axioms wide_signal
#print axioms seven
end CP20
end
