import ReciprocalSums.LocalEstimates.Bill
import ReciprocalSums.HigherOrderEstimates.End

/-! Uniform one-axis budget. The true denominator of one row is Q^k
rather than Q; keeping k inside the rate and using k ≤ R is essential. -/

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.RationalFilteredNilmanifold
open Module Finset VectorPolynomial ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.JointRecurrence ReciprocalSums.ReturnTimes ReciprocalSums.Analysis.VerticalCharacters ReciprocalSums.Analysis.Factorization ReciprocalSums.Diophantine.High Filter
open scoped Classical TensorProduct BigOperators Matrix
noncomputable section
open ReciprocalSums.Analysis.InverseTheorem
namespace ReciprocalSums.LocalEstimates.Single
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4800

def Gate (R C H : ℕ) (Z J : ℝ) : Prop :=
  ∃ T : ℝ, Z ≤ T ∧ 1 ≤ T ∧ T ≤ J ∧ logBound C T ≤ J ∧
    ∀ {k D m d r i : ℕ}, 1 ≤ k → k ≤ R → i ≤ Nat.log 2 H.sqrt →
      (d:ℝ) ≤ Z → r ≤ d → 0 < m → (m:ℝ) ≤ Real.exp Z → D ≤ ⌈2*Real.exp Z⌉₊ →
      let U := budget m d Z (height Z d)
      let V := (rate k D)^k
      U / ((H:ℝ)/((2^(i+1):ℕ):ℝ)) < 1 ∧
      (rate k D:ℝ)*(U/((H:ℝ)/((2^(i+1):ℕ):ℝ))^k) ≤ 1 ∧
      ∀ q : ℕ, 0 < q → q ≤ V^r →
        let P := price Z d d r (q*m)
        (P+2)^36 ≤ T ∧
          Real.exp ((P+2)^18)*(((V:ℝ)^(r+1)*U)/((q*m:ℕ):ℝ)) ≤ Real.exp T

theorem gate (R A c C : ℕ) :
    ∃ t : ℕ, ∀ᶠ H : ℕ in atTop, Gate R C H (envelope R A c H) (envelope R A t H) := by
  obtain ⟨s,hs⟩ := ReciprocalSums.LocalEstimates.uniform_rate R
  let Y : Polynomial ℕ := (Polynomial.X + Polynomial.C c)^c
  let V := Polynomial.C R * (Polynomial.C s * (Y+3+Polynomial.C s))
  let P := ledger (Polynomial.C R) Y V + 1
  obtain ⟨b,_,hp⟩ := exists_natPolynomial_eval_budget P
  obtain ⟨t,hmarg⟩ := ReciprocalSums.LocalEstimates.margin R A b C
  refine ⟨t,?_⟩
  filter_upwards [ReciprocalSums.Analysis.Factorization.eventual_room R A c,scale_bounds R A b,hmarg] with H room hsc hmj
  let Z := envelope R A c H
  let T := envelope R A b H
  let J := envelope R A t H
  let v := (R:ℝ)*((s:ℝ)*(Z+3+s))
  have hu : 0 ≤ testScale R A H := le_trans (by norm_num) hsc.1
  have hz : 0 ≤ Z := by unfold Z envelope; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hpay : ledger (R:ℝ) Z v + 1 ≤ T := by
    simpa [P,Y,V,ledger,Z,v,T,envelope,Polynomial.eval₂_pow] using hp (testScale R A H) hu
  have hw : ledger (R:ℝ) Z v ≤ T := (le_add_of_nonneg_right zero_le_one).trans hpay
  have hZ : Z ≤ T := by
    apply le_trans _ hw
    unfold ledger
    dsimp only
    exact le_add_of_nonneg_left (by positivity)
  have hT : 1 ≤ T := by
    apply le_trans _ hpay
    exact le_add_of_nonneg_left (by unfold ledger; dsimp only; positivity)
  have hlog : logBound C T ≤ J := by
    have h0 : 0 ≤ T := hz.trans hZ
    have hl : 0 ≤ liftCost T := by unfold liftCost; positivity
    have hp : T + C ≤ T + liftCost T + 2 + C := by linarith
    exact (pow_le_pow_left₀ (by positivity) hp C).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans hmj.2.2.2.1)
  refine ⟨T,hZ,hT,hmj.2.1,hlog,?_⟩
  intro k D m d r i hk hkR hi hd hr hm hm' hD U Q
  have h1 : 1 ≤ ⌈2*Real.exp Z⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hy := (room.2 1 le_rfl (hk.trans hkR) Z d m 1 le_rfl hd hm' h1).1 i hi
  have hy' := (room.2 k hk hkR Z d m D le_rfl hd hm' hD).1 i hi
  rw [pow_one] at hy
  have hsmall : U / ((H:ℝ)/2^(i+1)) < 1 := by
    by_contra! hbad
    have hlarge : (1:ℝ) < (rate 1 1:ℝ) := by norm_num [rate,expandCost]
    exact (not_lt_of_ge hy) (hlarge.trans_le (le_mul_of_one_le_right (by positivity) hbad))
  refine ⟨by simpa using hsmall,by simpa using hy',?_⟩
  intro q hq hq' p
  have hq0 : 0 < Q := Nat.pow_pos (rate_pos _ _)
  have hqexp : (Q:ℝ) ≤ Real.exp v := by
    unfold Q
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (hs Z hz k D hkR hD) k).trans
    rw [←Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkR) (by positivity))
  have hre : r ≤ r*2 := by omega
  have hq'' : q ≤ Q^(r*2) := hq'.trans (Nat.pow_le_pow_right hq0 hre)
  have hU : 0 ≤ U := by unfold U budget height; positivity
  obtain ⟨hP,hslow⟩ := (pay hz hv hw hkR hd hd hr le_rfl hm hm' hq hq'' hqexp hU le_rfl).2.2.2.2
  refine ⟨hP,le_trans ?_ hslow⟩
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast hq0
  have h2 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  exact mul_le_mul (pow_le_pow_right₀ hQ (Nat.add_le_add_right hre 1))
    (le_mul_of_one_le_left hU h2) hU (by positivity)

theorem schedule (R A c C : ℕ) :
    ∃ u : ℕ → ℕ, u 0 = c ∧ ∀ᶠ H : ℕ in atTop,
      ∀ t < R, Gate R C H (envelope R A (u t) H) (envelope R A (u (t+1)) H) := by
  choose f hf using fun b => gate R A b C
  let u := fun i : ℕ => Nat.rec (motive:=fun _ => ℕ) c (fun _ z => f z) i
  refine ⟨u,rfl,?_⟩
  have h : ∀ᶠ H : ℕ in atTop, ∀ i ∈ range R,
      Gate R C H (envelope R A (u i) H) (envelope R A (u (i+1)) H) :=
    (eventually_all_finset _).mpr (fun i _ => hf (u i))
  filter_upwards [h] with H hh
  exact fun i hi => hh i (mem_range.mpr hi)

theorem chain {R C H : ℕ} {Y : ℕ → ℝ}
    (h : ∀ t < R, Gate R C H (Y t) (Y (t+1))) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ R) : Y i ≤ Y j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hle ih =>
    obtain ⟨_,hZ,_,hT,_⟩ := h j hj
    exact (ih (by omega)).trans (hZ.trans hT)

theorem real_scale {H i : ℕ} (hH : 4 ≤ H) (hi : i ≤ Nat.log 2 H.sqrt) :
    1 ≤ (H:ℝ)/((2^(i+1):ℕ):ℝ) := by
  have hs : 2 ≤ H.sqrt := Nat.le_sqrt.mpr hH
  have hj : 2^i ≤ H.sqrt := (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans
    (Nat.pow_log_le_self 2 (by omega))
  rw [le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show 2^(i+1) ≤ H from by
    rw [pow_succ]
    exact (Nat.mul_le_mul hj hs).trans (Nat.sqrt_le H))

end ReciprocalSums.LocalEstimates.Single
end
