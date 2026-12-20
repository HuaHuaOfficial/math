import ReciprocalSums.Analysis.Recurrence.Fibred
import ReciprocalSums.Analysis.Recurrence.Obstruction
open Finset Polynomial
open scoped Classical
noncomputable section
namespace ReciprocalSums.ReturnTimes
set_option autoImplicit false
set_option maxHeartbeats 1700000

open ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Analysis.DyadicTails ReciprocalSums.StrictRecurrence OAI.Erdos3 ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice Filter

theorem layer_room {H j : ℕ} {δ : ℝ} {B : Pairs} (hl : Layer H j δ B)
    (hh : 4 ≤ H) (hr : 4 ≤ R H) (he : (R H)^8 ≤ (H:ℝ)) :
    R H ≤ ((H / 2^j : ℕ):ℝ) ∧ R H ≤ (2:ℝ)^j := by
  have hcut := (cut_ok hh).2.2
  have hq : (R H)^2 ≤ (cut H:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (Nat.cast_nonneg _)
    rw [←pow_mul]
    exact he.trans (by exact_mod_cast hcut)
  have h1 : (cut H:ℝ) ≤ (2:ℝ)^(j+1) := by exact_mod_cast hl.1.le
  rw [pow_succ] at h1
  have h2 : (cut H:ℝ) ≤ ((H / 2^j : ℕ):ℝ) := by exact_mod_cast hl.2.1.le
  constructor <;> nlinarith

theorem adapted {N k j Q : ℕ} {α X : ℝ}
    (hX : 0 ≤ X)
    (h : Close N k Q α (X/(2:ℝ)^(j*k))) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ p : ℤ,
      |q*α - p| ≤ Q*X/((2:ℝ)^j*N)^k := by
  obtain ⟨q,hq,hq',p,hp⟩ := h
  refine ⟨q,hq,hq',p,hp.trans_eq ?_⟩
  rw [mul_pow,pow_mul,←mul_div_assoc]
  <;> ring

/-- Analytic conclusion after retaining a fraction ρ of one dense shell.
The two scalar relations can contain the same arbitrary shift. -/
theorem on_retained {H j k : ℕ} {δ ρ X α β c : ℝ} {B F : Pairs}
    (hk : 0 < k) (hl : Layer H j δ B)
    (hh : 4 ≤ H) (hr : 4 ≤ R H) (he : (R H)^8 ≤ (H:ℝ))
    (hδ : 0 < δ) (hρ : 0 < ρ) (hf : F ⊆ B) (hm : ρ*B.card ≤ (F.card:ℝ))
    (hX : 0 ≤ X) (hx : X ≤ Real.sqrt (R H))
    (hd : (rate k (denom (ρ*δ)):ℝ) ≤ Real.sqrt (R H))
    (hc : Relation F k α β c (X/(2:ℝ)^(j*k))) :
    let Q := rate k (denom (ρ*δ))
    ∀ γ ∈ ({α,β} : Finset ℝ), ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ p : ℤ,
      |q*γ - p| ≤ Q*X/((2:ℝ)^j*((H/2^j:ℕ):ℝ))^k := by
  have ha := hl.2.2.2.2.2.2 ρ hρ F hf hm
  obtain ⟨h1,h2⟩ := layer_room hl hh hr he
  have hr0 := Rpos H
  have hn := hd.trans ((Real.sqrt_le_iff.mpr ⟨hr0.le,by nlinarith⟩).trans h1)
  have hs : (rate k (denom (ρ*δ)):ℝ) * (X/(2:ℝ)^(j*k)) ≤ 1 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity),one_mul,pow_mul]
    refine (mul_le_mul hd hx hX (by positivity)).trans ?_
    rw [Real.mul_self_sqrt hr0.le]
    exact h2.trans (le_self_pow₀ (by linarith) hk.ne')
  have hb := both hk (mul_pos hρ hδ) ha (Nat.cast_le.mp hn) (by positivity) hs hc
  intro Q γ hg
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl
  · exact adapted hX hb.1
  · exact adapted hX hb.2
end ReciprocalSums.ReturnTimes
