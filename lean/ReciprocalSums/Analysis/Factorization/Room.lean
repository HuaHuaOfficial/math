import ReciprocalSums.Analysis.VerticalCharacters.Prefix
open ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Analysis.DyadicTails ReciprocalSums.ReturnTimes ReciprocalSums.Analysis.VerticalCharacters Filter Finset
open OAI.Erdos3 ReciprocalSums.CramerModel ReciprocalSums.MeanValues.Lattice
noncomputable section
namespace ReciprocalSums.Analysis.Factorization
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Numeric room for any actual Type I and Type II shell. -/
def Room (H k Q : ℕ) (X : ℝ) :=
  (∀ i ≤ Nat.log 2 H.sqrt, (Q:ℝ)*(X / ((H:ℝ)/2^(i+1))^k) ≤ 1) ∧
  (∀ j : ℕ, H.sqrt.sqrt + 1 < 2^(j+1) → H.sqrt.sqrt < H/2^j →
    Q ≤ H/2^j ∧ (Q:ℝ)*(X/(2:ℝ)^(j*k)) ≤ 1)

theorem room {H k Q : ℕ} {X : ℝ} (hk : 1 ≤ k)
    (hh : 4 ≤ H) (hr : 4 ≤ R H) (he : (R H)^8 ≤ (H:ℝ))
    (hx : 0 ≤ X) (hx' : X ≤ Real.sqrt (R H)) (hq : (Q:ℝ) ≤ Real.sqrt (R H)) :
    Room H k Q X := by
  have hpos := Rpos H
  have hcut := cut_ok hh
  have hlarge : (R H)^2 ≤ (cut H:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (Nat.cast_nonneg _)
    rw [←pow_mul]
    exact he.trans (by exact_mod_cast hcut.2.2)
  have hm : (Q:ℝ)*X ≤ R H :=
    (mul_le_mul hq hx' hx (by positivity)).trans_eq (Real.mul_self_sqrt hpos.le)
  have ok : ∀ y : ℝ, R H ≤ y → (Q:ℝ) * (X/y^k) ≤ 1 := by
    intro y hy
    rw [←mul_div_assoc,div_le_iff₀ (by have := hpos.trans_le hy; positivity),one_mul]
    exact hm.trans (hy.trans (le_self_pow₀ (by linarith) (by omega)))
  constructor
  · intro i hi
    apply ok
    have hu : (2:ℝ)^i ≤ H.sqrt := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans
        (Nat.pow_log_le_self 2 (by have : 2 ≤ H.sqrt := Nat.le_sqrt.mpr hh; omega))
    have ht : (cut H:ℝ) ≤ H.sqrt := by exact_mod_cast hcut.2.1
    have h2 : R H*2 ≤ H.sqrt := by nlinarith
    have h3 : (H.sqrt:ℝ) * H.sqrt ≤ H := by exact_mod_cast Nat.sqrt_le H
    rw [le_div_iff₀ (by positivity),pow_succ,←mul_assoc,mul_right_comm]
    exact (mul_le_mul h2 hu (by positivity) (by positivity)).trans h3
  · intro j hj hn
    have h1 : (cut H:ℝ) ≤ (2:ℝ)^(j+1) := by exact_mod_cast hj.le
    rw [pow_succ] at h1
    have h2 : (cut H:ℝ) ≤ ((H / 2^j : ℕ):ℝ) := by exact_mod_cast hn
    have hq' : (Q:ℝ) ≤ R H := hq.trans (Real.sqrt_le_iff.mpr ⟨hpos.le,by nlinarith⟩)
    refine ⟨Nat.cast_le (α:=ℝ) |>.mp (by nlinarith),?_⟩
    rw [pow_mul]
    exact ok _ (by nlinarith)

/-- For a fixed exponent c, the common majorant Z covers both the
    dimension and the input logarithmic height bound. -/
def envelope (r A c H : ℕ) : ℝ := (testScale r A H + (c:ℝ))^c

theorem eventual_room (r A c : ℕ) :
    ∀ᶠ H : ℕ in atTop, 4 ≤ H ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ r → ∀ (B : ℝ) (n m D : ℕ),
        B ≤ envelope r A c H → (n:ℝ) ≤ envelope r A c H → (m:ℝ) ≤ Real.exp B →
        D ≤ ⌈2*Real.exp B⌉₊ →
        Room H k (rate k D) (ReciprocalSums.Analysis.VerticalCharacters.budget m n B (height B n)) := by
  let Y : Polynomial ℕ := (Polynomial.X + Polynomial.C c)^c
  obtain ⟨d,_,hpoly⟩ := exists_natPolynomial_eval_budget (3*Y + (Y+2)^8 + 3)
  have hall : ∀ᶠ H : ℕ in atTop, ∀ k ∈ range (r+1), cap r A d H ≤ Real.sqrt (R H) ∧
      ∀ D : ℕ, (D:ℝ) ≤ cap r A d H → (rate k D:ℝ) ≤ Real.sqrt (R H) :=
    (eventually_all_finset _).mpr (fun k _ => eventual_rate r A k d)
  filter_upwards [hall, scale_bounds r A c, eventually_ge_atTop 4, dominates 0 4, R_eight]
    with H hb ht hh hr h8
  refine ⟨hh,?_⟩
  intro k hk hk' B n m D hB hn hm hD
  obtain ⟨hc,hq⟩ := hb k (mem_range.mpr (by omega))
  simp only [pow_zero,mul_one] at hr
  let Z := envelope r A c H
  have hz : 0 ≤ Z := (Nat.cast_nonneg n).trans hn
  have hlarge : 3*Z + (Z+2)^8 + 3 ≤ (testScale r A H + (d:ℝ))^d := by
    simpa [Y,Z,envelope,Polynomial.eval₂_pow] using
      hpoly (testScale r A H) (le_trans (by norm_num) ht.1)
  have hz1 := Real.one_le_exp hz
  have hmon := Real.exp_le_exp.mpr hB
  apply room hk hh hr h8 (by unfold ReciprocalSums.Analysis.VerticalCharacters.budget height; positivity)
  · apply le_trans _ hc
    have hmx : max B (n:ℝ) ≤ Z := max_le hB hn
    have hy : height B n ≤ Real.exp ((Z+2)^8) := by
      unfold height
      exact Real.exp_le_exp.mpr (pow_le_pow_left₀ (by have := le_max_right B (n:ℝ); linarith [Nat.cast_nonneg (α:=ℝ) n])
        (by linarith) 8)
    have hn' : (n:ℝ) ≤ Real.exp Z := hn.trans (by linarith [Real.add_one_le_exp Z])
    calc
      ReciprocalSums.Analysis.VerticalCharacters.budget m n B (height B n) ≤ Real.exp Z * Real.exp Z * Real.exp Z * Real.exp ((Z+2)^8) :=
        mul_le_mul (mul_le_mul (mul_le_mul (hm.trans hmon) hn' (by positivity) (by positivity))
          hmon (by positivity) (by positivity)) hy (by unfold height; positivity) (by positivity)
      _ ≤ _ := by
        unfold cap
        rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
  · apply hq
    calc
      (D:ℝ) ≤ (⌈2*Real.exp B⌉₊:ℝ) := by exact_mod_cast hD
      _ ≤ 2*Real.exp B+1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ Real.exp Z * Real.exp 3 := by
        have he : 3+1 ≤ Real.exp (3:ℝ) := Real.add_one_le_exp _
        change Real.exp B ≤ Real.exp Z at hmon
        nlinarith
      _ ≤ _ := by
        unfold cap
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith [show 0 ≤ (Z+2)^8 by positivity]

end ReciprocalSums.Analysis.Factorization
